-- Prove2me | solution 1 for Chemotaxis.HigherDim.Existence.mild_agree_short_prefix
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:29:31.794218+00:00
-- url     : https://prove2.me/submissions/54c63227-bd89-4f5b-a1ce-5ca5881311e8

import Definitions.hex_84.hex_e1.Def_Chemotaxis_HigherDim_Existence_MildClass
import Definitions.hex_fa.hex_1b.Def_Chemotaxis_HigherDim_Existence_Picard
import Mathlib

set_option maxSynthPendingDepth 3

section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Chemotaxis.HigherDim.Existence
noncomputable section
variable {n : ℕ} {Ω : Set (E n)} {φ : Scalar n}
/-- Compact initial prefixes lie in a common positive value band. -/
theorem mild_prefix_band
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ) (P : Parameters)
    {T S : ℝ} {f : KFun Ω} {U : ℝ → KFun Ω}
    (hU : IsMildSolution H P T f U) (hS : 0 ≤ S) (hST : S < T) :
    ∃ δ M : ℝ, 0 < δ ∧ δ ≤ M ∧
      ∀ t ∈ Icc 0 S, InValueBand δ M (U t) := by
  let : CompactSpace (↥(closure Ω)) :=
    isCompact_iff_compactSpace.mp (compact_closure hΩ)
  let K : Set (ℝ × ↥(closure Ω)) := Icc 0 S ×ˢ univ
  let F : ℝ × ↥(closure Ω) → ℝ := fun p => U p.1 p.2
  have hsub : Icc 0 S ⊆ Ico 0 T := by
    intro t ht
    exact ⟨ht.1, ht.2.trans_lt hST⟩
  have hK : IsCompact K := isCompact_Icc.prod isCompact_univ
  obtain ⟨x₀, hx₀⟩ := domain_nonempty hΩ
  have hKn : K.Nonempty :=
    ⟨(0, ⟨x₀, subset_closure hx₀⟩), ⟨⟨le_rfl, hS⟩, mem_univ _⟩⟩
  have hF : ContinuousOn F K := by
    have hfst : ContinuousOn (fun p : ℝ × ↥(closure Ω) => U p.1) K :=
      (hU.continuous.mono hsub).comp continuous_fst.continuousOn
        (fun p hp => hp.1)
    exact hfst.eval continuous_snd.continuousOn
  obtain ⟨p, hp, hmin⟩ := hK.exists_isMinOn hKn hF
  obtain ⟨q, hq, hmax⟩ := hK.exists_isMaxOn hKn hF
  have hpos : 0 < F p := hU.positive p.1 (hsub hp.1) p.2
  refine ⟨F p, F q, hpos, isMinOn_iff.mp hmin q hq, ?_⟩
  intro t ht x
  have htx : (t, x) ∈ K := ⟨ht, mem_univ _⟩
  exact ⟨isMinOn_iff.mp hmin (t, x) htx, isMaxOn_iff.mp hmax (t, x) htx⟩
end
end Chemotaxis.HigherDim.Existence
end

section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Chemotaxis.HigherDim.Existence
noncomputable section
variable {n : ℕ} {Ω : Set (E n)} {φ : Scalar n}
open InnerProductSpace
open scoped BigOperators
/-- The concrete supremum bounds every norm on the closure when it is finite. -/
 lemma mc_point_le_sup {Y : Type*} [NormedAddCommGroup Y]
    {F : E n → Y} (hF : ValuesBounded Ω F) {x : E n} (hx : x ∈ closure Ω) :
    ‖F x‖ ≤ supNorm Ω F := by
  change ‖F x‖ ≤ sSup (normValues Ω F)
  apply le_csSup hF
  exact Set.mem_insert_iff.mpr (Or.inr ⟨x, hx, rfl⟩)
/-- The insertion of zero makes each finite concrete supremum nonnegative. -/
 lemma mc_sup_nonneg {Y : Type*} [NormedAddCommGroup Y]
    {F : E n → Y} (hF : ValuesBounded Ω F) : 0 ≤ supNorm Ω F := by
  change 0 ≤ sSup (normValues Ω F)
  exact le_csSup hF (by simp [normValues])
/-- A dimension-dependent bound for the finite sum defining the within gradient. -/
 noncomputable def mcGradFactor (n : ℕ) : ℝ :=
  ∑ i : Fin n, ‖basisVector i‖ * ‖basisVector i‖
/-- The finite-dimensional gradient factor is nonnegative. -/
 lemma mc_gradFactor_nonneg (n : ℕ) : 0 ≤ mcGradFactor n := by
  unfold mcGradFactor
  exact Finset.sum_nonneg (fun i _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
/-- The first derivative trace controls the norm of the within gradient. -/
 lemma mc_grad_le {f : Scalar n}
    (hf : ValuesBounded Ω (dWithin Ω f)) {x : E n} (hx : x ∈ closure Ω) :
    ‖gradWithin Ω f x‖ ≤ supNorm Ω (dWithin Ω f) * mcGradFactor n := by
  have hD := mc_point_le_sup hf hx
  unfold gradWithin
  calc
    ‖∑ i : Fin n, (dWithin Ω f x (basisVector i)) • basisVector i‖ ≤
        ∑ i : Fin n, ‖(dWithin Ω f x (basisVector i)) • basisVector i‖ :=
      norm_sum_le _ _
    _ ≤ ∑ i : Fin n, supNorm Ω (dWithin Ω f) * (‖basisVector i‖ * ‖basisVector i‖) := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul]
      have h₁ := (dWithin Ω f x).le_opNorm (basisVector i)
      have h₂ := mul_le_mul_of_nonneg_right hD (norm_nonneg (basisVector i))
      have h₃ := mul_le_mul_of_nonneg_right (h₁.trans h₂) (norm_nonneg (basisVector i))
      simpa only [mul_assoc] using h₃
    _ = _ := by rw [mcGradFactor, Finset.mul_sum]
/-- The inner positive band is contained in the wider coefficient band. -/
 lemma mc_widen_band {δ M : ℝ} (hδ : 0 < δ) (hδM : δ ≤ M)
    {f : KFun Ω} (hf : InValueBand δ M f) :
    InValueBand (δ / 2) (2 * M) f := by
  intro x
  have hx := hf x
  exact ⟨by linarith only [hδ, hx.1], by linarith only [hδ, hδM, hx.2]⟩
/-- The coefficient bounds give a forcing estimate linear in the first derivative norm. -/
 lemma mc_forcing_norm_le (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ) (P : Parameters) {δ M : ℝ}
    (C : CoefficientBounds H P δ M) {f : KFun Ω}
    (hf : PositiveC1Slice f) (hfB : InValueBand (δ / 2) (2 * M) f) :
    ‖nonlinearForcing H P f‖ ≤
      C.B0 * (supNorm Ω (dWithin Ω (ambient Ω f)) * mcGradFactor n) + C.C0 := by
  have hB0 : 0 ≤ C.B0 := C.nonneg.1
  have hC0 : 0 ≤ C.C0 := C.nonneg.2.1
  have hD0 := mc_sup_nonneg hf.1.2.2
  have hN := mc_gradFactor_nonneg n
  apply (BoundedContinuousFunction.norm_le (by positivity)).2
  intro x
  have hx : (x : E n) ∈ closure Ω := x.property
  have hc := C.bounds f hfB
  have hB := (mc_point_le_sup hc.1 hx).trans hc.2.2.1
  have hC := (mc_point_le_sup hc.2.1 hx).trans hc.2.2.2
  have hG := mc_grad_le hf.1.2.2 hx
  rw [nonlinearForcing_apply hn hΩ H P hf x, rawNonlinearForcing]
  calc
    ‖inner ℝ (driftValue H P f x) (gradWithin Ω (ambient Ω f) x) +
        reactionValue H P f x‖ ≤
        ‖inner ℝ (driftValue H P f x) (gradWithin Ω (ambient Ω f) x)‖ +
          ‖reactionValue H P f x‖ := norm_add_le _ _
    _ ≤ _ := add_le_add
      ((norm_inner_le_norm _ _).trans (mul_le_mul hB hG (norm_nonneg _) hB0)) hC
/-- The forcing has the integrable weighted growth required by Duhamel slicing. -/
theorem mild_prefix_forcing_bound (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ) (P : Parameters)
    {T S : ℝ} {f : KFun Ω} {U : ℝ → KFun Ω}
    (hU : IsMildSolution H P T f U) (hS : 0 < S) (hST : S < T) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
      ∀ t ∈ Ioc 0 S, ‖nonlinearForcing H P (U t)‖ ≤ A * t ^ (-(1 / 2 : ℝ)) + B := by
  obtain ⟨δ, M, hδ, hδM, hband⟩ := mild_prefix_band hΩ H P hU hS.le hST
  obtain ⟨C⟩ := exists_coefficient_bounds hn hΩ H P hδ hδM
  obtain ⟨W, hW0, hW⟩ := hU.weighted S hS hST
  have hN := mc_gradFactor_nonneg n
  have hB0 : 0 ≤ C.B0 := C.nonneg.1
  refine ⟨C.B0 * mcGradFactor n * W, C.C0, by positivity, C.nonneg.2.1, ?_⟩
  intro t ht
  have htT : t ∈ Ioo 0 T := ⟨ht.1, ht.2.trans_lt hST⟩
  have hf : PositiveC1Slice (U t) :=
    ⟨hU.c1 t htT, hU.positive t ⟨ht.1.le, htT.2⟩⟩
  have hfB := mc_widen_band hδ hδM (hband t ⟨ht.1.le, ht.2⟩)
  have hsqrt := Real.sqrt_pos.2 ht.1
  have hw : supNorm Ω (dWithin Ω (ambient Ω (U t))) ≤ W / Real.sqrt t :=
    (le_div_iff₀ hsqrt).mpr (by simpa only [mul_comm] using hW t ht)
  have hp : t ^ (-(1 / 2 : ℝ)) = (Real.sqrt t)⁻¹ := by
    rw [Real.rpow_neg ht.1.le, ← Real.sqrt_eq_rpow]
  calc
    ‖nonlinearForcing H P (U t)‖ ≤
        C.B0 * (supNorm Ω (dWithin Ω (ambient Ω (U t))) * mcGradFactor n) + C.C0 :=
      mc_forcing_norm_le hn hΩ H P C hf hfB
    _ ≤ C.B0 * ((W / Real.sqrt t) * mcGradFactor n) + C.C0 :=
      add_le_add (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hw hN) hB0) le_rfl
    _ = _ := by
      rw [hp, div_eq_mul_inv]
      ring
end
end Chemotaxis.HigherDim.Existence
end

section
open Set Filter Topology MeasureTheory
open scoped ContDiff NNReal
namespace Chemotaxis.HigherDim.Existence
noncomputable section
variable {n : ℕ} {Ω : Set (E n)} {φ : Scalar n}
variable {τ δ M : ℝ} {H : NeumannHeat Ω φ} {P : Parameters}
/-- Multiplication by a nonnegative coefficient consumes at most the prescribed budget. -/
 lemma pc_small_product {a r k x : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r)
    (hk : 0 < k) (hx : x ≤ r / (k * (a + 1))) : a * x ≤ r / k := by
  have ha1 : 0 < a + 1 := by linarith
  have hd : 0 < k * (a + 1) := mul_pos hk ha1
  calc
    _ ≤ a * (r / (k * (a + 1))) := mul_le_mul_of_nonneg_left hx ha
    _ ≤ (a + 1) * (r / (k * (a + 1))) :=
      mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hr hd.le)
    _ = r / k := by
      field_simp
end
end Chemotaxis.HigherDim.Existence
end

open Set Filter Topology MeasureTheory
open scoped ContDiff NNReal
open Chemotaxis
open Chemotaxis.HigherDim
open Chemotaxis.HigherDim.Existence
variable {n : ℕ} {Ω : Set (E n)} {φ : Scalar n}
variable {τ δ M : ℝ} {H : NeumannHeat Ω φ} {P : Parameters}
open InnerProductSpace
open scoped BigOperators

theorem solution (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ) (P : Parameters)
    {T S b : ℝ} {f : KFun Ω} {U W : ℝ → KFun Ω}
    (hU : IsMildSolution H P T f U) (hW : IsMildSolution H P S f W)
    (hb : 0 < b) (hb1 : b ≤ 1) (hbT : b < T) (hbS : b < S)
    (hFcU : ContinuousOn (fun t => nonlinearForcing H P (U t)) (Ioc 0 b))
    (hFcW : ContinuousOn (fun t => nonlinearForcing H P (W t)) (Ioc 0 b)) :
    ∃ q : ℝ, 0 < q ∧ q ≤ b ∧ ∀ t ∈ Icc 0 q, U t = W t := by
  obtain ⟨δU, MU, hδU, hδMU, hbandU⟩ :=
    mild_prefix_band hΩ H P hU hb.le hbT
  obtain ⟨δW, MW, hδW, hδMW, hbandW⟩ :=
    mild_prefix_band hΩ H P hW hb.le hbS
  let d := min δU δW
  let m := max MU MW
  have hd : 0 < d := lt_min hδU hδW
  have hdm : d ≤ m := (min_le_left _ _).trans (hδMU.trans (le_max_left _ _))
  have hbU (t : ℝ) (ht : t ∈ Icc 0 b) : InValueBand (d / 2) (2 * m) (U t) := by
    intro x
    have hx := hbandU t ht x
    have h₁ : d ≤ δU := min_le_left _ _
    have h₂ : MU ≤ m := le_max_left _ _
    exact ⟨by linarith only [hd, h₁, hx.1],
      by linarith only [hd, hdm, h₂, hx.2]⟩
  have hbW (t : ℝ) (ht : t ∈ Icc 0 b) : InValueBand (d / 2) (2 * m) (W t) := by
    intro x
    have hx := hbandW t ht x
    have h₁ : d ≤ δW := min_le_right _ _
    have h₂ : MW ≤ m := le_max_right _ _
    exact ⟨by linarith only [hd, h₁, hx.1],
      by linarith only [hd, hdm, h₂, hx.2]⟩
  obtain ⟨C⟩ := exists_coefficient_bounds hn hΩ H P hd hdm
  obtain ⟨hB, _, hLB, hLC⟩ := C.nonneg
  obtain ⟨GU, hGU0, hGU⟩ := hU.weighted b hb hbT
  obtain ⟨GW, hGW0, hGW⟩ := hW.weighted b hb hbS
  obtain ⟨CH, hCH⟩ := exists_heat_gradient_constant hn hΩ H
  have hCH0 := hCH.1
  let A := C.B0 + C.LB * GW
  let K := (2 + Real.pi * CH) * A
  let L := (1 + 2 * CH) * C.LC
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hL : 0 ≤ L := by dsimp [L]; positivity
  let e := 1 / (4 * (K + 1))
  let g := 1 / (4 * (L + 1))
  have he : 0 < e := by dsimp [e]; positivity
  have hg : 0 < g := by dsimp [g]; positivity
  let q := min b (min (e ^ 2) g)
  have hq : 0 < q := lt_min hb (lt_min (by positivity : 0 < e ^ 2) hg)
  have hqb : q ≤ b := min_le_left _ _
  have hq1 : q ≤ 1 := hqb.trans hb1
  have hqT : q < T := hqb.trans_lt hbT
  have hqS : q < S := hqb.trans_lt hbS
  have hqe : q ≤ e ^ 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hqg : q ≤ g := (min_le_right _ _).trans (min_le_right _ _)
  have hsq : Real.sqrt q ≤ e :=
    (Real.sqrt_le_sqrt hqe).trans_eq (Real.sqrt_sq he.le)
  have hsmallK : K * Real.sqrt q ≤ 1 / 4 :=
    pc_small_product hK (by norm_num : 0 ≤ (1 : ℝ)) (by norm_num : 0 < (4 : ℝ)) hsq
  have hsmallL : L * q ≤ 1 / 4 :=
    pc_small_product hL (by norm_num : 0 ≤ (1 : ℝ)) (by norm_num : 0 < (4 : ℝ)) hqg
  have hsmall : K * Real.sqrt q + L * q ≤ 1 / 2 := by
    linarith only [hsmallK, hsmallL]
  have hcc : Icc (0 : ℝ) q ⊆ Icc 0 b :=
    fun _ ht => ⟨ht.1, ht.2.trans hqb⟩
  have hoc : Ioc (0 : ℝ) q ⊆ Ioc 0 b :=
    fun _ ht => ⟨ht.1, ht.2.trans hqb⟩
  have hccT : Icc (0 : ℝ) q ⊆ Ico 0 T :=
    fun _ ht => ⟨ht.1, ht.2.trans_lt hqT⟩
  have hccS : Icc (0 : ℝ) q ⊆ Ico 0 S :=
    fun _ ht => ⟨ht.1, ht.2.trans_lt hqS⟩
  have hocT : Ioc (0 : ℝ) q ⊆ Ioo 0 T :=
    fun _ ht => ⟨ht.1, ht.2.trans_lt hqT⟩
  have hocS : Ioc (0 : ℝ) q ⊆ Ioo 0 S :=
    fun _ ht => ⟨ht.1, ht.2.trans_lt hqS⟩
  have hregU : C1TimeContinuous Ω (Ioc 0 q) U :=
    ⟨fun t ht => hU.c1 t (hocT ht),
      fun t ht => (hU.c1_continuous t (hocT ht)).mono_left (nhdsWithin_mono t hocT)⟩
  have hregW : C1TimeContinuous Ω (Ioc 0 q) W :=
    ⟨fun t ht => hW.c1 t (hocS ht),
      fun t ht => (hW.c1_continuous t (hocS ht)).mono_left (nhdsWithin_mono t hocS)⟩
  obtain ⟨u, hu⟩ := pc_pack hΩ U (hU.continuous.mono hccT) hregU hGU0
    (fun t ht => hGU t (hoc ht))
  obtain ⟨w, hw⟩ := pc_pack hΩ W (hW.continuous.mono hccS) hregW hGW0
    (fun t ht => hGW t (hoc ht))
  let D := dist u w
  have hD : 0 ≤ D := dist_nonneg
  obtain ⟨hval, hgrad⟩ := weighted_distance_estimates hΩ u w
  let Fu : ℝ → KFun Ω := fun t => nonlinearForcing H P (U t)
  let Fw : ℝ → KFun Ω := fun t => nonlinearForcing H P (W t)
  let F : ℝ → KFun Ω := fun t => Fu t - Fw t
  have hFuc : ContinuousOn Fu (Ioc 0 q) := hFcU.mono hoc
  have hFwc : ContinuousOn Fw (Ioc 0 q) := hFcW.mono hoc
  have hFc : ContinuousOn F (Ioc 0 q) := hFuc.sub hFwc
  have hF : ∀ t ∈ Ioc 0 q, ‖F t‖ ≤ (A * D) * t ^ (-(1 / 2 : ℝ)) + C.LC * D := by
    intro t ht
    have ht' : t ∈ Icc 0 q := ⟨ht.1.le, ht.2⟩
    have hsU : PositiveC1Slice (U t) :=
      ⟨hU.c1 t (hocT ht), hU.positive t (hccT ht')⟩
    have hsW : PositiveC1Slice (W t) :=
      ⟨hW.c1 t (hocS ht), hW.positive t (hccS ht')⟩
    have hvd := hval t ht'
    rw [hu t ht', hw t ht'] at hvd
    have hgd := hgrad t ht
    rw [hu t ht', hw t ht'] at hgd
    have hgd' := _root_.Chemotaxis.HigherDim.Existence.pc_unweight_from_8ec3f30ef1 ht.1 hgd
    have hgw := _root_.Chemotaxis.HigherDim.Existence.pc_unweight_from_8ec3f30ef1 ht.1 (hGW t (hoc ht))
    have hgw0 := _root_.Chemotaxis.HigherDim.Existence.pc_sup_nonneg_from_8ec3f30ef1 hsW.1.2.2
    change ‖nonlinearForcing H P (U t) - nonlinearForcing H P (W t)‖ ≤ _
    calc
      _ ≤ C.B0 * supNorm Ω (dWithin Ω (ambient Ω (U t - W t))) +
          (C.LB * ‖U t - W t‖) * supNorm Ω (dWithin Ω (ambient Ω (W t))) +
          C.LC * ‖U t - W t‖ :=
        pc_forcing_sub_bound hn hΩ H P C hsU hsW (hbU t (hcc ht')) (hbW t (hcc ht'))
      _ ≤ C.B0 * (D * t ^ (-(1 / 2 : ℝ))) +
          (C.LB * D) * (GW * t ^ (-(1 / 2 : ℝ))) + C.LC * D :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_left hgd' hB)
          (mul_le_mul (mul_le_mul_of_nonneg_left hvd hLB) hgw hgw0
            (mul_nonneg hLB hD))) (mul_le_mul_of_nonneg_left hvd hLC)
      _ = _ := by dsimp only [A]; ring
  obtain ⟨AU, BU, hAU, hBU, hFu⟩ :=
    mild_prefix_forcing_bound hn hΩ H P hU hq hqT
  obtain ⟨AW, BW, hAW, hBW, hFw⟩ :=
    mild_prefix_forcing_bound hn hΩ H P hW hq hqS
  have hiu := (duhamel_weighted_regular hn hΩ H hq hq1 hAU hBU hFuc hFu).1
  have hiw := (duhamel_weighted_regular hn hΩ H hq hq1 hAW hBW hFwc hFw).1
  have heq : ∀ t ∈ Icc 0 q,
      weightedEval u t - weightedEval w t = duhamelFrom H 0 F t := by
    intro t ht
    rw [hu t ht, hw t ht]
    rcases eq_or_lt_of_le ht.1 with hz | hp
    · subst t
      (rw [hU.initial, hW.initial, sub_self]; simp [duhamelFrom])
    · have ht' : t ∈ Ioc 0 q := ⟨hp, ht.2⟩
      have hUeq : U t = H.op t f + duhamelFrom H 0 Fu t := hU.mild t (hccT ht)
      have hWeq : W t = H.op t f + duhamelFrom H 0 Fw t := hW.mild t (hccS ht)
      rw [hUeq, hWeq]
      calc
        _ = duhamelFrom H 0 Fu t - duhamelFrom H 0 Fw t := by abel
        _ = duhamelFrom H 0 F t := by
          unfold duhamelFrom
          rw [← integral_sub (hiu t ht') (hiw t ht')]
          apply setIntegral_congr_fun measurableSet_Ioo
          intro s _
          change H.op (t - s) (Fu s) - H.op (t - s) (Fw s) =
            H.op (t - s) (Fu s - Fw s)
          rw [map_sub]
  have hle : D ≤ (K * Real.sqrt q + L * q) * D := by
    calc
      D ≤ (2 + Real.pi * CH) * (A * D) * Real.sqrt q +
          (1 + 2 * CH) * (C.LC * D) * q :=
        pc_duhamel_distance hn hΩ H hq hq1 hCH (mul_nonneg hA hD)
          (mul_nonneg hLC hD) hFc hF u w heq
      _ = _ := by dsimp only [K, L]; ring
  have hzero : D = 0 := by
    have h := hle.trans (mul_le_mul_of_nonneg_right hsmall hD)
    linarith only [h, hD]
  have huw : u = w := dist_eq_zero.mp hzero
  refine ⟨q, hq, hqb, ?_⟩
  intro t ht
  rw [← hu t ht, ← hw t ht, huw]
