-- Prove2me | solution 1 for Chemotaxis.HigherDim.Existence.mild_forcing_holder
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:18:38.235066+00:00
-- url     : https://prove2.me/submissions/17c381a9-724e-4dca-b312-5bd57a052655

import Definitions.hex_84.hex_e1.Def_Chemotaxis_HigherDim_Existence_MildClass
import Mathlib

set_option maxSynthPendingDepth 3

section
open Set Filter Topology InnerProductSpace
open scoped ContDiff BigOperators
open scoped Manifold
namespace Chemotaxis.HigherDim.Existence
noncomputable section
variable {n : ℕ}
variable {Ω : Set (E n)} {φ : Scalar n}
/-- A finite Hölder seminorm controls all increments, including equal points. -/
 lemma je_inc {Y : Type*} [NormedAddCommGroup Y] {g : _root_.Chemotaxis.HigherDim.Existence.E n → Y}
    {θ : ℝ} (hg : HolderFinite Ω θ g) {x y : _root_.Chemotaxis.HigherDim.Existence.E n}
    (hx : x ∈ closure Ω) (hy : y ∈ closure Ω) :
    ‖g x - g y‖ ≤ holderSeminorm Ω θ g * ‖x - y‖ ^ θ := by
  by_cases hxy : x = y
  · subst y
    simp only [sub_self, norm_zero]
    exact mul_nonneg (je_semi_nonneg hg)
      (Real.rpow_nonneg (le_rfl : (0 : ℝ) ≤ 0) θ)
  · have hp := Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)) θ
    have hm : ‖g x - g y‖ / ‖x - y‖ ^ θ ∈ holderValues Ω θ g :=
      Set.mem_insert_of_mem 0 ⟨x, hx, y, hy, hxy, rfl⟩
    exact (div_le_iff₀ hp).mp (le_csSup hg hm)
/-- Difference estimates for Hölder fields. -/
 lemma je_holder_sub {Y : Type*} [NormedAddCommGroup Y] {f g : _root_.Chemotaxis.HigherDim.Existence.E n → Y}
    {θ : ℝ} (hf : HolderRegular Ω θ f) (hg : HolderRegular Ω θ g) :
    HolderRegular Ω θ (fun x => f x - g x) ∧
      holderNorm Ω θ (fun x => f x - g x) ≤ holderNorm Ω θ f + holderNorm Ω θ g := by
  have hv (x : _root_.Chemotaxis.HigherDim.Existence.E n) (hx : x ∈ closure Ω) :
      ‖f x - g x‖ ≤ supNorm Ω f + supNorm Ω g :=
    (norm_sub_le _ _).trans (add_le_add (je_point hf.2.1 hx) (je_point hg.2.1 hx))
  have hd (x : _root_.Chemotaxis.HigherDim.Existence.E n) (hx : x ∈ closure Ω) (y : _root_.Chemotaxis.HigherDim.Existence.E n) (hy : y ∈ closure Ω) :
      ‖(f x - g x) - (f y - g y)‖ ≤
        (holderSeminorm Ω θ f + holderSeminorm Ω θ g) * ‖x - y‖ ^ θ := by
    have he : (f x - g x) - (f y - g y) = (f x - f y) - (g x - g y) := by abel
    rw [he, add_mul]
    exact (norm_sub_le _ _).trans
      (add_le_add (je_inc hf.2.2 hx hy) (je_inc hg.2.2 hx hy))
  obtain ⟨hr, hb⟩ := je_holder_from
    (add_nonneg (je_sup_nonneg hf.2.1) (je_sup_nonneg hg.2.1))
    (add_nonneg (je_semi_nonneg hf.2.2) (je_semi_nonneg hg.2.2))
    (hf.1.sub hg.1) hv hd
  refine ⟨hr, hb.trans_eq ?_⟩
  unfold holderNorm
  ring
end
end Chemotaxis.HigherDim.Existence
end

section
open Set Filter Topology InnerProductSpace
open scoped ContDiff BigOperators
open scoped Manifold
namespace Chemotaxis.HigherDim.Existence
noncomputable section
variable {n : ℕ}
/-- Hölder exponents can be lowered by interpolation with the sup norm. -/
theorem holder_interpolation {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Ω : Set (_root_.Chemotaxis.HigherDim.Existence.E n)} {η θ : ℝ}
    (hη : 0 < η) (hηθ : η < θ) (_hθ1 : θ < 1) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ f : _root_.Chemotaxis.HigherDim.Existence.E n → V, HolderRegular Ω θ f →
        HolderRegular Ω η f ∧
        holderNorm Ω η f ≤
          C * (supNorm Ω f) ^ (1 - η / θ) *
            (holderNorm Ω θ f) ^ (η / θ) := by
  let q := η / θ
  have hθ : 0 < θ := hη.trans hηθ
  have hq0 : 0 < q := div_pos hη hθ
  have hq1 : q < 1 := (div_lt_one hθ).mpr hηθ
  have hq : 0 ≤ 1 - q := sub_nonneg.mpr hq1.le
  refine ⟨3, by norm_num, ?_⟩
  intro f hf
  let A := supNorm Ω f
  let B := holderNorm Ω θ f
  have hA : 0 ≤ A := je_sup_nonneg hf.2.1
  have hS := je_semi_nonneg hf.2.2
  have hAB : A ≤ B := le_add_of_nonneg_right hS
  have hB : 0 ≤ B := hA.trans hAB
  have hL : holderSeminorm Ω θ f ≤ B := le_add_of_nonneg_left hA
  let P := A ^ (1 - q) * B ^ q
  have hP : 0 ≤ P := mul_nonneg (Real.rpow_nonneg hA _) (Real.rpow_nonneg hB _)
  have hAP : A ≤ P := je_mix hA le_rfl hAB hq0.le hq1.le
  have htwo : (2 : ℝ) ^ (1 - q) ≤ 2 := by
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by linarith only [hq0] : 1 - q ≤ 1)
    simpa only [Real.rpow_one] using h
  have heθ : θ * q = η := by dsimp only [q]; field_simp [hθ.ne']
  have hd (x : _root_.Chemotaxis.HigherDim.Existence.E n) (hx : x ∈ closure Ω) (y : _root_.Chemotaxis.HigherDim.Existence.E n) (hy : y ∈ closure Ω) :
      ‖f x - f y‖ ≤ (2 * P) * ‖x - y‖ ^ η := by
    have h₁ : ‖f x - f y‖ ≤ 2 * A := by
      have h := (norm_sub_le _ _).trans
        (add_le_add (je_point hf.2.1 hx) (je_point hf.2.1 hy))
      linarith only [h]
    have h₂ : ‖f x - f y‖ ≤ B * ‖x - y‖ ^ θ :=
      (je_inc hf.2.2 hx hy).trans
        (mul_le_mul_of_nonneg_right hL (Real.rpow_nonneg (norm_nonneg _) _))
    calc
      _ ≤ (2 * A) ^ (1 - q) * (B * ‖x - y‖ ^ θ) ^ q :=
        je_mix (norm_nonneg _) h₁ h₂ hq0.le hq1.le
      _ = (2 : ℝ) ^ (1 - q) * P * ‖x - y‖ ^ η := by
        rw [Real.mul_rpow (by norm_num : 0 ≤ (2 : ℝ)) hA,
          Real.mul_rpow hB (Real.rpow_nonneg (norm_nonneg _) _),
          ← Real.rpow_mul (norm_nonneg (x - y)), heθ]
        dsimp only [P]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right htwo hP)
        (Real.rpow_nonneg (norm_nonneg _) _)
  obtain ⟨hr, hb⟩ := je_holder_from hA (mul_nonneg (by norm_num) hP)
    hf.1 (fun x hx => je_point hf.2.1 hx) hd
  refine ⟨hr, hb.trans ?_⟩
  calc
    A + 2 * P ≤ 3 * P := by linarith only [hAP]
    _ = 3 * A ^ (1 - q) * B ^ q := by dsimp only [P]; ring
/-- Uniform Hölder bounds and sup norm continuity imply weaker Hölder continuity. -/
theorem lower_holder_continuity {X : Type*} [TopologicalSpace X]
    {Ω : Set (_root_.Chemotaxis.HigherDim.Existence.E n)} {φ : Scalar n}
    (_hΩ : IsSmoothBoundedDomain Ω φ)
    {η θ B : ℝ} (hη : 0 < η) (hηθ : η < θ) (hθ1 : θ < 1)
    {A : Set X} {x₀ : X} (hx₀ : x₀ ∈ A) {F : X → KFun Ω}
    (hF : ContinuousWithinAt F A x₀)
    (hreg : ∀ x ∈ A, HolderRegular Ω θ (ambient Ω (F x)))
    (hbound : ∀ x ∈ A, holderNorm Ω θ (ambient Ω (F x)) ≤ B) :
    Tendsto
      (fun x => holderNorm Ω η (ambient Ω (F x - F x₀)))
      (𝓝[A] x₀) (𝓝 0) := by
  obtain ⟨C, hC, hi⟩ := holder_interpolation (V := ℝ) hη hηθ hθ1
  let q := η / θ
  have hθ0 : 0 < θ := hη.trans hηθ
  have hq0 : 0 < q := div_pos hη hθ0
  have hq1 : q < 1 := (div_lt_one hθ0).mpr hηθ
  have hq : 0 < 1 - q := sub_pos.mpr hq1
  have hB0 : 0 ≤ B := (add_nonneg (je_sup_nonneg (hreg x₀ hx₀).2.1)
    (je_semi_nonneg (hreg x₀ hx₀).2.2)).trans (hbound x₀ hx₀)
  have hval : Tendsto (fun x => ‖F x - F x₀‖) (𝓝[A] x₀) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hF
  have hp : Tendsto (fun x => ‖F x - F x₀‖ ^ (1 - q)) (𝓝[A] x₀) (𝓝 0) := by
    have h := ((Real.continuous_rpow_const hq.le).tendsto 0).comp hval
    simpa only [Function.comp_def, Real.zero_rpow hq.ne'] using h
  have hlim : Tendsto (fun x => C * ‖F x - F x₀‖ ^ (1 - q) * (2 * B) ^ q)
      (𝓝[A] x₀) (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using (tendsto_const_nhds.mul hp).mul tendsto_const_nhds
  apply squeeze_zero' ?_ ?_ hlim
  · filter_upwards [self_mem_nhdsWithin] with x hx
    have hd := (je_holder_sub (hreg x hx) (hreg x₀ hx₀)).1
    rw [← je_ambient_sub] at hd
    have hr := (hi _ hd).1
    exact add_nonneg (je_sup_nonneg hr.2.1) (je_semi_nonneg hr.2.2)
  · filter_upwards [self_mem_nhdsWithin] with x hx
    obtain ⟨hd, hb⟩ := je_holder_sub (hreg x hx) (hreg x₀ hx₀)
    rw [← je_ambient_sub] at hd hb
    have hb' : holderNorm Ω θ (ambient Ω (F x - F x₀)) ≤ 2 * B := by
      linarith only [hb, hbound x hx, hbound x₀ hx₀]
    have h0 : 0 ≤ holderNorm Ω θ (ambient Ω (F x - F x₀)) :=
      add_nonneg (je_sup_nonneg hd.2.1) (je_semi_nonneg hd.2.2)
    have hi' := (hi _ hd).2
    rw [(supNorm_ambient Ω (F x - F x₀)).2] at hi'
    exact hi'.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow h0 hb' hq0.le)
      (mul_nonneg (zero_le_one.trans hC) (Real.rpow_nonneg (norm_nonneg _) _)))
end
end Chemotaxis.HigherDim.Existence
end

section
open MeasureTheory Set Filter Topology
noncomputable section
namespace Chemotaxis.HigherDim.Existence
variable {n : ℕ} {Ω : Set (E n)} {φ : E n → ℝ}
/-- H07: time slicing of Duhamel under the weighted forcing hypothesis.
This identity precedes, and does not require, classical lifting. -/
theorem evolution_restart
    (H : NeumannHeat Ω φ)
    {F : ℝ → KFun Ω} {τ A B a t : ℝ}
    (_hτ : 0 < τ) (_hA : 0 ≤ A) (_hB : 0 ≤ B)
    (hFc : ContinuousOn F (Ioc 0 τ))
    (hF : ∀ s ∈ Ioc 0 τ, ‖F s‖ ≤ A * s ^ (-(1 / 2 : ℝ)) + B)
    (ha : 0 ≤ a) (hat : a < t) (htτ : t ≤ τ) (h : KFun Ω) :
    evolutionFrom H 0 h F t =
      H.op (t - a) (evolutionFrom H 0 h F a) + duhamelFrom H a F t := by
  have ht : 0 < t := ha.trans_lt hat
  let G : ℝ → KFun Ω := fun s => H.op (t - s) (F s)
  have hi : IntegrableOn G (Ioo 0 t) volume :=
    (dh_value_integrable_bound H hFc hF ⟨ht, htτ⟩).1
  have hil : IntegrableOn G (Ioo 0 a) volume :=
    hi.mono_set (fun _ hs => ⟨hs.1, hs.2.trans hat⟩)
  have hir : IntegrableOn G (Ioo a t) volume :=
    hi.mono_set (fun _ hs => ⟨ha.trans_lt hs.1, hs.2⟩)
  have hsplit :
      (∫ s in Ioo 0 a, G s) + (∫ s in Ioo a t, G s) = ∫ s in Ioo 0 t, G s := by
    have hl := (intervalIntegrable_iff_integrableOn_Ioo_of_le ha).mpr hil
    have hr := (intervalIntegrable_iff_integrableOn_Ioo_of_le hat.le).mpr hir
    have he := intervalIntegral.integral_add_adjacent_intervals (μ := volume) hl hr
    simpa only [intervalIntegral.integral_of_le ha, intervalIntegral.integral_of_le hat.le,
      intervalIntegral.integral_of_le ht.le, integral_Ioc_eq_integral_Ioo] using he
  have hia : IntegrableOn (fun s => H.op (a - s) (F s)) (Ioo 0 a) volume := by
    rcases eq_or_lt_of_le ha with hzero | hapos
    · subst a
      simp
    · exact (dh_value_integrable_bound H hFc hF ⟨hapos, hat.le.trans htτ⟩).1
  have hprefix : (∫ s in Ioo 0 a, G s) =
      H.op (t - a) (duhamelFrom H 0 F a) := by
    calc
      _ = ∫ s in Ioo 0 a, H.op (t - a) (H.op (a - s) (F s)) := by
        apply setIntegral_congr_fun measurableSet_Ioo
        intro s hs
        have he : t - a + (a - s) = t - s := by ring
        change H.op (t - s) (F s) = H.op (t - a) (H.op (a - s) (F s))
        calc
          _ = H.op (t - a + (a - s)) (F s) := by rw [he]
          _ = _ := by
            rw [H.spec.add (t - a) (a - s) (sub_nonneg.mpr hat.le)
              (sub_nonneg.mpr hs.2.le), ContinuousLinearMap.comp_apply]
      _ = _ := (H.op (t - a)).integral_comp_comm hia
  have hlin : H.op t h = H.op (t - a) (H.op a h) := by
    have he : t - a + a = t := sub_add_cancel t a
    calc
      _ = H.op (t - a + a) h := by rw [he]
      _ = _ := by
        rw [H.spec.add (t - a) a (sub_nonneg.mpr hat.le) ha,
          ContinuousLinearMap.comp_apply]
  unfold evolutionFrom
  simp only [sub_zero, map_add]
  change H.op t h + (∫ s in Ioo 0 t, G s) =
    H.op (t - a) (H.op a h) + H.op (t - a) (duhamelFrom H 0 F a) +
      (∫ s in Ioo a t, G s)
  rw [← hsplit, hprefix, hlin, ← add_assoc]
end Chemotaxis.HigherDim.Existence
end
end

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
/-- Differences of bounded fields are bounded, so their concrete suprema apply pointwise. -/
 lemma mc_point_sub_le {Y : Type*} [NormedAddCommGroup Y]
    {F G : E n → Y} (hF : ValuesBounded Ω F) (hG : ValuesBounded Ω G)
    {x : E n} (hx : x ∈ closure Ω) :
    ‖F x - G x‖ ≤ supNorm Ω (fun y => F y - G y) := by
  have hbd : ValuesBounded Ω (fun y => F y - G y) := by
    change BddAbove (normValues Ω (fun y => F y - G y))
    refine ⟨supNorm Ω F + supNorm Ω G, ?_⟩
    intro r hr
    change r ∈ insert 0 {q | ∃ y ∈ closure Ω, q = ‖F y - G y‖} at hr
    rcases Set.mem_insert_iff.mp hr with h0 | hrest
    · rw [h0]
      exact add_nonneg (mc_sup_nonneg hF) (mc_sup_nonneg hG)
    · rcases hrest with ⟨y, hy, rfl⟩
      exact (norm_sub_le _ _).trans
        (add_le_add (mc_point_le_sup hF hy) (mc_point_le_sup hG hy))
  exact mc_point_le_sup hbd hx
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
/-- Zero ambient representatives commute with subtraction, including outside the closure. -/
 lemma mc_ambient_sub (f g : KFun Ω) :
    ambient Ω (f - g) = ambient Ω f - ambient Ω g := by
  classical
  funext x
  by_cases hx : x ∈ closure Ω
  · simp [ambient, hx]
  · simp [ambient, hx]
/-- The difference of two first-order slices has the required finite derivative trace. -/
 lemma mc_c1_sub (hΩ : IsSmoothBoundedDomain Ω φ)
    {f g : KFun Ω} (hf : C1Regular Ω (ambient Ω f))
    (hg : C1Regular Ω (ambient Ω g)) :
    C1Regular Ω (ambient Ω (f - g)) := by
  apply c1Regular_of_contDiffOn hΩ
  rw [mc_ambient_sub]
  exact hf.1.sub hg.1
/-- Unique within derivatives make the gradient linear on first-order slices. -/
 lemma mc_grad_sub (hΩ : IsSmoothBoundedDomain Ω φ)
    {f g : KFun Ω} (hf : C1Regular Ω (ambient Ω f))
    (hg : C1Regular Ω (ambient Ω g)) {x : E n} (hx : x ∈ closure Ω) :
    gradWithin Ω (ambient Ω (f - g)) x =
      gradWithin Ω (ambient Ω f) x - gradWithin Ω (ambient Ω g) x := by
  have hd : dWithin Ω (ambient Ω (f - g)) x =
      dWithin Ω (ambient Ω f) x - dWithin Ω (ambient Ω g) x := by
    rw [mc_ambient_sub]
    exact fderivWithin_sub (uniqueDiffOn_closure hΩ x hx)
      (hf.1.differentiableOn_one x hx) (hg.1.differentiableOn_one x hx)
  simp only [gradWithin, hd, _root_.sub_apply, sub_smul, Finset.sum_sub_distrib]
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
/-- The forcing difference is controlled by the first-jet distance, with the second slice fixed. -/
 lemma mc_forcing_sub_le (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ) (P : Parameters) {δ M : ℝ}
    (C : CoefficientBounds H P δ M) {f g : KFun Ω}
    (hf : PositiveC1Slice f) (hg : PositiveC1Slice g)
    (hfB : InValueBand (δ / 2) (2 * M) f)
    (hgB : InValueBand (δ / 2) (2 * M) g) :
    ‖nonlinearForcing H P f - nonlinearForcing H P g‖ ≤
      (C.B0 * mcGradFactor n +
        C.LB * (supNorm Ω (dWithin Ω (ambient Ω g)) * mcGradFactor n) + C.LC) *
        c1Norm Ω (ambient Ω (f - g)) := by
  let D : ℝ := c1Norm Ω (ambient Ω (f - g))
  let J : ℝ := supNorm Ω (dWithin Ω (ambient Ω g)) * mcGradFactor n
  have hreg := mc_c1_sub hΩ hf.1 hg.1
  have hvalue : ‖f - g‖ ≤ D := by
    have h := c1_controls_values hreg
    rw [(supNorm_ambient Ω (f - g)).2] at h
    exact h
  have hd : supNorm Ω (dWithin Ω (ambient Ω (f - g))) ≤ D := by
    change _ ≤ supNorm Ω (ambient Ω (f - g)) + _
    rw [(supNorm_ambient Ω (f - g)).2]
    linarith only [norm_nonneg (f - g)]
  have hD0 : 0 ≤ D := (norm_nonneg _).trans hvalue
  have hN := mc_gradFactor_nonneg n
  have hJ0 : 0 ≤ J := mul_nonneg (mc_sup_nonneg hg.1.2.2) hN
  have hB0 : 0 ≤ C.B0 := C.nonneg.1
  have hLB : 0 ≤ C.LB := C.nonneg.2.2.1
  have hLC : 0 ≤ C.LC := C.nonneg.2.2.2
  change ‖nonlinearForcing H P f - nonlinearForcing H P g‖ ≤
    (C.B0 * mcGradFactor n + C.LB * J + C.LC) * D
  apply (BoundedContinuousFunction.norm_le (by positivity)).2
  intro x
  have hx : (x : E n) ∈ closure Ω := x.property
  have hcf := C.bounds f hfB
  have hcg := C.bounds g hgB
  have hdiff := C.differences f g hfB hgB
  let Bf := driftValue H P f x
  let Bg := driftValue H P g x
  let Gf := gradWithin Ω (ambient Ω f) x
  let Gg := gradWithin Ω (ambient Ω g) x
  let Rf := reactionValue H P f x
  let Rg := reactionValue H P g x
  have hBf : ‖Bf‖ ≤ C.B0 := (mc_point_le_sup hcf.1 hx).trans hcf.2.2.1
  have hBd : ‖Bf - Bg‖ ≤ C.LB * D :=
    ((mc_point_sub_le hcf.1 hcg.1 hx).trans hdiff.1).trans
      (mul_le_mul_of_nonneg_left hvalue hLB)
  have hRd : ‖Rf - Rg‖ ≤ C.LC * D :=
    ((mc_point_sub_le hcf.2.1 hcg.2.1 hx).trans hdiff.2).trans
      (mul_le_mul_of_nonneg_left hvalue hLC)
  have hGg : ‖Gg‖ ≤ J := mc_grad_le hg.1.2.2 hx
  have hGd : ‖Gf - Gg‖ ≤ D * mcGradFactor n := by
    change ‖gradWithin Ω (ambient Ω f) x - gradWithin Ω (ambient Ω g) x‖ ≤ _
    rw [← mc_grad_sub hΩ hf.1 hg.1 hx]
    exact (mc_grad_le hreg.2.2 hx).trans (mul_le_mul_of_nonneg_right hd hN)
  change ‖nonlinearForcing H P f x - nonlinearForcing H P g x‖ ≤ _
  rw [nonlinearForcing_apply hn hΩ H P hf x, nonlinearForcing_apply hn hΩ H P hg x]
  change ‖inner ℝ Bf Gf + Rf - (inner ℝ Bg Gg + Rg)‖ ≤ _
  have heq : inner ℝ Bf Gf + Rf - (inner ℝ Bg Gg + Rg) =
      inner ℝ Bf (Gf - Gg) + inner ℝ (Bf - Bg) Gg + (Rf - Rg) := by
    rw [inner_sub_right, inner_sub_left]
    ring
  rw [heq]
  calc
    ‖inner ℝ Bf (Gf - Gg) + inner ℝ (Bf - Bg) Gg + (Rf - Rg)‖ ≤
        ‖inner ℝ Bf (Gf - Gg)‖ + ‖inner ℝ (Bf - Bg) Gg‖ + ‖Rf - Rg‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ C.B0 * (D * mcGradFactor n) + (C.LB * D) * J + C.LC * D := by
      exact add_le_add (add_le_add
        ((norm_inner_le_norm _ _).trans
          (mul_le_mul hBf hGd (norm_nonneg _) hB0))
        ((norm_inner_le_norm _ _).trans
          (mul_le_mul hBd hGg (norm_nonneg _) (mul_nonneg hLB hD0)))) hRd
    _ = _ := by ring
/-- The nonlinear forcing is continuous on every compact positive-time slab. -/
theorem mild_forcing_continuous (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ) (P : Parameters)
    {T a b : ℝ} {f : KFun Ω} {U : ℝ → KFun Ω}
    (hU : IsMildSolution H P T f U)
    (ha : 0 < a) (hab : a ≤ b) (hbT : b < T) :
    ContinuousOn (fun t => nonlinearForcing H P (U t)) (Icc a b) := by
  obtain ⟨δ, M, hδ, hδM, hband⟩ :=
    mild_prefix_band hΩ H P hU (ha.le.trans hab) hbT
  obtain ⟨C⟩ := exists_coefficient_bounds hn hΩ H P hδ hδM
  have hsub : Icc a b ⊆ Ioo 0 T := by
    intro t ht
    exact ⟨ha.trans_le ht.1, ht.2.trans_lt hbT⟩
  have hslice (t : ℝ) (ht : t ∈ Icc a b) : PositiveC1Slice (U t) :=
    ⟨hU.c1 t (hsub ht), hU.positive t ⟨(hsub ht).1.le, (hsub ht).2⟩⟩
  have hb (t : ℝ) (ht : t ∈ Icc a b) : InValueBand (δ / 2) (2 * M) (U t) :=
    mc_widen_band hδ hδM (hband t ⟨ha.le.trans ht.1, ht.2⟩)
  intro t ht
  let J : ℝ := supNorm Ω (dWithin Ω (ambient Ω (U t))) * mcGradFactor n
  let L : ℝ := C.B0 * mcGradFactor n + C.LB * J + C.LC
  have hJ : 0 ≤ J :=
    mul_nonneg (mc_sup_nonneg (hslice t ht).1.2.2) (mc_gradFactor_nonneg n)
  have hL : 0 ≤ L := by
    dsimp [L]
    exact add_nonneg (add_nonneg (mul_nonneg C.nonneg.1 (mc_gradFactor_nonneg n))
      (mul_nonneg C.nonneg.2.2.1 hJ)) C.nonneg.2.2.2
  have hconv := (hU.c1_continuous t (hsub ht)).mono_left (nhdsWithin_mono t hsub)
  apply Metric.tendsto_nhds.mpr
  intro e he
  have hL1 : 0 < L + 1 := by linarith only [hL]
  have hevt := Metric.tendsto_nhds.mp hconv (e / (L + 1)) (div_pos he hL1)
  have hmem : ∀ᶠ s in 𝓝[Icc a b] t, s ∈ Icc a b := self_mem_nhdsWithin
  filter_upwards [hmem, hevt] with s hs hs'
  let D : ℝ := c1Norm Ω (ambient Ω (U s - U t))
  have hsmall : |D| < e / (L + 1) := by
    simpa only [D, Real.dist_eq, sub_zero] using hs'
  have hsmall' : |D| * (L + 1) < e := (lt_div_iff₀ hL1).mp hsmall
  have hdiff : ‖nonlinearForcing H P (U s) - nonlinearForcing H P (U t)‖ ≤ L * D :=
    mc_forcing_sub_le hn hΩ H P C (hslice s hs) (hslice t ht) (hb s hs) (hb t ht)
  rw [dist_eq_norm]
  calc
    ‖nonlinearForcing H P (U s) - nonlinearForcing H P (U t)‖ ≤ L * D := hdiff
    _ ≤ L * |D| := mul_le_mul_of_nonneg_left (le_abs_self _) hL
    _ < e := by nlinarith only [hsmall', abs_nonneg D]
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
open Set Filter Topology MeasureTheory Laplacian
open scoped ContDiff BigOperators
namespace Chemotaxis.HigherDim.Existence
noncomputable section
variable {n : ℕ} {Ω : Set (E n)} {φ : Scalar n}
/-- The forcing is continuous on a positive prefix, including its right endpoint. -/
 theorem ms_forcing_prefix_continuous (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ) (P : Parameters)
    {T b : ℝ} {f : KFun Ω} {U : ℝ → KFun Ω}
    (hU : IsMildSolution H P T f U) (hbT : b < T) :
    ContinuousOn (fun t => nonlinearForcing H P (U t)) (Ioc 0 b) := by
  apply continuousOn_of_locally_continuousOn
  intro t ht
  have ht0 : 0 < t := ht.1
  have htb : t ≤ b := ht.2
  have hhalf : 0 < t / 2 := by linarith
  have hhalf' : t / 2 < t := by linarith
  refine ⟨Ioi (t / 2), isOpen_Ioi, hhalf', ?_⟩
  apply (mild_forcing_continuous hn hΩ H P hU hhalf (by linarith) hbT).mono
  intro s hs
  exact ⟨hs.2.le, hs.1.2⟩
/-- The signal can be written as the resolvent of the scaled positive-part source,
avoiding any separate scaling argument for concrete derivative norms. -/
 theorem ms_signal_as_resolvent (H : NeumannHeat Ω φ) (P : Parameters)
    (f : KFun Ω) :
    signalValue H P f =
      resolventValue H P.μ (P.ν • positivePartPower P.γ P.γ_pos f) := by
  unfold signalValue
  rw [← resolventOperator_apply H P.μ_pos (positivePartPower P.γ P.γ_pos f),
    ← resolventOperator_apply H P.μ_pos (P.ν • positivePartPower P.γ P.γ_pos f)]
  exact (map_smul (resolventOperator H P.μ_pos) P.ν _).symm
/-- The pointwise value band bounds the norm of the positive-part source. -/
 theorem ms_source_norm (P : Parameters) {δ M : ℝ} (hδ : 0 < δ)
    (hδM : δ ≤ M) {f : KFun Ω} (hf : InValueBand δ M f) :
    ‖P.ν • positivePartPower P.γ P.γ_pos f‖ ≤ P.ν * M ^ P.γ := by
  have hM : 0 ≤ M := hδ.le.trans hδM
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos P.ν_pos]
  apply mul_le_mul_of_nonneg_left _ P.ν_pos.le
  apply (BoundedContinuousFunction.norm_le (Real.rpow_nonneg hM _)).2
  intro x
  change ‖(max (ambient Ω f (x : E n)) 0) ^ P.γ‖ ≤ M ^ P.γ
  rw [ambient_apply f x.property, max_eq_left (hδ.le.trans (hf x).1),
    Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hδ.le.trans (hf x).1) _)]
  exact Real.rpow_le_rpow (hδ.le.trans (hf x).1) (hf x).2 P.γ_pos.le
/-- N09a: bounded forcing first gives uniform half-Hölder first derivative traces. -/
theorem mild_first_holder (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ) (P : Parameters)
    {T a b : ℝ} {f : KFun Ω} {U : ℝ → KFun Ω}
    (hU : IsMildSolution H P T f U)
    (ha : 0 < a) (hab : a < b) (hbT : b < T) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc a b,
      C1HolderRegular Ω (1 / 2) (ambient Ω (U t)) ∧
      C1HolderRegular Ω (1 / 2) (ambient Ω (signalValue H P (U t))) ∧
      c1HolderNorm Ω (1 / 2) (ambient Ω (U t)) +
        c1HolderNorm Ω (1 / 2) (ambient Ω (signalValue H P (U t))) ≤ B := by
  let a₀ : ℝ := a / 2
  have ha₀ : 0 < a₀ := by dsimp [a₀]; linarith
  have ha₀a : a₀ < a := by dsimp [a₀]; linarith
  have hb : 0 < b := ha.trans hab
  let F : ℝ → KFun Ω := fun t => nonlinearForcing H P (U t)
  have hFc : ContinuousOn F (Ioc 0 b) :=
    ms_forcing_prefix_continuous hn hΩ H P hU hbT
  obtain ⟨A, D, hA, hD, hbound⟩ := mild_prefix_forcing_bound hn hΩ H P hU hb hbT
  have hFc' : ContinuousOn F (Icc a₀ b) :=
    hFc.mono (fun _ ht => ⟨ha₀.trans_le ht.1, ht.2⟩)
  obtain ⟨L, hL⟩ := isCompact_Icc.exists_bound_of_continuousOn hFc'
  obtain ⟨C, hC, hupgrade⟩ :=
    evolution_first_upgrade hn hΩ H ha₀a hab
      (θ := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have hu := hupgrade (U a₀) F |L| (abs_nonneg L) hFc'
    (fun s hs => (hL s hs).trans (le_abs_self L))
  have hrestart : ∀ t ∈ Icc a b, U t = evolutionFrom H a₀ (U a₀) F t := by
    intro t ht
    have htT : t ∈ Ico 0 T := ⟨ha.le.trans ht.1, ht.2.trans_lt hbT⟩
    have ha₀T : a₀ ∈ Ico 0 T :=
      ⟨ha₀.le, ha₀a.trans (hab.trans hbT)⟩
    have htEq : U t = evolutionFrom H 0 f F t := by
      simpa only [evolutionFrom, sub_zero, duhamelFrom, F] using hU.mild t htT
    have haEq : U a₀ = evolutionFrom H 0 f F a₀ := by
      simpa only [evolutionFrom, sub_zero, duhamelFrom, F] using hU.mild a₀ ha₀T
    (rw [htEq, evolution_restart H hb hA hD hFc hbound ha₀.le
      (ha₀a.trans_le ht.1) ht.2 f, ← haEq]; rfl)
  obtain ⟨δ, M, hδ, hδM, hband⟩ :=
    mild_prefix_band hΩ H P hU hb.le hbT
  obtain ⟨R, hR, hres⟩ :=
    resolvent_first_holder hn hΩ H P.μ_pos (θ := (1 / 2 : ℝ))
      (by norm_num) (by norm_num)
  refine ⟨C * (‖U a₀‖ + |L|) + R * (P.ν * M ^ P.γ), ?_, ?_⟩
  · exact add_nonneg (mul_nonneg hC.le (add_nonneg (norm_nonneg _) (abs_nonneg _)))
      (mul_nonneg hR (mul_nonneg P.ν_pos.le (Real.rpow_nonneg (hδ.le.trans hδM) _)))
  · intro t ht
    have hr := hu.1.1 t ht
    have he := hu.2 t ht
    have hreg : C1HolderRegular Ω (1 / 2) (ambient Ω (U t)) := by
      rw [hrestart t ht]
      exact ⟨hr, he.1⟩
    have hUbd : c1HolderNorm Ω (1 / 2) (ambient Ω (U t)) ≤
        C * (‖U a₀‖ + |L|) := by
      rw [hrestart t ht]
      exact he.2
    have hv := hres (P.ν • positivePartPower P.γ P.γ_pos (U t))
    have hVbd : c1HolderNorm Ω (1 / 2) (ambient Ω (signalValue H P (U t))) ≤
        R * (P.ν * M ^ P.γ) := by
      rw [ms_signal_as_resolvent H P (U t)]
      exact hv.2.2.trans (mul_le_mul_of_nonneg_left
        (ms_source_norm P hδ hδM (hband t ⟨ha.le.trans ht.1, ht.2⟩)) hR)
    refine ⟨hreg, ?_, add_le_add hUbd hVbd⟩
    rw [ms_signal_as_resolvent H P (U t)]
    exact hv.1
/-- A finite supremum bounds each norm on the closure. -/
 lemma ms_half_point {Y : Type*} [NormedAddCommGroup Y] {g : E n → Y}
    (hg : ValuesBounded Ω g) {x : E n} (hx : x ∈ closure Ω) :
    ‖g x‖ ≤ supNorm Ω g :=
  le_csSup hg (Set.mem_insert_of_mem 0 ⟨x, hx, rfl⟩)
/-- Each finite value supremum is nonnegative. -/
 lemma ms_half_sup_nonneg {Y : Type*} [NormedAddCommGroup Y] {g : E n → Y}
    (hg : ValuesBounded Ω g) : 0 ≤ supNorm Ω g :=
  le_csSup hg (Set.mem_insert 0 _)
/-- The finite Hölder seminorm is nonnegative. -/
 lemma ms_half_semi_nonneg {Y : Type*} [NormedAddCommGroup Y] {g : E n → Y}
    (hg : HolderFinite Ω (1 / 2) g) : 0 ≤ holderSeminorm Ω (1 / 2) g :=
  le_csSup hg (Set.mem_insert 0 _)
/-- A bound for the half-Hölder seminorm gives the corresponding increment estimate. -/
 lemma ms_half_increment {Y : Type*} [NormedAddCommGroup Y] {g : E n → Y}
    (hg : HolderFinite Ω (1 / 2) g) {R : ℝ}
    (hR : holderSeminorm Ω (1 / 2) g ≤ R)
    {x y : E n} (hx : x ∈ closure Ω) (hy : y ∈ closure Ω) :
    ‖g x - g y‖ ≤ R * ‖x - y‖ ^ (1 / 2 : ℝ) := by
  by_cases he : x = y
  · subst y
    simp
  · have hp : 0 < ‖x - y‖ ^ (1 / 2 : ℝ) :=
      Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr he)) _
    have hmem : ‖g x - g y‖ / ‖x - y‖ ^ (1 / 2 : ℝ) ∈
        holderValues Ω (1 / 2) g :=
      Set.mem_insert_of_mem 0 ⟨x, hx, y, hy, he, rfl⟩
    exact (div_le_iff₀ hp).mp ((le_csSup hg hmem).trans hR)
/-- Pointwise value and increment bounds control the concrete Hölder norm. -/
 lemma ms_half_from_bounds {g : Scalar n} {A L : ℝ}
    (hA : 0 ≤ A) (hL : 0 ≤ L) (hc : ContinuousOn g (closure Ω))
    (hv : ∀ x ∈ closure Ω, ‖g x‖ ≤ A)
    (hd : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
      ‖g x - g y‖ ≤ L * ‖x - y‖ ^ (1 / 2 : ℝ)) :
    HolderRegular Ω (1 / 2) g ∧ holderNorm Ω (1 / 2) g ≤ A + L := by
  have hs : ∀ r ∈ normValues Ω g, r ≤ A := by
    intro r hr
    change r ∈ insert 0 {v | ∃ x ∈ closure Ω, v = ‖g x‖} at hr
    rcases Set.mem_insert_iff.mp hr with h | h
    · rw [h]
      exact hA
    · obtain ⟨x, hx, rfl⟩ := h
      exact hv x hx
  have hh : ∀ r ∈ holderValues Ω (1 / 2) g, r ≤ L := by
    intro r hr
    change r ∈ insert 0 {v | ∃ x ∈ closure Ω, ∃ y ∈ closure Ω,
      x ≠ y ∧ v = ‖g x - g y‖ / ‖x - y‖ ^ (1 / 2 : ℝ)} at hr
    rcases Set.mem_insert_iff.mp hr with h | h
    · rw [h]
      exact hL
    · obtain ⟨x, hx, y, hy, hxy, rfl⟩ := h
      have hp : 0 < ‖x - y‖ ^ (1 / 2 : ℝ) :=
        Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)) _
      exact (div_le_iff₀ hp).mpr (hd x hx y hy)
  refine ⟨⟨hc, ⟨A, hs⟩, ⟨L, hh⟩⟩, ?_⟩
  exact add_le_add (csSup_le ⟨0, Set.mem_insert 0 _⟩ hs)
    (csSup_le ⟨0, Set.mem_insert 0 _⟩ hh)
/-- The within-gradient coordinates represent the within derivative by the Riesz map. -/
 lemma ms_half_grad_repr (g : Scalar n) (x : E n) :
    gradWithin Ω g x = (InnerProductSpace.toDual ℝ (E n)).symm (dWithin Ω g x) := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let w := (InnerProductSpace.toDual ℝ (E n)).symm (dWithin Ω g x)
  calc
    gradWithin Ω g x = ∑ i : Fin n, inner ℝ (b i) w • b i := by
      unfold gradWithin
      apply Finset.sum_congr rfl
      intro i _
      have hbi : b i = basisVector i := by
        simp only [b, basisVector, EuclideanSpace.basisFun_apply]
      have hi : inner ℝ (b i) w = dWithin Ω g x (b i) := by
        rw [real_inner_comm]
        exact InnerProductSpace.toDual_symm_apply
      rw [hi, hbi]
    _ = w := b.sum_repr' w
/-- The first-order Hölder norm is nonnegative on its stated regularity class. -/
 lemma ms_half_c1holder_nonneg {g : Scalar n}
    (hg : C1HolderRegular Ω (1 / 2) g) :
    0 ≤ c1HolderNorm Ω (1 / 2) g :=
  add_nonneg
    (add_nonneg (ms_half_sup_nonneg hg.1.2.1) (ms_half_sup_nonneg hg.1.2.2))
    (ms_half_semi_nonneg hg.2)
/-- One first-order half-Hölder budget bounds both values and gradients,
and both of their half-Hölder increments. -/
 theorem ms_half_slice_data (hΩ : IsSmoothBoundedDomain Ω φ) {B : ℝ}
    (hB : 0 ≤ B) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ g : Scalar n,
      C1HolderRegular Ω (1 / 2) g → c1HolderNorm Ω (1 / 2) g ≤ B →
      (∀ x ∈ closure Ω, ‖g x‖ ≤ R ∧ ‖gradWithin Ω g x‖ ≤ R) ∧
      ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
        ‖g x - g y‖ ≤ R * ‖x - y‖ ^ (1 / 2 : ℝ) ∧
        ‖gradWithin Ω g x - gradWithin Ω g y‖ ≤ R * ‖x - y‖ ^ (1 / 2 : ℝ) := by
  obtain ⟨I, hI, hinterp⟩ := c1_to_holder_interpolation hΩ
    (θ := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  let R := I * B
  have hR : 0 ≤ R := mul_nonneg (zero_le_one.trans hI) hB
  have hBR : B ≤ R := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hI hB
  refine ⟨R, hR, ?_⟩
  intro g hg hgb
  have hv0 := ms_half_sup_nonneg hg.1.2.1
  have hd0 := ms_half_sup_nonneg hg.1.2.2
  have hh0 := ms_half_semi_nonneg hg.2
  have hc1 : c1Norm Ω g ≤ B := (c1Holder_controls_c1 hg).2.trans hgb
  have hv : supNorm Ω g ≤ B := (c1_controls_values hg.1).trans hc1
  have hd : supNorm Ω (dWithin Ω g) ≤ B := by
    exact (le_add_of_nonneg_left hv0).trans hc1
  have hsemi : holderSeminorm Ω (1 / 2) (dWithin Ω g) ≤ B := by
    exact (le_add_of_nonneg_left (add_nonneg hv0 hd0)).trans hgb
  have hc10 : 0 ≤ c1Norm Ω g := add_nonneg hv0 hd0
  obtain ⟨hreg, hbound⟩ := hinterp g hg.1
  have hpow (r : ℝ) (hr : 0 ≤ r) :
      r ^ (1 - (1 / 2 : ℝ)) * r ^ (1 / 2 : ℝ) = r := by
    rw [← Real.rpow_add_of_nonneg hr
      (by norm_num : 0 ≤ (1 : ℝ) - 1 / 2) (by norm_num : 0 ≤ (1 / 2 : ℝ))]
    norm_num
  have hV : holderNorm Ω (1 / 2) g ≤ R := by
    calc
      _ ≤ I * (supNorm Ω g) ^ (1 - (1 / 2 : ℝ)) *
          (c1Norm Ω g) ^ (1 / 2 : ℝ) := hbound
      _ ≤ I * B ^ (1 - (1 / 2 : ℝ)) * B ^ (1 / 2 : ℝ) := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow hv0 hv (by norm_num)) (zero_le_one.trans hI)
        · exact Real.rpow_le_rpow hc10 hc1 (by norm_num)
        · exact Real.rpow_nonneg hc10 _
        · positivity
      _ = R := by rw [mul_assoc, hpow B hB]
  have hvs : holderSeminorm Ω (1 / 2) g ≤ R :=
    (le_add_of_nonneg_left hv0).trans hV
  refine ⟨?_, ?_⟩
  · intro x hx
    refine ⟨(ms_half_point hg.1.2.1 hx).trans (hv.trans hBR), ?_⟩
    rw [ms_half_grad_repr, LinearIsometryEquiv.norm_map]
    exact (ms_half_point hg.1.2.2 hx).trans (hd.trans hBR)
  · intro x hx y hy
    refine ⟨ms_half_increment hreg.2.2 hvs hx hy, ?_⟩
    rw [ms_half_grad_repr (Ω := Ω) g x, ms_half_grad_repr (Ω := Ω) g y,
      ← map_sub, LinearIsometryEquiv.norm_map]
    exact ms_half_increment hg.2 (hsemi.trans hBR) hx hy
/-- The finite-dimensional space of the two values and their two gradients. -/
 abbrev MSJet (n : ℕ) := ℝ × (ℝ × (E n × E n))
/-- The expanded forcing as a scalar function of the value-gradient tuple.
The squared signal-gradient norm is written as its self inner product. -/
 def msJetForcing (P : Parameters) (q : MSJet n) : ℝ :=
  inner ℝ
    ((-P.χ * P.m * q.1 ^ (P.m - 1) * (1 + q.2.1) ^ (-P.β)) • q.2.2.2)
    q.2.2.1 +
    (-P.χ * q.1 ^ P.m *
      ((1 + q.2.1) ^ (-P.β) * (P.μ * q.2.1 - P.ν * q.1 ^ P.γ) -
        P.β * (1 + q.2.1) ^ (-P.β - 1) * inner ℝ q.2.2.2 q.2.2.2) +
      q.1 * (P.a - P.b * q.1 ^ P.α))
/-- The forcing is smooth in its four inputs where its two real power bases
are positive. The self inner product is smooth even at zero gradient. -/
 theorem ms_jet_forcing_smooth (P : Parameters) :
    ContDiffOn ℝ 1 (msJetForcing (n := n) P)
      {q : MSJet n | 0 < q.1 ∧ 0 < 1 + q.2.1} := by
  intro q hq
  change 0 < q.1 ∧ 0 < 1 + q.2.1 at hq
  apply ContDiffAt.contDiffWithinAt
  have hu : ContDiffAt ℝ 1 (fun p : MSJet n => p.1) q := by fun_prop
  have hv : ContDiffAt ℝ 1 (fun p : MSJet n => p.2.1) q := by fun_prop
  have hgu : ContDiffAt ℝ 1 (fun p : MSJet n => p.2.2.1) q := by fun_prop
  have hgv : ContDiffAt ℝ 1 (fun p : MSJet n => p.2.2.2) q := by fun_prop
  have hb : ContDiffAt ℝ 1 (fun p : MSJet n => 1 + p.2.1) q :=
    contDiffAt_const.add hv
  have hp (r : ℝ) : ContDiffAt ℝ 1 (fun p : MSJet n => p.1 ^ r) q :=
    hu.rpow_const_of_ne hq.1.ne'
  have hs (r : ℝ) : ContDiffAt ℝ 1 (fun p : MSJet n => (1 + p.2.1) ^ r) q :=
    hb.rpow_const_of_ne hq.2.ne'
  have hD : ContDiffAt ℝ 1
      (fun p : MSJet n => (-P.χ * P.m * p.1 ^ (P.m - 1) *
        (1 + p.2.1) ^ (-P.β)) • p.2.2.2) q :=
    ((contDiffAt_const.mul (hp (P.m - 1))).mul (hs (-P.β))).smul hgv
  have hC : ContDiffAt ℝ 1
      (fun p : MSJet n => -P.χ * p.1 ^ P.m *
        ((1 + p.2.1) ^ (-P.β) * (P.μ * p.2.1 - P.ν * p.1 ^ P.γ) -
          P.β * (1 + p.2.1) ^ (-P.β - 1) * inner ℝ p.2.2.2 p.2.2.2) +
        p.1 * (P.a - P.b * p.1 ^ P.α)) q :=
    ((contDiffAt_const.mul (hp P.m)).mul
      (((hs (-P.β)).mul ((contDiffAt_const.mul hv).sub
        (contDiffAt_const.mul (hp P.γ)))).sub
        ((contDiffAt_const.mul (hs (-P.β - 1))).mul (hgv.inner ℝ hgv)))).add
      (hu.mul (contDiffAt_const.sub (contDiffAt_const.mul (hp P.α))))
  exact (hD.inner ℝ hgu).add hC
/-- On a compact convex positive band of value-gradient tuples the expanded
forcing is uniformly bounded and Lipschitz. -/
 theorem ms_jet_forcing_bound (P : Parameters) {δ M R : ℝ}
    (hδ : 0 < δ) :
    let K : Set (MSJet n) := Icc δ M ×ˢ (Icc 0 R ×ˢ
      (Metric.closedBall (0 : E n) R ×ˢ Metric.closedBall (0 : E n) R))
    ∃ C : ℝ, 0 ≤ C ∧ (∀ x ∈ K, ‖msJetForcing P x‖ ≤ C) ∧
      ∀ x ∈ K, ∀ y ∈ K, ‖msJetForcing P x - msJetForcing P y‖ ≤ C * ‖x - y‖ := by
  dsimp only
  let K : Set (MSJet n) := Icc δ M ×ˢ (Icc 0 R ×ˢ
    (Metric.closedBall (0 : E n) R ×ˢ Metric.closedBall (0 : E n) R))
  let O : Set (MSJet n) := {q | 0 < q.1 ∧ 0 < 1 + q.2.1}
  let G := msJetForcing (n := n) P
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)))
  have hconv : Convex ℝ K := (convex_Icc _ _).prod ((convex_Icc _ _).prod
    ((convex_closedBall _ _).prod (convex_closedBall _ _)))
  have hO : IsOpen O := by
    have h1 : Continuous (fun q : MSJet n => q.1) := continuous_fst
    have h2 : Continuous (fun q : MSJet n => 1 + q.2.1) := by fun_prop
    exact (isOpen_lt continuous_const h1).inter (isOpen_lt continuous_const h2)
  have hKO : K ⊆ O := by
    intro p hp
    change p.1 ∈ Icc δ M ∧ p.2.1 ∈ Icc 0 R ∧
      p.2.2.1 ∈ Metric.closedBall (0 : E n) R ∧
      p.2.2.2 ∈ Metric.closedBall (0 : E n) R at hp
    change 0 < p.1 ∧ 0 < 1 + p.2.1
    exact ⟨hδ.trans_le hp.1.1, by linarith only [hp.2.1.1]⟩
  have hG : ContDiffOn ℝ 1 G O := ms_jet_forcing_smooth P
  have hD : ContinuousOn (fderiv ℝ G) O :=
    hG.continuousOn_fderiv_of_isOpen hO le_rfl
  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn (hG.continuousOn.mono hKO)
  obtain ⟨L, hL⟩ := hK.exists_bound_of_continuousOn (hD.mono hKO)
  let C := max 0 (max A L)
  have hC : 0 ≤ C := le_max_left _ _
  refine ⟨C, hC, ?_, ?_⟩
  · intro x hx
    exact (hA x hx).trans ((le_max_left A L).trans (le_max_right 0 _))
  · intro x hx y hy
    apply hconv.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) _ _ hy hx
    · intro z hz
      exact (hG.contDiffAt (hO.mem_nhds (hKO hz))).differentiableAt_one
    · intro z hz
      exact (hL z hz).trans ((le_max_right A L).trans (le_max_right 0 _))
/-- Evaluation of a bounded continuous function is relatively continuous
for its zero ambient representative. -/
 lemma ms_half_ambient_cont (g : KFun Ω) :
    ContinuousOn (ambient Ω g) (closure Ω) := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  change Continuous (fun x : ↥(closure Ω) => ambient Ω g x)
  have he : (fun x : ↥(closure Ω) => ambient Ω g x) = fun x => g x :=
    funext fun x => ambient_apply g x.property
  rw [he]
  exact g.continuous
end
end Chemotaxis.HigherDim.Existence
end

open Set Filter Topology MeasureTheory Laplacian
open scoped ContDiff BigOperators
open Chemotaxis
open Chemotaxis.HigherDim
open Chemotaxis.HigherDim.Existence
variable {n : ℕ} {Ω : Set (E n)} {φ : Scalar n}

theorem solution (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ) (P : Parameters)
    {T a b : ℝ} {f : KFun Ω} {U : ℝ → KFun Ω}
    (hU : IsMildSolution H P T f U)
    (ha : 0 < a) (hab : a < b) (hbT : b < T) :
    HolderTimeContinuous Ω (1 / 4) (Icc a b)
      (fun t => nonlinearForcing H P (U t)) ∧
      ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc a b,
        HolderRegular Ω (1 / 2) (ambient Ω (nonlinearForcing H P (U t))) ∧
        holderNorm Ω (1 / 2) (ambient Ω (nonlinearForcing H P (U t))) ≤ B := by
  obtain ⟨δ, M, hδ, hδM, hband⟩ := mild_prefix_band hΩ H P hU
    (ha.le.trans hab.le) hbT
  obtain ⟨B, hB, hfirst⟩ := mild_first_holder hn hΩ H P hU ha hab hbT
  obtain ⟨R, hR, hdata⟩ := ms_half_slice_data hΩ hB
  obtain ⟨C, hC, hsize, hLip⟩ := ms_jet_forcing_bound (n := n) P
    (M := M) (R := R) hδ
  let F : ℝ → KFun Ω := fun t => nonlinearForcing H P (U t)
  have hsub : Icc a b ⊆ Ioo 0 T :=
    fun _ ht => ⟨ha.trans_le ht.1, ht.2.trans_lt hbT⟩
  have hhalf : ∀ t ∈ Icc a b,
      HolderRegular Ω (1 / 2) (ambient Ω (F t)) ∧
        holderNorm Ω (1 / 2) (ambient Ω (F t)) ≤ C + C * R := by
    intro t ht
    let u := ambient Ω (U t)
    let v := ambient Ω (signalValue H P (U t))
    let Z : E n → MSJet n := fun x =>
      (u x, (v x, (gradWithin Ω u x, gradWithin Ω v x)))
    have htT : t ∈ Ico 0 T := ⟨(hsub ht).1.le, (hsub ht).2⟩
    have hbandt := hband t ⟨htT.1, ht.2⟩
    have hs : PositiveC1Slice (U t) := ⟨hU.c1 t (hsub ht), hU.positive t htT⟩
    obtain ⟨hu, hv, hsum⟩ := hfirst t ht
    have hub : c1HolderNorm Ω (1 / 2) u ≤ B :=
      (le_add_of_nonneg_right (ms_half_c1holder_nonneg hv)).trans hsum
    have hvb : c1HolderNorm Ω (1 / 2) v ≤ B :=
      (le_add_of_nonneg_left (ms_half_c1holder_nonneg hu)).trans hsum
    obtain ⟨huval, huinc⟩ := hdata u hu hub
    obtain ⟨hvval, hvinc⟩ := hdata v hv hvb
    have hvpos (x : E n) (hx : x ∈ closure Ω) : 0 ≤ v x := by
      change 0 ≤ ambient Ω (signalValue H P (U t)) x
      rw [ambient_apply _ hx, ms_signal_as_resolvent]
      apply (resolvent_order_bound H P.μ_pos _).2.1
      intro y
      change 0 ≤ P.ν * (max (ambient Ω (U t) y) 0) ^ P.γ
      exact mul_nonneg P.ν_pos.le (Real.rpow_nonneg (le_max_right _ _) _)
    have hZ (x : E n) (hx : x ∈ closure Ω) :
        Z x ∈ Icc δ M ×ˢ (Icc 0 R ×ˢ
          (Metric.closedBall (0 : E n) R ×ˢ Metric.closedBall (0 : E n) R)) := by
      change u x ∈ Icc δ M ∧ v x ∈ Icc 0 R ∧
        gradWithin Ω u x ∈ Metric.closedBall (0 : E n) R ∧
        gradWithin Ω v x ∈ Metric.closedBall (0 : E n) R
      refine ⟨?_, ⟨hvpos x hx, ?_⟩, ?_, ?_⟩
      · change ambient Ω (U t) x ∈ Icc δ M
        rw [ambient_apply _ hx]
        exact hbandt ⟨x, hx⟩
      · exact (le_abs_self (v x)).trans
          (by simpa only [Real.norm_eq_abs] using (hvval x hx).1)
      · rw [Metric.mem_closedBall, dist_zero_right]
        exact (huval x hx).2
      · rw [Metric.mem_closedBall, dist_zero_right]
        exact (hvval x hx).2
    have hZinc (x : E n) (hx : x ∈ closure Ω) (y : E n) (hy : y ∈ closure Ω) :
        ‖Z x - Z y‖ ≤ R * ‖x - y‖ ^ (1 / 2 : ℝ) := by
      change max ‖u x - u y‖ (max ‖v x - v y‖
        (max ‖gradWithin Ω u x - gradWithin Ω u y‖
          ‖gradWithin Ω v x - gradWithin Ω v y‖)) ≤ _
      exact max_le_iff.mpr ⟨(huinc x hx y hy).1,
        max_le_iff.mpr ⟨(hvinc x hx y hy).1,
          max_le_iff.mpr ⟨(huinc x hx y hy).2, (hvinc x hx y hy).2⟩⟩⟩
    have he (x : E n) (hx : x ∈ closure Ω) :
        ambient Ω (F t) x = msJetForcing P (Z x) := by
      rw [ambient_apply _ hx]
      change nonlinearForcing H P (U t) ⟨x, hx⟩ = _
      rw [nonlinearForcing_apply hn hΩ H P hs]
      simp only [rawNonlinearForcing, driftValue, reactionValue, msJetForcing,
        Z, u, v, real_inner_self_eq_norm_sq]
    apply ms_half_from_bounds hC (mul_nonneg hC hR) (ms_half_ambient_cont (F t))
    · intro x hx
      rw [he x hx]
      exact hsize (Z x) (hZ x hx)
    · intro x hx y hy
      rw [he x hx, he y hy]
      calc
        _ ≤ C * ‖Z x - Z y‖ := hLip (Z x) (hZ x hx) (Z y) (hZ y hy)
        _ ≤ C * (R * ‖x - y‖ ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left (hZinc x hx y hy) hC
        _ = _ := by ring
  obtain ⟨I, hI, hinterp⟩ := holder_interpolation (Ω := Ω) (V := ℝ)
    (η := (1 / 4 : ℝ)) (θ := (1 / 2 : ℝ))
    (by norm_num) (by norm_num) (by norm_num)
  have hFc : ContinuousOn F (Icc a b) :=
    mild_forcing_continuous hn hΩ H P hU ha hab.le hbT
  refine ⟨⟨?_, ?_⟩, C + C * R, add_nonneg hC (mul_nonneg hC hR), hhalf⟩
  · intro t ht
    exact (hinterp _ (hhalf t ht).1).1.2.2
  · intro t ht
    exact lower_holder_continuity hΩ
      (η := (1 / 4 : ℝ)) (θ := (1 / 2 : ℝ)) (B := C + C * R)
      (by norm_num) (by norm_num) (by norm_num) ht (hFc t ht)
      (fun s hs => (hhalf s hs).1) (fun s hs => (hhalf s hs).2)
