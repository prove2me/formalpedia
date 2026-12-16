-- Prove2me | solution 1 for Chemotaxis.HigherDim.Existence.ms_signal_slab
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:19:00.176087+00:00
-- url     : https://prove2.me/submissions/c0daf77e-473d-4eb1-a123-a55ef571a4d4

import Definitions.hex_84.hex_e1.Def_Chemotaxis_HigherDim_Existence_MildClass
import Mathlib
import Theorems.hex_21.hex_25.Thm_Chemotaxis_HigherDim_Existence_evolution_classical_equation
import Theorems.hex_e1.hex_c2.Thm_Chemotaxis_HigherDim_Existence_heat_holder_second_estimate

set_option maxSynthPendingDepth 3

section
open Set Filter Topology InnerProductSpace
open scoped ContDiff BigOperators
open scoped Manifold
namespace Chemotaxis.HigherDim.Existence
noncomputable section
variable {n : ℕ}
/-- Smooth scalar composition is Lipschitz on bounded positive-order sets. -/
theorem composition_c1_difference {Ω : Set (_root_.Chemotaxis.HigherDim.Existence.E n)} {φ : Scalar n}
    (hΩ : IsSmoothBoundedDomain Ω φ)
    {p : ℝ → ℝ} {l r R : ℝ} (_hlr : l < r) (hR : 0 ≤ R)
    (hp : ∀ y ∈ Icc l r, ContDiffAt ℝ 2 p y) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ f g : Scalar n, C1Regular Ω f → C1Regular Ω g →
        c1Norm Ω f ≤ R → c1Norm Ω g ≤ R →
        (∀ x ∈ closure Ω, f x ∈ Icc l r) →
        (∀ x ∈ closure Ω, g x ∈ Icc l r) →
        C1Regular Ω (fun x => p (f x)) ∧
        C1Regular Ω (fun x => p (g x)) ∧
        c1Norm Ω (fun x => p (f x) - p (g x)) ≤
          C * c1Norm Ω (fun x => f x - g x) := by
  have hp' (y : ℝ) (hy : y ∈ Icc l r) : ContDiffAt ℝ 1 (deriv p) y := by
    have h : ContDiffAt ℝ 1 (fderiv ℝ p) y := (hp y hy).fderiv_right (by norm_num)
    have hh := h.clm_apply (contDiffAt_const : ContDiffAt ℝ 1 (fun _ : ℝ => (1 : ℝ)) y)
    simpa only [fderiv_apply_one_eq_deriv] using hh
  have hpcont : ContinuousOn (deriv p) (Icc l r) :=
    fun y hy => (hp' y hy).continuousAt.continuousWithinAt
  have hp2cont : ContinuousOn (deriv (deriv p)) (Icc l r) := by
    intro y hy
    have h : ContDiffAt ℝ 0 (fderiv ℝ (deriv p)) y :=
      (hp' y hy).fderiv_right (by norm_num)
    have hc := h.continuousAt.clm_apply (continuousAt_const :
      ContinuousAt (fun _ : ℝ => (1 : ℝ)) y)
    simpa only [fderiv_apply_one_eq_deriv] using hc.continuousWithinAt
  obtain ⟨B₀, hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hpcont
  obtain ⟨D₀, hD₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hp2cont
  let B := max 0 B₀
  let D := max 0 D₀
  have hB : 0 ≤ B := le_max_left _ _
  have hD : 0 ≤ D := le_max_left _ _
  have hB' (y : ℝ) (hy : y ∈ Icc l r) : ‖deriv p y‖ ≤ B :=
    (hB₀ y hy).trans (le_max_right _ _)
  have hD' (y : ℝ) (hy : y ∈ Icc l r) : ‖deriv (deriv p) y‖ ≤ D :=
    (hD₀ y hy).trans (le_max_right _ _)
  have hpc : ContDiffOn ℝ 1 p (Icc l r) :=
    fun y hy => ((hp y hy).of_le (by norm_num)).contDiffWithinAt
  have hpd (y : ℝ) (hy : y ∈ Icc l r) : DifferentiableAt ℝ p y :=
    (hp y hy).differentiableAt (by norm_num)
  have hpdd (y : ℝ) (hy : y ∈ Icc l r) : DifferentiableAt ℝ (deriv p) y :=
    (hp' y hy).differentiableAt_one
  refine ⟨B + D * R, add_nonneg hB (mul_nonneg hD hR), ?_⟩
  intro f g hf hg hfR hgR hfr hgr
  have hpf : C1Regular Ω (fun x => p (f x)) := je_c1_reg hΩ (hpc.comp hf.1 hfr)
  have hpg : C1Regular Ω (fun x => p (g x)) := je_c1_reg hΩ (hpc.comp hg.1 hgr)
  have hfg := je_c1_reg hΩ (hf.1.sub hg.1)
  let U := supNorm Ω (fun x => f x - g x)
  let V := supNorm Ω (dWithin Ω (fun x => f x - g x))
  have hU : 0 ≤ U := je_sup_nonneg hfg.2.1
  have hV : 0 ≤ V := je_sup_nonneg hfg.2.2
  have hdF (x : _root_.Chemotaxis.HigherDim.Existence.E n) (hx : x ∈ closure Ω) :
      dWithin Ω (fun y => p (f y)) x = deriv p (f x) • dWithin Ω f x :=
    (((hpd (f x) (hfr x hx)).hasDerivAt).comp_hasFDerivWithinAt x
      (hf.1.differentiableOn_one x hx).hasFDerivWithinAt).fderivWithin
        (uniqueDiffOn_closure hΩ x hx)
  have hdG (x : _root_.Chemotaxis.HigherDim.Existence.E n) (hx : x ∈ closure Ω) :
      dWithin Ω (fun y => p (g y)) x = deriv p (g x) • dWithin Ω g x :=
    (((hpd (g x) (hgr x hx)).hasDerivAt).comp_hasFDerivWithinAt x
      (hg.1.differentiableOn_one x hx).hasFDerivWithinAt).fderivWithin
        (uniqueDiffOn_closure hΩ x hx)
  have hv : supNorm Ω (fun x => p (f x) - p (g x)) ≤ B * U := by
    apply (je_sup_from (mul_nonneg hB hU) ?_).2
    intro x hx
    exact ((convex_Icc l r).norm_image_sub_le_of_norm_deriv_le hpd hB'
      (hgr x hx) (hfr x hx)).trans
        (mul_le_mul_of_nonneg_left (je_point hfg.2.1 hx) hB)
  have hd : supNorm Ω (dWithin Ω (fun x => p (f x) - p (g x))) ≤
      B * V + D * R * U := by
    apply (je_sup_from (by positivity : 0 ≤ B * V + D * R * U) ?_).2
    intro x hx
    rw [je_deriv_sub hΩ hpf.1 hpg.1 hx, hdF x hx, hdG x hx]
    have hsplit : deriv p (f x) • dWithin Ω f x - deriv p (g x) • dWithin Ω g x =
        deriv p (f x) • (dWithin Ω f x - dWithin Ω g x) +
          (deriv p (f x) - deriv p (g x)) • dWithin Ω g x := by
      rw [smul_sub, sub_smul]
      abel
    rw [hsplit]
    have hDf : ‖dWithin Ω f x - dWithin Ω g x‖ ≤ V := by
      rw [← je_deriv_sub hΩ hf.1 hg.1 hx]
      exact je_point hfg.2.2 hx
    have hDg : ‖dWithin Ω g x‖ ≤ R :=
      (je_point hg.2.2 hx).trans ((je_c1_components hg).2.trans hgR)
    have hpdif : ‖deriv p (f x) - deriv p (g x)‖ ≤ D * U :=
      ((convex_Icc l r).norm_image_sub_le_of_norm_deriv_le hpdd hD'
        (hgr x hx) (hfr x hx)).trans
          (mul_le_mul_of_nonneg_left (je_point hfg.2.1 hx) hD)
    calc
      _ ≤ ‖deriv p (f x) • (dWithin Ω f x - dWithin Ω g x)‖ +
          ‖(deriv p (f x) - deriv p (g x)) • dWithin Ω g x‖ := norm_add_le _ _
      _ ≤ B * V + (D * U) * R := by
        rw [norm_smul, norm_smul]
        exact add_le_add
          (mul_le_mul (hB' _ (hfr x hx)) hDf (norm_nonneg _) hB)
          (mul_le_mul hpdif hDg (norm_nonneg _) (mul_nonneg hD hU))
      _ = _ := by ring
  refine ⟨hpf, hpg, ?_⟩
  change supNorm Ω (fun x => p (f x) - p (g x)) +
    supNorm Ω (dWithin Ω (fun x => p (f x) - p (g x))) ≤ (B + D * R) * (U + V)
  nlinarith only [hv, hd, mul_nonneg (mul_nonneg hD hR) hV]
/-- The Hölder norm controls the value norm. -/
theorem holder_controls_values {Ω : Set (_root_.Chemotaxis.HigherDim.Existence.E n)} {θ : ℝ} {f : Scalar n}
    (hf : HolderRegular Ω θ f) :
    supNorm Ω f ≤ holderNorm Ω θ f := by
  exact le_add_of_nonneg_right (je_semi_nonneg hf.2.2)
end
end Chemotaxis.HigherDim.Existence
end

section
open MeasureTheory Set Filter Topology
noncomputable section
namespace Chemotaxis.HigherDim.Existence
variable {n : ℕ} {Ω : Set (E n)} {φ : E n → ℝ}
/-- H03: after one unit of time, the required smoothing norms are uniformly bounded. -/
theorem heat_large_time_estimates
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ t, 1 ≤ t → ∀ f,
      HolderFinite Ω θ (dWithin Ω (ambient Ω (H.op t f))) ∧
      c2Norm Ω (ambient Ω (H.op t f)) + ‖H.dt t f‖ +
        c1HolderNorm Ω θ (ambient Ω (H.op t f)) ≤ C * ‖f‖ := by
  obtain ⟨B, hB, hbasic⟩ := heat_basic_estimates hn hΩ H
  obtain ⟨A, hA, hholder⟩ := heat_first_holder_estimate hn hΩ H hθ0 hθ1
  refine ⟨B + A, add_pos hB hA, ?_⟩
  intro t ht f
  let g := H.op (t - 1) f
  have hg : ‖g‖ ≤ ‖f‖ := H.spec.contractive (t - 1) (sub_nonneg.mpr ht) f
  have htone : (1 : ℝ) ∈ Ioc 0 1 := ⟨zero_lt_one, le_rfl⟩
  have he : H.op t f = H.op 1 g := by
    have hh : (1 : ℝ) + (t - 1) = t := by ring
    calc
      H.op t f = H.op (1 + (t - 1)) f := by rw [hh]
      _ = H.op 1 g := by
        rw [H.spec.add 1 (t - 1) zero_le_one (sub_nonneg.mpr ht),
          ContinuousLinearMap.comp_apply]
  have hdt := he_dt_of_op_eq H (zero_lt_one.trans_le ht) zero_lt_one he
  obtain ⟨hfinite, hhold⟩ := hholder 1 htone g
  have hsec := (hbasic 1 htone g).2
  rw [Real.one_rpow, mul_one] at hhold hsec
  rw [he, hdt]
  refine ⟨hfinite, ?_⟩
  calc
    _ ≤ B * ‖g‖ + A * ‖g‖ := add_le_add hsec hhold
    _ = (B + A) * ‖g‖ := by ring
    _ ≤ (B + A) * ‖f‖ := mul_le_mul_of_nonneg_left hg (add_nonneg hB.le hA.le)
end Chemotaxis.HigherDim.Existence
end
end

section
open MeasureTheory Set Filter Topology
noncomputable section
namespace Chemotaxis.HigherDim.Existence
variable {n : ℕ} {Ω : Set (E n)} {φ : E n → ℝ}
/-- The inserted zero guarantees nonnegativity even before a finite bound
for the concrete supremum has been established. -/
 lemma dh_sup_nonneg {Y : Type*} [NormedAddCommGroup Y] (f : E n → Y) :
    0 ≤ supNorm Ω f := by
  unfold supNorm normValues
  exact Real.sSup_nonneg' ⟨0, Set.mem_insert 0 _, le_rfl⟩
/-- The zero ambient representative commutes with subtraction. -/
 lemma dh_ambient_sub (f g : KFun Ω) :
    ambient Ω (f - g) = ambient Ω f - ambient Ω g := by
  classical
  funext x
  by_cases hx : x ∈ closure Ω
  · simp only [Pi.sub_apply, ambient_apply _ hx]
    rfl
  · simp [ambient, hx]
/-- Subtraction preserves classical data and subtracts both derivative traces. -/
 lemma dh_sub_jets (hΩ : IsSmoothBoundedDomain Ω φ) {f g : KFun Ω}
    (hf : C2Regular Ω (ambient Ω f)) (hg : C2Regular Ω (ambient Ω g)) :
    C2Regular Ω (ambient Ω (f - g)) ∧
      EqOn (dWithin Ω (ambient Ω (f - g)))
        (dWithin Ω (ambient Ω f) - dWithin Ω (ambient Ω g)) (closure Ω) ∧
      EqOn (d2Within Ω (ambient Ω (f - g)))
        (d2Within Ω (ambient Ω f) - d2Within Ω (ambient Ω g)) (closure Ω) := by
  have hu := uniqueDiffOn_closure hΩ
  have hc : ContDiffOn ℝ 2 (ambient Ω (f - g)) (closure Ω) := by
    rw [dh_ambient_sub]
    exact hf.1.sub hg.1
  have hd : EqOn (dWithin Ω (ambient Ω (f - g)))
      (dWithin Ω (ambient Ω f) - dWithin Ω (ambient Ω g)) (closure Ω) := by
    intro x hx
    change fderivWithin ℝ (ambient Ω (f - g)) (closure Ω) x = _
    rw [dh_ambient_sub]
    exact fderivWithin_sub (hu x hx)
      (hf.1.differentiableOn (by norm_num) x hx)
      (hg.1.differentiableOn (by norm_num) x hx)
  refine ⟨c2Regular_of_contDiffOn hΩ hc, hd, ?_⟩
  intro x hx
  have hf' : ContDiffOn ℝ 1 (dWithin Ω (ambient Ω f)) (closure Ω) :=
    hf.1.fderivWithin hu (by norm_num)
  have hg' : ContDiffOn ℝ 1 (dWithin Ω (ambient Ω g)) (closure Ω) :=
    hg.1.fderivWithin hu (by norm_num)
  change fderivWithin ℝ (dWithin Ω (ambient Ω (f - g))) (closure Ω) x = _
  rw [fderivWithin_congr' hd hx]
  exact fderivWithin_sub (hu x hx)
    (hf'.differentiableOn (by norm_num) x hx)
    (hg'.differentiableOn (by norm_num) x hx)
/-- Each pointwise jet is bounded by the full second-jet norm. -/
 lemma dh_point_jets {f : Scalar n} (hf : C2Regular Ω f)
    {x : E n} (hx : x ∈ closure Ω) :
    ‖f x‖ ≤ c2Norm Ω f ∧
      ‖dWithin Ω f x‖ ≤ c2Norm Ω f ∧
      ‖d2Within Ω f x‖ ≤ c2Norm Ω f := by
  have h0 := dh_sup_nonneg (Ω := Ω) f
  have h1 := dh_sup_nonneg (Ω := Ω) (dWithin Ω f)
  have h2 := dh_sup_nonneg (Ω := Ω) (d2Within Ω f)
  unfold c2Norm c1Norm
  exact ⟨by linarith only [dh_norm_le_sup hf.2.1 hx, h1, h2],
    by linarith only [dh_norm_le_sup hf.2.2.1 hx, h0, h2],
    by linarith only [dh_norm_le_sup hf.2.2.2 hx, h0, h1]⟩
/-- A pairwise increment estimate transfers finiteness and bounds the seminorm. -/
 lemma dh_holder_pairwise_bound {θ : ℝ} {f g v : KFun Ω}
    (hf : HolderFinite Ω θ (ambient Ω f))
    (hg : HolderFinite Ω θ (ambient Ω g))
    (h : ∀ x y : E n, ‖ambient Ω v x - ambient Ω v y‖ ≤
      ‖ambient Ω f x - ambient Ω f y‖ + ‖ambient Ω g x - ambient Ω g y‖) :
    HolderFinite Ω θ (ambient Ω v) ∧
      holderSeminorm Ω θ (ambient Ω v) ≤
        holderSeminorm Ω θ (ambient Ω f) + holderSeminorm Ω θ (ambient Ω g) := by
  have hf0 : 0 ≤ holderSeminorm Ω θ (ambient Ω f) :=
    le_csSup hf (Set.mem_insert 0 _)
  have hg0 : 0 ≤ holderSeminorm Ω θ (ambient Ω g) :=
    le_csSup hg (Set.mem_insert 0 _)
  have hb : ∀ r ∈ holderValues Ω θ (ambient Ω v),
      r ≤ holderSeminorm Ω θ (ambient Ω f) + holderSeminorm Ω θ (ambient Ω g) := by
    intro r hr
    change r ∈ insert 0 {z | ∃ x ∈ closure Ω, ∃ y ∈ closure Ω,
      x ≠ y ∧ z = ‖ambient Ω v x - ambient Ω v y‖ / ‖x - y‖ ^ θ} at hr
    rcases Set.mem_insert_iff.mp hr with he | he
    · rw [he]
      exact add_nonneg hf0 hg0
    · obtain ⟨x, hx, y, hy, hxy, rfl⟩ := he
      have hfp : ‖ambient Ω f x - ambient Ω f y‖ / ‖x - y‖ ^ θ ≤
          holderSeminorm Ω θ (ambient Ω f) :=
        le_csSup hf (Set.mem_insert_of_mem 0 ⟨x, hx, y, hy, hxy, rfl⟩)
      have hgp : ‖ambient Ω g x - ambient Ω g y‖ / ‖x - y‖ ^ θ ≤
          holderSeminorm Ω θ (ambient Ω g) :=
        le_csSup hg (Set.mem_insert_of_mem 0 ⟨x, hx, y, hy, hxy, rfl⟩)
      calc
        _ ≤ (‖ambient Ω f x - ambient Ω f y‖ +
            ‖ambient Ω g x - ambient Ω g y‖) / ‖x - y‖ ^ θ :=
          div_le_div_of_nonneg_right (h x y) (Real.rpow_nonneg (norm_nonneg _) _)
        _ = _ + _ := add_div _ _ _
        _ ≤ _ := add_le_add hfp hgp
  exact ⟨⟨_, hb⟩, csSup_le ⟨0, Set.mem_insert 0 _⟩ hb⟩
/-- The difference norm controls the change of the Hölder norm. -/
 lemma dh_holder_triangle {θ : ℝ} {f g : KFun Ω}
    (hf : HolderFinite Ω θ (ambient Ω f))
    (hg : HolderFinite Ω θ (ambient Ω g)) :
    holderNorm Ω θ (ambient Ω f) ≤
      holderNorm Ω θ (ambient Ω (f - g)) + holderNorm Ω θ (ambient Ω g) := by
  have hd : HolderFinite Ω θ (ambient Ω (f - g)) := by
    apply (dh_holder_pairwise_bound (v := f - g) hf hg ?_).1
    intro x y
    rw [dh_ambient_sub]
    simp only [Pi.sub_apply]
    have he : (ambient Ω f x - ambient Ω g x) - (ambient Ω f y - ambient Ω g y) =
        (ambient Ω f x - ambient Ω f y) - (ambient Ω g x - ambient Ω g y) := by ring
    rw [he]
    exact norm_sub_le _ _
  have hs := (dh_holder_pairwise_bound (v := f) hd hg (by
    intro x y
    rw [dh_ambient_sub]
    simp only [Pi.sub_apply]
    have he : ambient Ω f x - ambient Ω f y =
        ((ambient Ω f x - ambient Ω g x) - (ambient Ω f y - ambient Ω g y)) +
        (ambient Ω g x - ambient Ω g y) := by ring
    rw [he]
    exact norm_add_le _ _)).2
  have hv : ‖f‖ ≤ ‖f - g‖ + ‖g‖ := by
    calc
      ‖f‖ = ‖(f - g) + g‖ := by rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
  unfold holderNorm
  rw [(supNorm_ambient Ω f).2, (supNorm_ambient Ω (f - g)).2, (supNorm_ambient Ω g).2]
  linarith only [hs, hv]
/-- The second-jet graph retains the Neumann condition in its first component. -/
 def dh_secondGraph (Ω : Set (E n)) (φ : E n → ℝ) : Set (dh_SecondPair Ω) :=
  {p | p.1 ∈ dh_firstGraph Ω φ ∧ C2Regular Ω (ambient Ω p.1.1) ∧
    ∀ x : ↥(closure Ω), p.2 x = d2Within Ω (ambient Ω p.1.1) x}
/-- Package the two derivative traces of a classical function. -/
 def dh_secondPair (hΩ : IsSmoothBoundedDomain Ω φ) (f : KFun Ω)
    (hf : C2Regular Ω (ambient Ω f)) : dh_SecondPair Ω := by
  refine (dh_firstPair hΩ f (c2_controls_c1 hΩ hf).1,
    { toFun := fun x => d2Within Ω (ambient Ω f) x
      continuous_toFun := ?_
      map_bounded' := ?_ })
  · have h1 : ContDiffOn ℝ 1 (dWithin Ω (ambient Ω f)) (closure Ω) :=
      hf.1.fderivWithin (uniqueDiffOn_closure hΩ) (by norm_num)
    exact continuousOn_iff_continuous_domRestrict.mp
      (h1.continuousOn_fderivWithin (uniqueDiffOn_closure hΩ) le_rfl)
  · refine ⟨2 * supNorm Ω (d2Within Ω (ambient Ω f)), ?_⟩
    intro x y
    calc
      dist _ _ ≤ ‖d2Within Ω (ambient Ω f) x‖ +
          ‖d2Within Ω (ambient Ω f) y‖ := dist_le_norm_add_norm _ _
      _ ≤ _ := by
        linarith only [dh_norm_le_sup hf.2.2.2 x.property,
          dh_norm_le_sup hf.2.2.2 y.property]
/-- The canonical second-jet pair lies in the graph. -/
 lemma dh_secondPair_mem (hΩ : IsSmoothBoundedDomain Ω φ) {f : KFun Ω}
    (hf : C2Regular Ω (ambient Ω f)) (hb : NeumannBC Ω φ (ambient Ω f)) :
    dh_secondPair hΩ f hf ∈ dh_secondGraph Ω φ :=
  ⟨dh_firstPair_mem hΩ (c2_controls_c1 hΩ hf).1 hb, hf, fun _ => rfl⟩
/-- The second-jet graph is stable under addition. -/
 lemma dh_secondGraph_add (hΩ : IsSmoothBoundedDomain Ω φ)
    {p q : dh_SecondPair Ω} (hp : p ∈ dh_secondGraph Ω φ)
    (hq : q ∈ dh_secondGraph Ω φ) : p + q ∈ dh_secondGraph Ω φ := by
  have hfirst : (p + q).1 ∈ dh_firstGraph Ω φ := dh_firstGraph_add hΩ hp.1 hq.1
  have he : ambient Ω ((p + q).1.1) = ambient Ω p.1.1 + ambient Ω q.1.1 := by
    classical
    funext x
    by_cases hx : x ∈ closure Ω <;> simp [ambient, hx]
  have hc : ContDiffOn ℝ 2 (ambient Ω ((p + q).1.1)) (closure Ω) := by
    rw [he]
    exact hp.2.1.1.add hq.2.1.1
  have hd : EqOn (dWithin Ω (ambient Ω ((p + q).1.1)))
      (dWithin Ω (ambient Ω p.1.1) + dWithin Ω (ambient Ω q.1.1)) (closure Ω) := by
    intro x hx
    let y : ↥(closure Ω) := ⟨x, hx⟩
    have h := hfirst.2.2 y
    change p.1.2 y + q.1.2 y = dWithin Ω (ambient Ω ((p + q).1.1)) x at h
    rw [hp.1.2.2 y, hq.1.2.2 y] at h
    exact h.symm
  have hu := uniqueDiffOn_closure hΩ
  have hp' : ContDiffOn ℝ 1 (dWithin Ω (ambient Ω p.1.1)) (closure Ω) :=
    hp.2.1.1.fderivWithin hu (by norm_num)
  have hq' : ContDiffOn ℝ 1 (dWithin Ω (ambient Ω q.1.1)) (closure Ω) :=
    hq.2.1.1.fderivWithin hu (by norm_num)
  refine ⟨hfirst, c2Regular_of_contDiffOn hΩ hc, ?_⟩
  intro x
  change p.2 x + q.2 x = fderivWithin ℝ
    (dWithin Ω (ambient Ω ((p + q).1.1))) (closure Ω) x
  rw [hp.2.2 x, hq.2.2 x, fderivWithin_congr' hd x.property]
  exact (fderivWithin_add (hu x x.property)
    (hp'.differentiableOn (by norm_num) x x.property)
    (hq'.differentiableOn (by norm_num) x x.property)).symm
/-- The second-jet graph is stable under scalar multiplication. -/
 lemma dh_secondGraph_smul (hΩ : IsSmoothBoundedDomain Ω φ)
    (c : ℝ) {p : dh_SecondPair Ω} (hp : p ∈ dh_secondGraph Ω φ) :
    c • p ∈ dh_secondGraph Ω φ := by
  have hfirst : (c • p).1 ∈ dh_firstGraph Ω φ := dh_firstGraph_smul hΩ c hp.1
  have he : ambient Ω ((c • p).1.1) = c • ambient Ω p.1.1 := by
    classical
    funext x
    by_cases hx : x ∈ closure Ω <;> simp [ambient, hx]
  have hc : ContDiffOn ℝ 2 (ambient Ω ((c • p).1.1)) (closure Ω) := by
    rw [he]
    exact contDiffOn_const.smul hp.2.1.1
  have hd : EqOn (dWithin Ω (ambient Ω ((c • p).1.1)))
      (c • dWithin Ω (ambient Ω p.1.1)) (closure Ω) := by
    intro x hx
    let y : ↥(closure Ω) := ⟨x, hx⟩
    have h := hfirst.2.2 y
    change c • p.1.2 y = dWithin Ω (ambient Ω ((c • p).1.1)) x at h
    rw [hp.1.2.2 y] at h
    exact h.symm
  have hu := uniqueDiffOn_closure hΩ
  have hp' : ContDiffOn ℝ 1 (dWithin Ω (ambient Ω p.1.1)) (closure Ω) :=
    hp.2.1.1.fderivWithin hu (by norm_num)
  refine ⟨hfirst, c2Regular_of_contDiffOn hΩ hc, ?_⟩
  intro x
  change c • p.2 x = fderivWithin ℝ
    (dWithin Ω (ambient Ω ((c • p).1.1))) (closure Ω) x
  rw [hp.2.2 x, fderivWithin_congr' hd x.property]
  exact (fderivWithin_const_smul (hu x x.property)
    (hp'.differentiableOn (by norm_num) x x.property) c).symm
/-- Linearity implies convexity of the second-jet graph. -/
 lemma dh_secondGraph_convex (hΩ : IsSmoothBoundedDomain Ω φ) :
    Convex ℝ (dh_secondGraph Ω φ) := by
  intro p hp q hq c d _ _ _
  exact dh_secondGraph_add hΩ (dh_secondGraph_smul hΩ c hp) (dh_secondGraph_smul hΩ d hq)
/-- The product distance and the concrete C² distance control one another. -/
 lemma dh_secondGraph_dist (hΩ : IsSmoothBoundedDomain Ω φ)
    {p q : dh_SecondPair Ω} (hp : p ∈ dh_secondGraph Ω φ)
    (hq : q ∈ dh_secondGraph Ω φ) :
    c2Norm Ω (ambient Ω (p.1.1 - q.1.1)) ≤ 3 * dist p q ∧
      dist p q ≤ c2Norm Ω (ambient Ω (p.1.1 - q.1.1)) := by
  obtain ⟨hreg, _, hd⟩ := dh_sub_jets hΩ hp.2.1 hq.2.1
  have hpoint (x : ↥(closure Ω)) :
      (p.2 - q.2) x = d2Within Ω (ambient Ω (p.1.1 - q.1.1)) x := by
    change p.2 x - q.2 x = _
    (rw [hp.2.2 x, hq.2.2 x, hd x.property]; rfl)
  have hsup : supNorm Ω (d2Within Ω (ambient Ω (p.1.1 - q.1.1))) = ‖p.2 - q.2‖ := by
    apply le_antisymm
    · apply dh_sup_le (norm_nonneg _)
      intro x hx
      rw [← hpoint (⟨x, hx⟩ : ↥(closure Ω))]
      exact BoundedContinuousFunction.norm_coe_le_norm _ _
    · apply (BoundedContinuousFunction.norm_le (dh_sup_nonneg _)).2
      intro x
      rw [hpoint x]
      exact dh_norm_le_sup hreg.2.2.2 x.property
  obtain ⟨h1, h2⟩ := dh_firstGraph_dist hΩ hp.1 hq.1
  rw [dist_eq_norm] at h1 h2
  rw [c2Norm, hsup, dist_eq_norm, Prod.norm_def]
  change c1Norm Ω (ambient Ω (p.1.1 - q.1.1)) + ‖p.2 - q.2‖ ≤
      3 * max ‖p.1 - q.1‖ ‖p.2 - q.2‖ ∧
    max ‖p.1 - q.1‖ ‖p.2 - q.2‖ ≤
      c1Norm Ω (ambient Ω (p.1.1 - q.1.1)) + ‖p.2 - q.2‖
  refine ⟨?_, max_le (h2.trans (le_add_of_nonneg_right (norm_nonneg _)))
    (le_add_of_nonneg_left ((norm_nonneg _).trans h2))⟩
  linarith only [h1, le_max_left ‖p.1 - q.1‖ ‖p.2 - q.2‖,
    le_max_right ‖p.1 - q.1‖ ‖p.2 - q.2‖]
/-- Completeness of the C² norm and closure of the Neumann condition
make the second-jet graph closed in the product of Banach spaces. -/
 lemma dh_secondGraph_closed (hΩ : IsSmoothBoundedDomain Ω φ) :
    IsClosed (dh_secondGraph Ω φ) := by
  apply isClosed_of_closure_subset
  intro p hp
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp hp
  let f : ℕ → KFun Ω := fun j => (u j).1.1
  have hf (j : ℕ) : C2Regular Ω (ambient Ω (f j)) := (hu j).2.1
  have hC : CauchyFor (fun v w => c2Norm Ω (ambient Ω (v - w))) f := by
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim (ε / 6) (by positivity)
    refine ⟨N, ?_⟩
    intro i hi j hj
    have htri := dist_triangle (u i) p (u j)
    rw [dist_comm p (u j)] at htri
    have hb := (dh_secondGraph_dist hΩ (hu i) (hu j)).1
    change c2Norm Ω (ambient Ω (f i - f j)) ≤ 3 * dist (u i) (u j) at hb
    linarith only [hb, htri, hN i hi, hN j hj]
  obtain ⟨g, hg, hconv⟩ := c2_complete hΩ hf hC
  have hconv1 : ConvergesFor (fun v w => c1Norm Ω (ambient Ω (v - w))) f g := by
    intro ε hε
    obtain ⟨N, hN⟩ := hconv ε hε
    refine ⟨N, ?_⟩
    intro j hj
    exact (c2_controls_c1 hΩ (dh_sub_jets hΩ (hf j) hg).1).2.trans_lt (hN j hj)
  have hbc := neumann_closed_c1 hΩ (fun j => (c2_controls_c1 hΩ (hf j)).1)
    (c2_controls_c1 hΩ hg).1 (fun j => (hu j).1.2.1) hconv1
  let q := dh_secondPair hΩ g hg
  have hq : q ∈ dh_secondGraph Ω φ := dh_secondPair_mem hΩ hg hbc
  have hlim' : Tendsto u atTop (𝓝 q) := by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := hconv ε hε
    refine ⟨N, ?_⟩
    intro j hj
    exact (dh_secondGraph_dist hΩ (hu j) hq).2.trans_lt (hN j hj)
  have hpq : p = q := by
    apply eq_of_forall_dist_le
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim (ε / 2) (by positivity)
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hlim' (ε / 2) (by positivity)
    have hNp := hN (max N M) (le_max_left N M)
    have hMq := hM (max N M) (le_max_right N M)
    have htri := dist_triangle p (u (max N M)) q
    rw [dist_comm p (u (max N M))] at htri
    linarith only [htri, hNp, hMq]
  rw [hpq]
  exact hq
/-- The heat family lifted into the closed second-jet graph. -/
 def dh_secondHeat (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ)
    (r : ℝ) (f : KFun Ω) : dh_SecondPair Ω :=
  if hr : 0 < r then dh_secondPair hΩ (H.op r f) ((H.spec.classical f).1 r hr)
  else 0
/-- At a positive lag the heat lift belongs to the graph. -/
 lemma dh_secondHeat_mem (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ)
    {r : ℝ} (hr : 0 < r) (f : KFun Ω) :
    dh_secondHeat hΩ H r f ∈ dh_secondGraph Ω φ := by
  simp only [dh_secondHeat, dif_pos hr]
  exact dh_secondPair_mem hΩ _ (H.spec.neumann r hr f)
/-- The value coordinate of the heat lift is the heat output itself. -/
 lemma dh_secondHeat_fst (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ)
    {r : ℝ} (hr : 0 < r) (f : KFun Ω) :
    (dh_secondHeat hΩ H r f).1.1 = H.op r f := by
  simp only [dh_secondHeat, dif_pos hr]
  rfl
/-- The value coordinate uniquely determines an element of the second-jet graph. -/
 lemma dh_secondGraph_eq (hΩ : IsSmoothBoundedDomain Ω φ)
    {p q : dh_SecondPair Ω} (hp : p ∈ dh_secondGraph Ω φ)
    (hq : q ∈ dh_secondGraph Ω φ) (he : p.1.1 = q.1.1) : p = q := by
  apply Prod.ext (dh_firstGraph_eq hΩ hp.1 hq.1 he)
  apply BoundedContinuousFunction.ext
  intro x
  rw [hp.2.2 x, hq.2.2 x, he]
/-- A fixed positive heat lag acts continuously into the second-jet product. -/
 lemma dh_secondHeat_lip (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ) {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) :
    Continuous (dh_secondHeat hΩ H r) := by
  obtain ⟨C, hC, hbasic⟩ := heat_basic_estimates hn hΩ H
  let L := C * r ^ (-1 : ℝ)
  have hL : 0 ≤ L := mul_nonneg hC.le (Real.rpow_nonneg hr.1.le _)
  have hLip : LipschitzWith ⟨L, hL⟩ (dh_secondHeat hΩ H r) := by
    apply LipschitzWith.of_dist_le_mul
    intro f g
    have hb := (dh_secondGraph_dist hΩ
      (dh_secondHeat_mem hΩ H hr.1 f) (dh_secondHeat_mem hΩ H hr.1 g)).2
    rw [dh_secondHeat_fst hΩ H hr.1 f, dh_secondHeat_fst hΩ H hr.1 g, ← map_sub] at hb
    calc
      _ ≤ c2Norm Ω (ambient Ω (H.op r (f - g))) := hb
      _ ≤ c2Norm Ω (ambient Ω (H.op r (f - g))) + ‖H.dt r (f - g)‖ :=
        le_add_of_nonneg_right (norm_nonneg _)
      _ ≤ C * r ^ (-1 : ℝ) * ‖f - g‖ := (hbasic r hr (f - g)).2
      _ = L * dist f g := by rw [dist_eq_norm]
  exact hLip.continuous
/-- The norm of the heat lift is bounded by the concrete C² norm. -/
 lemma dh_secondHeat_norm (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ) {r : ℝ} (hr : 0 < r) (f : KFun Ω) :
    ‖dh_secondHeat hΩ H r f‖ ≤ c2Norm Ω (ambient Ω (H.op r f)) := by
  let p := dh_secondHeat hΩ H r f
  have hp : p ∈ dh_secondGraph Ω φ := dh_secondHeat_mem hΩ H hr f
  let K := c2Norm Ω (ambient Ω p.1.1)
  have hK : 0 ≤ K := by
    dsimp only [K, c2Norm, c1Norm]
    exact add_nonneg (add_nonneg (dh_sup_nonneg _) (dh_sup_nonneg _)) (dh_sup_nonneg _)
  have h0 : ‖p.1.1‖ ≤ K := by
    apply (BoundedContinuousFunction.norm_le hK).2
    intro x
    simpa only [ambient_apply p.1.1 x.property] using
      (dh_point_jets hp.2.1 x.property).1
  have h1 : ‖p.1.2‖ ≤ K := by
    apply (BoundedContinuousFunction.norm_le hK).2
    intro x
    rw [hp.1.2.2 x]
    exact (dh_point_jets hp.2.1 x.property).2.1
  have h2 : ‖p.2‖ ≤ K := by
    apply (BoundedContinuousFunction.norm_le hK).2
    intro x
    rw [hp.2.2 x]
    exact (dh_point_jets hp.2.1 x.property).2.2
  have h01 : ‖p.1‖ ≤ K := by
    rw [Prod.norm_def]
    exact max_le h0 h1
  have hb : ‖p‖ ≤ K := by
    rw [Prod.norm_def]
    exact max_le h01 h2
  have hv : p.1.1 = H.op r f := dh_secondHeat_fst hΩ H hr f
  change ‖p‖ ≤ c2Norm Ω (ambient Ω (H.op r f))
  rw [← hv]
  exact hb
open scoped BigOperators in

/-- Hölder continuity in time gives a bounded spatial Hölder norm on a compact interval. -/
 lemma dh_holder_uniform {a b θ : ℝ} {F : ℝ → KFun Ω}
    (hFθ : HolderTimeContinuous Ω θ (Icc a b) F) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s ∈ Icc a b, holderNorm Ω θ (ambient Ω (F s)) ≤ B := by
  classical
  let W (s : ℝ) := holderNorm Ω θ (ambient Ω (F s))
  have hW (s : ℝ) (hs : s ∈ Icc a b) : 0 ≤ W s := by
    dsimp only [W, holderNorm]
    exact add_nonneg (dh_sup_nonneg _) (le_csSup (hFθ.1 s hs) (Set.mem_insert 0 _))
  have hlocal (t : ↥(Icc a b)) : ∃ δ : ℝ, 0 < δ ∧
      ∀ s ∈ Icc a b, dist s (t : ℝ) < δ → W s ≤ 1 + W t := by
    obtain ⟨δ, hδ, hclose⟩ :=
      Metric.tendsto_nhdsWithin_nhds.mp (hFθ.2 t t.property) 1 zero_lt_one
    refine ⟨δ, hδ, ?_⟩
    intro s hs hd
    have h := hclose hs hd
    rw [Real.dist_eq, sub_zero] at h
    have htri := dh_holder_triangle (hFθ.1 s hs) (hFθ.1 t t.property)
    change W s ≤ holderNorm Ω θ (ambient Ω (F s - F t)) + W t at htri
    linarith only [htri, (le_abs_self _).trans_lt h]
  choose δ hδ hclose using hlocal
  have hcover : Icc a b ⊆ ⋃ t : ↥(Icc a b), Metric.ball (t : ℝ) (δ t) := by
    intro s hs
    exact mem_iUnion.mpr ⟨⟨s, hs⟩, Metric.mem_ball_self (hδ ⟨s, hs⟩)⟩
  obtain ⟨J, hJ⟩ := isCompact_Icc.elim_finite_subcover
    (fun t : ↥(Icc a b) => Metric.ball (t : ℝ) (δ t)) (fun _ => Metric.isOpen_ball) hcover
  let B := ∑ t ∈ J, (1 + W t)
  have hb (t : ↥(Icc a b)) : 0 ≤ 1 + W t :=
    add_nonneg zero_le_one (hW t t.property)
  refine ⟨B, Finset.sum_nonneg (fun t _ => hb t), ?_⟩
  intro s hs
  have hmem := hJ hs
  simp only [mem_iUnion] at hmem
  obtain ⟨t, ht, hst⟩ := hmem
  exact (hclose t s hs (Metric.mem_ball.mp hst)).trans
    (Finset.single_le_sum (fun j _ => hb j) ht)
/-- A single all-positive-lag estimate controls both the spatial second jet
and the time derivative for spatially Hölder data. -/
 lemma dh_second_holder_all (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 < r → ∀ f : KFun Ω,
      HolderFinite Ω θ (ambient Ω f) →
      c2Norm Ω (ambient Ω (H.op r f)) + ‖H.dt r f‖ ≤
        C * (1 + r ^ (-(1 - θ / 2))) * holderNorm Ω θ (ambient Ω f) := by
  obtain ⟨C₀, hC₀, hsmall⟩ := heat_holder_second_estimate hn hΩ H hθ0 hθ1
  obtain ⟨C₁, hC₁, hlarge⟩ := heat_large_time_estimates hn hΩ H hθ0 hθ1
  refine ⟨C₀ + C₁, add_pos hC₀ hC₁, ?_⟩
  intro r hr f hf
  let W := holderNorm Ω θ (ambient Ω f)
  have hWf : ‖f‖ ≤ W := by
    unfold W holderNorm
    rw [(supNorm_ambient Ω f).2]
    exact le_add_of_nonneg_right (le_csSup hf (Set.mem_insert 0 _))
  have hW : 0 ≤ W := (norm_nonneg _).trans hWf
  have hp : 0 ≤ r ^ (-(1 - θ / 2)) := Real.rpow_nonneg hr.le _
  by_cases h : r ≤ 1
  · have he : -1 + θ / 2 = -(1 - θ / 2) := by ring
    have hb := hsmall r ⟨hr, h⟩ f hf
    rw [he] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (le_add_of_nonneg_right hC₁.le)
        (le_add_of_nonneg_left zero_le_one) hp (add_nonneg hC₀.le hC₁.le)) hW)
  · obtain ⟨hfin, hb⟩ := hlarge r (le_of_not_ge h) f
    have hnon : 0 ≤ c1HolderNorm Ω θ (ambient Ω (H.op r f)) := by
      unfold c1HolderNorm c1Norm
      exact add_nonneg (add_nonneg (dh_sup_nonneg _) (dh_sup_nonneg _))
        (le_csSup hfin (Set.mem_insert 0 _))
    calc
      _ ≤ c2Norm Ω (ambient Ω (H.op r f)) + ‖H.dt r f‖ +
          c1HolderNorm Ω θ (ambient Ω (H.op r f)) := le_add_of_nonneg_right hnon
      _ ≤ C₁ * ‖f‖ := hb
      _ ≤ C₁ * W := mul_le_mul_of_nonneg_left hWf hC₁.le
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (calc
          C₁ = C₁ * 1 := (mul_one _).symm
          _ ≤ (C₀ + C₁) * (1 + r ^ (-(1 - θ / 2))) :=
            mul_le_mul (le_add_of_nonneg_left hC₀.le)
              (le_add_of_nonneg_right hp) zero_le_one (add_nonneg hC₀.le hC₁.le)) hW
/-- The second-jet lift depends continuously on positive lag and the varying input. -/
 lemma dh_secondHeat_cont {X : Type*} [TopologicalSpace X]
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ)
    {S : Set X} {r : X → ℝ} {f : X → KFun Ω}
    (hr : ContinuousOn r S) (hf : ContinuousOn f S) (hp : ∀ x ∈ S, 0 < r x) :
    ContinuousOn (fun x => dh_secondHeat hΩ H (r x) (f x)) S := by
  intro x hx
  let d := min 1 (r x / 2)
  have hd : 0 < d := lt_min zero_lt_one (by linarith only [hp x hx])
  have hd1 : d ≤ 1 := min_le_left _ _
  have hdx : d < r x :=
    (min_le_right (1 : ℝ) (r x / 2)).trans_lt (by linarith only [hp x hx])
  let V : Set X := S ∩ {y | d < r y}
  have hVx : x ∈ V := ⟨hx, hdx⟩
  have hrt : Tendsto r (𝓝[S] x) (𝓝 (r x)) := hr x hx
  have hnear : {y | d < r y} ∈ 𝓝[S] x := hrt (Ioi_mem_nhds hdx)
  have hV : V ∈ 𝓝[S] x := inter_mem self_mem_nhdsWithin hnear
  have hsub : V ⊆ S := inter_subset_left
  have hrV : ContinuousOn r V := hr.mono hsub
  have hlag : ContinuousOn (fun y => r y - d) V := hrV.sub continuousOn_const
  have hmaps : MapsTo (fun y => r y - d) V (Ioi (0 : ℝ)) := by
    intro y hy
    have hdy : d < r y := hy.2
    exact sub_pos.mpr hdy
  have hOc : ContinuousOn (fun y => H.op (r y - d)) V :=
    H.spec.norm_continuous.comp' hlag hmaps
  have hc : ContinuousOn (fun y => H.op (r y - d) (f y)) V :=
    hOc.clm_apply (hf.mono hsub)
  have hloc : ContinuousOn (fun y => dh_secondHeat hΩ H (r y) (f y)) V := by
    apply ((dh_secondHeat_lip hn hΩ H ⟨hd, hd1⟩).comp_continuousOn hc).congr
    intro y hy
    have hdy : d < r y := hy.2
    have hry : 0 < r y := hd.trans hdy
    change dh_secondHeat hΩ H (r y) (f y) =
      dh_secondHeat hΩ H d (H.op (r y - d) (f y))
    apply dh_secondGraph_eq hΩ (dh_secondHeat_mem hΩ H hry (f y))
      (dh_secondHeat_mem hΩ H hd (H.op (r y - d) (f y)))
    rw [dh_secondHeat_fst hΩ H hry, dh_secondHeat_fst hΩ H hd]
    have he : d + (r y - d) = r y := by ring
    calc
      H.op (r y) (f y) = H.op (d + (r y - d)) (f y) := by rw [he]
      _ = H.op d (H.op (r y - d) (f y)) := by
        rw [H.spec.add d (r y - d) hd.le (sub_nonneg.mpr hdy.le),
          ContinuousLinearMap.comp_apply]
  exact (hloc x hVx).mono_of_mem_nhdsWithin hV
/-- The affine source time in the unit-interval parametrization. -/
 def dh_window_source (a t u : ℝ) : ℝ :=
  a + (t - a) * u
/-- The heat lag associated with the affine source time. -/
 def dh_window_lag (a t u : ℝ) : ℝ :=
  t - dh_window_source a t u
/-- Every interior point of the rescaled interval has a positive heat lag
and a source time in the original forcing interval. -/
 lemma dh_window_source_lag {a t b u : ℝ} (hat : a < t)
    (htb : t ≤ b) (hu : u ∈ Ioo (0 : ℝ) 1) :
    dh_window_source a t u ∈ Icc a b ∧ 0 < dh_window_lag a t u := by
  have ht0 : 0 < t - a := sub_pos.mpr hat
  have hlt : (t - a) * u < t - a := by
    simpa only [mul_one] using mul_lt_mul_of_pos_left hu.2 ht0
  dsimp only [dh_window_source, dh_window_lag]
  exact ⟨⟨by linarith only [mul_pos ht0 hu.1], by linarith only [hlt, htb]⟩,
    by linarith only [hlt]⟩
/-- The rescaled scalar majorant on a closed positive-lag window. -/
 def dh_window_majorant (a a' b p C B : ℝ) (u : ℝ) : ℝ :=
  (b - a) * (C * (1 + (a' - a) ^ (-p) * (1 - u) ^ (-p)) * B)
/-- The common majorant is integrable because its endpoint exponent is below one. -/
 lemma dh_window_majorant_integrable {a a' b p C B : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p < 1) :
    IntegrableOn (dh_window_majorant a a' b p C B) (Ioo (0 : ℝ) 1) := by
  have hpw : IntegrableOn (fun u : ℝ => (1 - u) ^ (-p)) (Ioo 0 1) volume := by
    have hβ := singularBeta_scaling (p := p) (q := 0) hp0 hp1
      (by norm_num) (by norm_num) zero_lt_one
    simpa only [neg_zero, Real.rpow_zero, mul_one] using hβ.1
  have hc : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioo 0 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      intervalIntegrable_const
  exact (((hc.add (hpw.const_mul ((a' - a) ^ (-p)))).const_mul C).mul_const B
    |>.const_mul (b - a))
/-- The affine Jacobian times the original lag majorant is bounded by the
common unit-interval majorant, uniformly on the closed window. -/
 lemma dh_window_majorant_le {a a' b p C B t u : ℝ}
    (haa' : a < a') (hp0 : 0 ≤ p) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (ht : t ∈ Icc a' b) (hu : u ∈ Ioo (0 : ℝ) 1) :
    (t - a) * (C * (1 + (dh_window_lag a t u) ^ (-p)) * B) ≤
      dh_window_majorant a a' b p C B u := by
  have hd : 0 < a' - a := sub_pos.mpr haa'
  have ht0 : 0 < t - a := sub_pos.mpr (haa'.trans_le ht.1)
  have he : dh_window_lag a t u = (t - a) * (1 - u) := by
    unfold dh_window_lag dh_window_source
    ring
  have hrd : (a' - a) * (1 - u) ≤ dh_window_lag a t u := by
    rw [he]
    exact mul_le_mul_of_nonneg_right (sub_le_sub_right ht.1 a)
      (sub_nonneg.mpr hu.2.le)
  have hpow : (dh_window_lag a t u) ^ (-p) ≤
      (a' - a) ^ (-p) * (1 - u) ^ (-p) := by
    rw [← Real.mul_rpow hd.le (sub_nonneg.mpr hu.2.le)]
    exact Real.rpow_le_rpow_of_nonpos (mul_pos hd (sub_pos.mpr hu.2))
      hrd (neg_nonpos.mpr hp0)
  let W : ℝ := C * (1 + (a' - a) ^ (-p) * (1 - u) ^ (-p))
  have hW : 0 ≤ W :=
    mul_nonneg hC (add_nonneg zero_le_one
      (mul_nonneg (Real.rpow_nonneg hd.le _)
        (Real.rpow_nonneg (sub_nonneg.mpr hu.2.le) _)))
  have hb : C * (1 + (dh_window_lag a t u) ^ (-p)) * B ≤ W * B :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add (le_refl (1 : ℝ)) hpow) hC) hB
  change (t - a) * (C * (1 + (dh_window_lag a t u) ^ (-p)) * B) ≤
    (b - a) * (W * B)
  exact (mul_le_mul_of_nonneg_left hb ht0.le).trans
    (mul_le_mul_of_nonneg_right (sub_le_sub_right ht.2 a) (mul_nonneg hW hB))
/-- The unit-interval integrand for a two-time kernel, including the
Jacobian of the affine change of variables. -/
 def dh_window_scaled {Y : Type*} [SMul ℝ Y]
    (a : ℝ) (K : ℝ → ℝ → Y) (t u : ℝ) : Y :=
  (t - a) • K (dh_window_lag a t u) (dh_window_source a t u)
/-- For a fixed outer time the rescaled kernel is continuous in source time.
The scalar multiplication is elaborated in an abstract normed space. -/
 lemma dh_window_scaled_cont_source {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {a b t : ℝ} (hat : a < t) (htb : t ≤ b) (K : ℝ → ℝ → Y)
    (hK : ContinuousOn (fun z : ℝ × ℝ => K z.1 z.2)
      (Ioi (0 : ℝ) ×ˢ Icc a b)) :
    ContinuousOn (dh_window_scaled a K t) (Ioo (0 : ℝ) 1) := by
  have hm : Continuous (fun u : ℝ =>
      (dh_window_lag a t u, dh_window_source a t u)) := by
    unfold dh_window_lag dh_window_source
    fun_prop
  have hA : ContinuousOn
      (fun u : ℝ => K (dh_window_lag a t u) (dh_window_source a t u))
      (Ioo 0 1) :=
    hK.comp' hm.continuousOn (fun u hu =>
      ⟨(dh_window_source_lag hat htb hu).2, (dh_window_source_lag hat htb hu).1⟩)
  have hc : ContinuousOn (fun _ : ℝ => t - a) (Ioo (0 : ℝ) 1) :=
    continuousOn_const
  exact hc.smul hA
/-- At an interior rescaled source coordinate the kernel is continuous
in the outer time throughout the positive-lag window. -/
 lemma dh_window_scaled_cont_time {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {a a' b u : ℝ} (haa' : a < a') (hu : u ∈ Ioo (0 : ℝ) 1)
    (K : ℝ → ℝ → Y)
    (hK : ContinuousOn (fun z : ℝ × ℝ => K z.1 z.2)
      (Ioi (0 : ℝ) ×ˢ Icc a b)) :
    ContinuousOn (fun t => dh_window_scaled a K t u) (Icc a' b) := by
  have hm : Continuous (fun t : ℝ =>
      (dh_window_lag a t u, dh_window_source a t u)) := by
    unfold dh_window_lag dh_window_source
    fun_prop
  have hA : ContinuousOn
      (fun t : ℝ => K (dh_window_lag a t u) (dh_window_source a t u))
      (Icc a' b) := by
    apply hK.comp' hm.continuousOn
    intro t ht
    have hv := dh_window_source_lag (haa'.trans_le ht.1) ht.2 hu
    exact ⟨hv.2, hv.1⟩
  have hc : ContinuousOn (fun t : ℝ => t - a) (Icc a' b) :=
    (continuous_id.sub continuous_const).continuousOn
  exact hc.smul hA
/-- A bound on a two-time kernel implies the integrable uniform bound on
its rescaled integrand. -/
 lemma dh_window_scaled_norm_le {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {a a' b p C B : ℝ} (haa' : a < a') (hp0 : 0 ≤ p)
    (hC : 0 ≤ C) (hB : 0 ≤ B) (K : ℝ → ℝ → Y)
    (hK : ∀ r : ℝ, 0 < r → ∀ s ∈ Icc a b,
      ‖K r s‖ ≤ C * (1 + r ^ (-p)) * B)
    {t u : ℝ} (ht : t ∈ Icc a' b) (hu : u ∈ Ioo (0 : ℝ) 1) :
    ‖dh_window_scaled a K t u‖ ≤ dh_window_majorant a a' b p C B u := by
  have hat : a < t := haa'.trans_le ht.1
  obtain ⟨hv, hr⟩ := dh_window_source_lag hat ht.2 hu
  unfold dh_window_scaled
  rw [norm_smul, Real.norm_of_nonneg (sub_pos.mpr hat).le]
  exact (mul_le_mul_of_nonneg_left
    (hK (dh_window_lag a t u) hr (dh_window_source a t u) hv)
    (sub_pos.mpr hat).le).trans (dh_window_majorant_le haa' hp0 hC hB ht hu)
/-- Dominated convergence for the rescaled Bochner integral in an abstract
Banach space. The individual integrals are also absolutely integrable. -/
 lemma dh_window_integral_data {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {a a' b p C B : ℝ} (haa' : a < a') (hp0 : 0 ≤ p) (hp1 : p < 1)
    (hC : 0 ≤ C) (hB : 0 ≤ B) (K : ℝ → ℝ → Y)
    (hKc : ContinuousOn (fun z : ℝ × ℝ => K z.1 z.2)
      (Ioi (0 : ℝ) ×ˢ Icc a b))
    (hKb : ∀ r : ℝ, 0 < r → ∀ s ∈ Icc a b,
      ‖K r s‖ ≤ C * (1 + r ^ (-p)) * B) :
    (∀ t ∈ Icc a' b, IntegrableOn (dh_window_scaled a K t) (Ioo 0 1)) ∧
      ContinuousOn (fun t => (∫ u in Ioo (0 : ℝ) 1, dh_window_scaled a K t u : Y))
        (Icc a' b) := by
  let : SecondCountableTopologyEither ℝ Y :=
    ⟨Or.inl (inferInstance : SecondCountableTopology ℝ)⟩
  let S : Set ℝ := Ioo 0 1
  let I : Set ℝ := Icc a' b
  let G : ℝ → ℝ → Y := dh_window_scaled a K
  let M : ℝ → ℝ := dh_window_majorant a a' b p C B
  have hMi : IntegrableOn M S volume := dh_window_majorant_integrable hp0 hp1
  have hGc (t : ℝ) (ht : t ∈ I) : ContinuousOn (G t) S :=
    dh_window_scaled_cont_source (haa'.trans_le ht.1) ht.2 K hKc
  have hGtc (u : ℝ) (hu : u ∈ S) : ContinuousOn (fun t => G t u) I :=
    dh_window_scaled_cont_time haa' hu K hKc
  have hcontrol (t : ℝ) (ht : t ∈ I) (u : ℝ) (hu : u ∈ S) :
      ‖G t u‖ ≤ M u :=
    dh_window_scaled_norm_le haa' hp0 hC hB K hKb ht hu
  have hmeas (t : ℝ) (ht : t ∈ I) :
      AEStronglyMeasurable (G t) (volume.restrict S) :=
    (hGc t ht).aestronglyMeasurable measurableSet_Ioo
  have hdom (t : ℝ) (ht : t ∈ I) :
      ∀ᵐ u ∂(volume.restrict S), ‖G t u‖ ≤ M u :=
    ae_restrict_of_forall_mem measurableSet_Ioo (hcontrol t ht)
  change (∀ t ∈ I, IntegrableOn (G t) S) ∧
    ContinuousOn (fun t => (∫ u in S, G t u : Y)) I
  refine ⟨fun t ht => hMi.mono' (hmeas t ht) (hdom t ht), ?_⟩
  exact continuousOn_of_dominated hmeas hdom hMi
    (ae_restrict_of_forall_mem measurableSet_Ioo hGtc)
/-- Undoing the affine rescaling recovers the moving-endpoint integral. -/
 lemma dh_window_scaled_integral_eq {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (K : ℝ → ℝ → Y) {a t : ℝ} (hat : a < t) :
    ((∫ u in Ioo (0 : ℝ) 1, dh_window_scaled a K t u) : Y) =
      ∫ s in Ioo a t, K (t - s) s := by
  unfold dh_window_scaled dh_window_lag dh_window_source
  rw [integral_smul]
  exact (dh_affine_rescale (fun s => K (t - s) s) hat).symm
attribute [local instance] Chemotaxis.HigherDim.Existence.dh_window_firstNormedGroup
attribute [local instance] Chemotaxis.HigherDim.Existence.dh_window_firstNormedSpace
attribute [local instance] Chemotaxis.HigherDim.Existence.dh_window_firstPairComplete
attribute [local instance] Chemotaxis.HigherDim.Existence.dh_window_firstSeminormedGroup
attribute [local instance] Chemotaxis.HigherDim.Existence.dh_window_firstTraceComplete
attribute [local instance] Chemotaxis.HigherDim.Existence.dh_window_secondContinuousAdd
attribute [local instance] Chemotaxis.HigherDim.Existence.dh_window_secondContinuousSMul
attribute [local instance] Chemotaxis.HigherDim.Existence.dh_window_secondNormedGroup
attribute [local instance] Chemotaxis.HigherDim.Existence.dh_window_secondNormedSpace
attribute [local instance] Chemotaxis.HigherDim.Existence.dh_window_secondPairComplete
attribute [local instance] Chemotaxis.HigherDim.Existence.dh_window_secondSeminormedGroup
attribute [local instance] Chemotaxis.HigherDim.Existence.dh_window_secondTraceComplete
/-- The concrete second-order supremum norm is nonnegative. -/
 lemma dh_window_c2_nonneg (g : Scalar n) : 0 ≤ c2Norm Ω g := by
  unfold c2Norm c1Norm
  exact add_nonneg (add_nonneg (dh_sup_nonneg _) (dh_sup_nonneg _)) (dh_sup_nonneg _)
/-- Uniform Hölder bounds on the forcing yield a common pointwise estimate
for the spatial heat lift and the time derivative. -/
 lemma dh_window_forcing_bounds
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ)
    {a b θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {F : ℝ → KFun Ω} (hFθ : HolderTimeContinuous Ω θ (Icc a b) F) :
    ∃ C B : ℝ, 0 ≤ C ∧ 0 ≤ B ∧
      ∀ r : ℝ, 0 < r → ∀ s ∈ Icc a b,
        ‖dh_secondHeat hΩ H r (F s)‖ ≤ C * (1 + r ^ (-(1 - θ / 2))) * B ∧
        ‖H.dt r (F s)‖ ≤ C * (1 + r ^ (-(1 - θ / 2))) * B := by
  obtain ⟨C, hC, hheat⟩ := dh_second_holder_all hn hΩ H hθ0 hθ1
  obtain ⟨B, hB, hFb⟩ := dh_holder_uniform hFθ
  refine ⟨C, B, hC.le, hB, ?_⟩
  intro r hr s hs
  have hb : c2Norm Ω (ambient Ω (H.op r (F s))) + ‖H.dt r (F s)‖ ≤
      C * (1 + r ^ (-(1 - θ / 2))) * B :=
    (hheat r hr (F s) (hFθ.1 s hs)).trans
      (mul_le_mul_of_nonneg_left (hFb s hs)
        (mul_nonneg hC.le (add_nonneg zero_le_one (Real.rpow_nonneg hr.le _))))
  have hnon : 0 ≤ c2Norm Ω (ambient Ω (H.op r (F s))) := dh_window_c2_nonneg _
  exact ⟨(dh_secondHeat_norm hΩ H hr (F s)).trans
      ((le_add_of_nonneg_right (norm_nonneg _)).trans hb),
    (le_add_of_nonneg_left hnon).trans hb⟩
/-- The time derivative kernel is integrable on the original moving interval. -/
 lemma dh_window_dt_integrable (H : NeumannHeat Ω φ)
    {a b p C B t : ℝ} (hat : a < t) (htb : t ≤ b) (hp1 : p < 1)
    (F : ℝ → KFun Ω) (hFc : ContinuousOn F (Icc a b))
    (hpoint : ∀ r : ℝ, 0 < r → ∀ s ∈ Icc a b,
      ‖H.dt r (F s)‖ ≤ C * (1 + r ^ (-p)) * B) :
    IntegrableOn (fun s => H.dt (t - s) (F s)) (Ioo a t) := by
  have hpow : IntervalIntegrable (fun s : ℝ => (t - s) ^ (-p)) volume a t := by
    have h : IntervalIntegrable (fun u : ℝ => u ^ (-p)) volume (t - t) (t - a) :=
      Chemotaxis.PDE.rpow_neg_intervalIntegrable hp1
    simpa only [sub_sub_cancel] using (h.comp_sub_left t).symm
  have hc : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume a t :=
    intervalIntegrable_const
  have hMi : IntegrableOn (fun s : ℝ => C * (1 + (t - s) ^ (-p)) * B)
      (Ioo a t) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hat.le).mp
      (((hc.add hpow).const_mul C).mul_const B)
  have hDc : ContinuousOn (fun s => (H.dt (t - s) (F s) : KFun Ω)) (Ioo a t) :=
    (H.spec.dt_continuous.comp' (continuous_const.sub continuous_id).continuousOn
      (fun _ hs => sub_pos.mpr hs.2)).clm_apply
        (hFc.mono (fun _ hs => ⟨hs.1.le, hs.2.le.trans htb⟩))
  exact hMi.mono' (hDc.aestronglyMeasurable measurableSet_Ioo)
    (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs =>
      hpoint (t - s) (sub_pos.mpr hs.2) s ⟨hs.1.le, hs.2.le.trans htb⟩)
/-- The spatial heat-jet kernel after affine rescaling, with its target
type fixed before introducing the Bochner integral. -/
 def dh_window_secondIntegrand
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ)
    (a : ℝ) (F : ℝ → KFun Ω) (t u : ℝ) : dh_SecondPair Ω :=
  dh_window_scaled (Y := dh_SecondPair Ω) a
    (fun r s => dh_secondHeat hΩ H r (F s)) t u
/-- The integrated spatial heat-jet trace on the unit interval. -/
 def dh_window_secondIntegral
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ)
    (a : ℝ) (F : ℝ → KFun Ω) (t : ℝ) : dh_SecondPair Ω :=
  ∫ u in Ioo (0 : ℝ) 1, dh_window_secondIntegrand hΩ H a F t u
/-- The spatial heat-jet integral has an integrable integrand and depends
continuously on outer time. -/
 lemma dh_window_second_data
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ)
    {a a' b p C B : ℝ} (haa' : a < a') (hp0 : 0 ≤ p) (hp1 : p < 1)
    (hC : 0 ≤ C) (hB : 0 ≤ B) (F : ℝ → KFun Ω)
    (hFc : ContinuousOn F (Icc a b))
    (hpoint : ∀ r : ℝ, 0 < r → ∀ s ∈ Icc a b,
      ‖dh_secondHeat hΩ H r (F s)‖ ≤ C * (1 + r ^ (-p)) * B) :
    (∀ t ∈ Icc a' b,
      IntegrableOn (dh_window_secondIntegrand hΩ H a F t) (Ioo 0 1)) ∧
      ContinuousOn (dh_window_secondIntegral hΩ H a F) (Icc a' b) := by
  let K : ℝ → ℝ → dh_SecondPair Ω := fun r s => dh_secondHeat hΩ H r (F s)
  have hKc : ContinuousOn (fun z : ℝ × ℝ => K z.1 z.2)
      (Ioi (0 : ℝ) ×ˢ Icc a b) :=
    dh_secondHeat_cont hn hΩ H continuous_fst.continuousOn
      (hFc.comp' continuous_snd.continuousOn (fun _ hz => hz.2))
      (fun _ hz => hz.1)
  change (∀ t ∈ Icc a' b,
    IntegrableOn (dh_window_scaled a K t) (Ioo 0 1)) ∧
      ContinuousOn
        (fun t => (∫ u in Ioo (0 : ℝ) 1, dh_window_scaled a K t u : dh_SecondPair Ω))
        (Icc a' b)
  exact dh_window_integral_data (Y := dh_SecondPair Ω)
    haa' hp0 hp1 hC hB K hKc hpoint
/-- The integral of the compatible spatial jet remains in the closed
convex Neumann graph. -/
 lemma dh_window_second_mem
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ)
    {a t : ℝ} (hat : a < t) (F : ℝ → KFun Ω)
    (hi : IntegrableOn (dh_window_secondIntegrand hΩ H a F t) (Ioo 0 1)) :
    dh_window_secondIntegral hΩ H a F t ∈ dh_secondGraph Ω φ := by
  let S : Set ℝ := Ioo 0 1
  let G : ℝ → dh_SecondPair Ω := dh_window_secondIntegrand hΩ H a F t
  let : IsProbabilityMeasure (volume.restrict S) := ⟨by
    rw [Measure.restrict_apply_univ]
    simp [S, Real.volume_Ioo]⟩
  have hae : ∀ᵐ u ∂(volume.restrict S), G u ∈ dh_secondGraph Ω φ := by
    refine ae_restrict_of_forall_mem measurableSet_Ioo ?_
    intro u hu
    have hr : 0 < dh_window_lag a t u :=
      (dh_window_source_lag hat (le_refl t) hu).2
    change (t - a) • dh_secondHeat hΩ H (dh_window_lag a t u)
      (F (dh_window_source a t u)) ∈ dh_secondGraph Ω φ
    exact dh_secondGraph_smul hΩ (t - a) (dh_secondHeat_mem hΩ H hr _)
  change ((∫ u in S, G u) : dh_SecondPair Ω) ∈ dh_secondGraph Ω φ
  exact (dh_secondGraph_convex hΩ).integral_mem (dh_secondGraph_closed hΩ) hae hi
/-- Projecting the integrated compatible jet onto its value gives the
original Duhamel integral. -/
 lemma dh_window_second_value
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ)
    {a t : ℝ} (hat : a < t) (F : ℝ → KFun Ω)
    (hi : IntegrableOn (dh_window_secondIntegrand hΩ H a F t) (Ioo 0 1)) :
    (dh_window_secondIntegral hΩ H a F t).1.1 = duhamelFrom H a F t := by
  let S : Set ℝ := Ioo 0 1
  let G : ℝ → dh_SecondPair Ω := dh_window_secondIntegrand hΩ H a F t
  let L : dh_SecondPair Ω →L[ℝ] KFun Ω :=
    (ContinuousLinearMap.fst ℝ (KFun Ω)
      (BoundedContinuousFunction (↥(closure Ω)) (E n →L[ℝ] ℝ))).comp
        (ContinuousLinearMap.fst ℝ (dh_FirstPair Ω) (dh_SecondTrace Ω))
  change L ((∫ u in S, G u) : dh_SecondPair Ω) = _
  have hGi : IntegrableOn G S := hi
  calc
    _ = ∫ u in S, L (G u) := (L.integral_comp_comm hGi).symm
    _ = ∫ u in S, (t - a) •
        H.op (dh_window_lag a t u) (F (dh_window_source a t u)) := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro u hu
      have hr : 0 < dh_window_lag a t u :=
        (dh_window_source_lag hat (le_refl t) hu).2
      change (t - a) • (dh_secondHeat hΩ H (dh_window_lag a t u)
        (F (dh_window_source a t u))).1.1 = _
      rw [dh_secondHeat_fst hΩ H hr]
    _ = _ := dh_window_scaled_integral_eq (Y := KFun Ω)
      (fun r s => H.op r (F s)) hat
/-- A continuous path in the compatible second-jet graph gives a
classical Neumann path in the concrete second-order norm. -/
 lemma dh_window_graph_regular (hΩ : IsSmoothBoundedDomain Ω φ)
    {I : Set ℝ} (P : ℝ → dh_SecondPair Ω) (U : ℝ → KFun Ω)
    (hPc : ContinuousOn P I)
    (hPmem : ∀ t ∈ I, P t ∈ dh_secondGraph Ω φ)
    (hPval : ∀ t ∈ I, (P t).1.1 = U t) :
    C2TimeContinuous Ω I U ∧ ∀ t ∈ I, NeumannBC Ω φ (ambient Ω (U t)) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro t ht
    rw [← hPval t ht]
    exact (hPmem t ht).2.1
  · intro t ht
    have hl : Tendsto (fun s => ‖P s - P t‖) (𝓝[I] t) (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp (hPc t ht)
    have hlim : Tendsto (fun s => 3 * ‖P s - P t‖) (𝓝[I] t) (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul hl
    apply squeeze_zero' (Eventually.of_forall fun s => dh_window_c2_nonneg
      (ambient Ω (U s - U t))) ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hb := (dh_secondGraph_dist hΩ (hPmem s hs) (hPmem t ht)).1
    rw [hPval s hs, hPval t ht, dist_eq_norm] at hb
    exact hb
  · intro t ht
    rw [← hPval t ht]
    exact (hPmem t ht).1.2.1
/-- Adding the homogeneous heat lift to the integrated forcing gives the
classical Neumann evolution on the window. -/
 lemma dh_window_spatial_regular
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ)
    {a a' b p C B : ℝ} (haa' : a < a') (hp0 : 0 ≤ p) (hp1 : p < 1)
    (hC : 0 ≤ C) (hB : 0 ≤ B) (h : KFun Ω) (F : ℝ → KFun Ω)
    (hFc : ContinuousOn F (Icc a b))
    (hpoint : ∀ r : ℝ, 0 < r → ∀ s ∈ Icc a b,
      ‖dh_secondHeat hΩ H r (F s)‖ ≤ C * (1 + r ^ (-p)) * B) :
    C2TimeContinuous Ω (Icc a' b) (evolutionFrom H a h F) ∧
      ∀ t ∈ Icc a' b, NeumannBC Ω φ (ambient Ω (evolutionFrom H a h F t)) := by
  let Q : ℝ → dh_SecondPair Ω := dh_window_secondIntegral hΩ H a F
  let P : ℝ → dh_SecondPair Ω := fun t => dh_secondHeat hΩ H (t - a) h + Q t
  let I : Set ℝ := Icc a' b
  obtain ⟨hGi, hQc⟩ := dh_window_second_data hn hΩ H haa' hp0 hp1 hC hB F hFc hpoint
  have htpos (t : ℝ) (ht : t ∈ I) : 0 < t - a := sub_pos.mpr (haa'.trans_le ht.1)
  have hPc : ContinuousOn P I :=
    (dh_secondHeat_cont hn hΩ H (continuous_id.sub continuous_const).continuousOn
      continuousOn_const htpos).add hQc
  have hPmem (t : ℝ) (ht : t ∈ I) : P t ∈ dh_secondGraph Ω φ :=
    dh_secondGraph_add hΩ (dh_secondHeat_mem hΩ H (htpos t ht) h)
      (dh_window_second_mem hΩ H (haa'.trans_le ht.1) F (hGi t ht))
  have hPval (t : ℝ) (ht : t ∈ I) : (P t).1.1 = evolutionFrom H a h F t := by
    have hQval : (Q t).1.1 = duhamelFrom H a F t :=
      dh_window_second_value hΩ H (haa'.trans_le ht.1) F (hGi t ht)
    change (dh_secondHeat hΩ H (t - a) h).1.1 + (Q t).1.1 = _
    rw [dh_secondHeat_fst hΩ H (htpos t ht), hQval]
    rfl
  exact dh_window_graph_regular hΩ P (evolutionFrom H a h F) hPc hPmem hPval
/-- The time derivative integral is continuous by the same scalar majorant
as the spatial jet integral, with the scalar-function Banach target. -/
 lemma dh_window_derivative_continuous
    (H : NeumannHeat Ω φ)
    {a a' b p C B : ℝ} (haa' : a < a') (hp0 : 0 ≤ p) (hp1 : p < 1)
    (hC : 0 ≤ C) (hB : 0 ≤ B) (h : KFun Ω) (F : ℝ → KFun Ω)
    (hFc : ContinuousOn F (Icc a b))
    (hpoint : ∀ r : ℝ, 0 < r → ∀ s ∈ Icc a b,
      ‖H.dt r (F s)‖ ≤ C * (1 + r ^ (-p)) * B) :
    ContinuousOn (evolutionDerivative H a h F) (Icc a' b) := by
  let K : ℝ → ℝ → KFun Ω := fun r s => H.dt r (F s)
  let I : Set ℝ := Icc a' b
  let R : ℝ → KFun Ω := fun t => ∫ u in Ioo (0 : ℝ) 1, dh_window_scaled a K t u
  have hKc : ContinuousOn (fun z : ℝ × ℝ => K z.1 z.2)
      (Ioi (0 : ℝ) ×ˢ Icc a b) :=
    (H.spec.dt_continuous.comp' continuous_fst.continuousOn
      (fun _ hz => hz.1)).clm_apply
      (hFc.comp' continuous_snd.continuousOn (fun _ hz => hz.2))
  obtain ⟨_, hRc⟩ := dh_window_integral_data (Y := KFun Ω)
    haa' hp0 hp1 hC hB K hKc hpoint
  have hRc' : ContinuousOn R I := hRc
  have htpos (t : ℝ) (ht : t ∈ I) : 0 < t - a := sub_pos.mpr (haa'.trans_le ht.1)
  have hRval (t : ℝ) (ht : t ∈ I) :
      R t = ∫ s in Ioo a t, H.dt (t - s) (F s) :=
    dh_window_scaled_integral_eq (Y := KFun Ω) K (haa'.trans_le ht.1)
  have hc : ContinuousOn (fun t => H.dt (t - a) h) I :=
    (H.spec.dt_continuous.comp' (continuous_id.sub continuous_const).continuousOn
      htpos).clm_apply continuousOn_const
  apply ((hc.add (hFc.mono (fun _ ht => ⟨haa'.le.trans ht.1, ht.2⟩))).add hRc').congr
  intro t ht
  change evolutionDerivative H a h F t = H.dt (t - a) h + F t + R t
  rw [hRval t ht, evolutionDerivative]
/-- On every closed positive-time window the spatial and time jet integrals
are continuous, using the same integrable majorant on the rescaled interval. -/
 lemma dh_classical_window
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ)
    {a a' b θ : ℝ} (haa' : a < a') (_ha'b : a' < b)
    (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (h : KFun Ω) (F : ℝ → KFun Ω)
    (hFc : ContinuousOn F (Icc a b))
    (hFθ : HolderTimeContinuous Ω θ (Icc a b) F) :
    (∀ t ∈ Icc a' b, IntegrableOn (fun s => H.dt (t - s) (F s)) (Ioo a t)) ∧
      C2TimeContinuous Ω (Icc a' b) (evolutionFrom H a h F) ∧
      ContinuousOn (evolutionDerivative H a h F) (Icc a' b) ∧
      ∀ t ∈ Icc a' b, NeumannBC Ω φ (ambient Ω (evolutionFrom H a h F t)) := by
  obtain ⟨C, B, hC, hB, hpoint⟩ := dh_window_forcing_bounds hn hΩ H hθ0 hθ1 hFθ
  let p : ℝ := 1 - θ / 2
  have hp0 : 0 ≤ p := by dsimp only [p]; linarith only [hθ1]
  have hp1 : p < 1 := by dsimp only [p]; linarith only [hθ0]
  have hsp (r : ℝ) (hr : 0 < r) (s : ℝ) (hs : s ∈ Icc a b) :
      ‖dh_secondHeat hΩ H r (F s)‖ ≤ C * (1 + r ^ (-p)) * B :=
    (hpoint r hr s hs).1
  have hdt (r : ℝ) (hr : 0 < r) (s : ℝ) (hs : s ∈ Icc a b) :
      ‖H.dt r (F s)‖ ≤ C * (1 + r ^ (-p)) * B :=
    (hpoint r hr s hs).2
  obtain ⟨hC2, hbc⟩ :=
    dh_window_spatial_regular hn hΩ H haa' hp0 hp1 hC hB h F hFc hsp
  exact ⟨fun t ht => dh_window_dt_integrable H (haa'.trans_le ht.1) ht.2 hp1 F hFc hdt,
    hC2, dh_window_derivative_continuous H haa' hp0 hp1 hC hB h F hFc hdt, hbc⟩
/-- H06: spatial Hölder continuity makes the derivative integral genuinely
Bochner integrable and gives continuous second spatial derivatives. -/
theorem evolution_classical_upgrade
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ)
    {a a' b θ : ℝ} (haa' : a < a') (ha'b : a' < b)
    (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (h : KFun Ω) (F : ℝ → KFun Ω)
    (hFc : ContinuousOn F (Icc a b))
    (hFθ : HolderTimeContinuous Ω θ (Icc a b) F) :
    (∀ t ∈ Ioc a b,
      IntegrableOn (fun s => H.dt (t - s) (F s)) (Ioo a t)) ∧
    C2TimeContinuous Ω (Icc a' b) (evolutionFrom H a h F) ∧
    ContinuousOn (evolutionDerivative H a h F) (Ioc a b) ∧
    ∀ t ∈ Icc a' b,
      NeumannBC Ω φ (ambient Ω (evolutionFrom H a h F t)) := by
  obtain ⟨_, hC2, _, hbc⟩ :=
    dh_classical_window hn hΩ H haa' ha'b hθ0 hθ1 h F hFc hFθ
  have hlocal (t : ℝ) (ht : t ∈ Ioc a b) :
      let c := (a + t) / 2
      IntegrableOn (fun s => H.dt (t - s) (F s)) (Ioo a t) ∧
        ContinuousOn (evolutionDerivative H a h F) (Icc c b) := by
    dsimp only
    let c := (a + t) / 2
    have hac : a < c := by dsimp only [c]; linarith only [ht.1]
    have hct : c < t := by dsimp only [c]; linarith only [ht.1]
    obtain ⟨hi, _, hc, _⟩ :=
      dh_classical_window hn hΩ H hac (hct.trans_le ht.2) hθ0 hθ1 h F hFc hFθ
    exact ⟨hi t ⟨hct.le, ht.2⟩, hc⟩
  refine ⟨fun t ht => (hlocal t ht).1, hC2, ?_, hbc⟩
  intro t ht
  let c := (a + t) / 2
  have hct : c < t := by dsimp only [c]; linarith only [ht.1]
  have hc : ContinuousOn (evolutionDerivative H a h F) (Icc c b) := (hlocal t ht).2
  apply (hc t ⟨hct.le, ht.2⟩).mono_of_mem_nhdsWithin
  have hnear : Ioi c ∈ 𝓝[Ioc a b] t :=
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hct)
  filter_upwards [self_mem_nhdsWithin, hnear] with s hs hs'
  exact ⟨(show c < s from hs').le, hs.2⟩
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
open Set Filter Topology MeasureTheory Laplacian
open InnerProductSpace MeasureTheory.Measure
open scoped ContDiff
namespace Chemotaxis.HigherDim.Existence
noncomputable section
variable {n : ℕ} {Ω : Set (E n)} {φ : Scalar n}
/-- The concrete supremum dominates each pointwise norm. -/
 lemma rv_norm_le_sup {Y : Type*} [NormedAddCommGroup Y] {g : E n → Y}
    (hg : ValuesBounded Ω g) {x : E n} (hx : x ∈ closure Ω) :
    ‖g x‖ ≤ supNorm Ω g := by
  apply le_csSup hg
  exact Set.mem_insert_of_mem 0 ⟨x, hx, rfl⟩
/-- A nonnegative pointwise bound gives the same bound on the concrete supremum. -/
 lemma rv_sup_le {Y : Type*} [NormedAddCommGroup Y] {g : E n → Y}
    {C : ℝ} (hC : 0 ≤ C) (hg : ∀ x ∈ closure Ω, ‖g x‖ ≤ C) :
    supNorm Ω g ≤ C := by
  unfold supNorm
  apply csSup_le ⟨0, Set.mem_insert 0 _⟩
  intro v hv
  change v ∈ insert 0 {r | ∃ x ∈ closure Ω, r = ‖g x‖} at hv
  rcases Set.mem_insert_iff.mp hv with he | he
  · rw [he]
    exact hC
  · obtain ⟨x, hx, rfl⟩ := he
    exact hg x hx
/-- The inserted zero makes the concrete supremum nonnegative. -/
 lemma rv_sup_nonneg {Y : Type*} [NormedAddCommGroup Y] (f : E n → Y) :
    0 ≤ supNorm Ω f := by
  unfold supNorm normValues
  exact Real.sSup_nonneg' ⟨0, Set.mem_insert 0 _, le_rfl⟩
/-- The zero ambient representative commutes with subtraction. -/
 lemma rv_ambient_sub (f g : KFun Ω) :
    ambient Ω (f - g) = ambient Ω f - ambient Ω g := by
  classical
  funext x
  by_cases hx : x ∈ closure Ω
  · simp only [Pi.sub_apply, ambient_apply _ hx]
    rfl
  · simp [ambient, hx]
/-- Subtraction preserves classical data and subtracts both derivative traces. -/
 lemma rv_sub_jets (hΩ : IsSmoothBoundedDomain Ω φ) {f g : KFun Ω}
    (hf : C2Regular Ω (ambient Ω f)) (hg : C2Regular Ω (ambient Ω g)) :
    C2Regular Ω (ambient Ω (f - g)) ∧
      EqOn (dWithin Ω (ambient Ω (f - g)))
        (dWithin Ω (ambient Ω f) - dWithin Ω (ambient Ω g)) (closure Ω) ∧
      EqOn (d2Within Ω (ambient Ω (f - g)))
        (d2Within Ω (ambient Ω f) - d2Within Ω (ambient Ω g)) (closure Ω) := by
  have hu := uniqueDiffOn_closure hΩ
  have hc : ContDiffOn ℝ 2 (ambient Ω (f - g)) (closure Ω) := by
    rw [rv_ambient_sub]
    exact hf.1.sub hg.1
  have hd : EqOn (dWithin Ω (ambient Ω (f - g)))
      (dWithin Ω (ambient Ω f) - dWithin Ω (ambient Ω g)) (closure Ω) := by
    intro x hx
    change fderivWithin ℝ (ambient Ω (f - g)) (closure Ω) x = _
    rw [rv_ambient_sub]
    exact fderivWithin_sub (hu x hx)
      (hf.1.differentiableOn (by norm_num) x hx)
      (hg.1.differentiableOn (by norm_num) x hx)
  refine ⟨c2Regular_of_contDiffOn hΩ hc, hd, ?_⟩
  intro x hx
  have hf' : ContDiffOn ℝ 1 (dWithin Ω (ambient Ω f)) (closure Ω) :=
    hf.1.fderivWithin hu (by norm_num)
  have hg' : ContDiffOn ℝ 1 (dWithin Ω (ambient Ω g)) (closure Ω) :=
    hg.1.fderivWithin hu (by norm_num)
  change fderivWithin ℝ (dWithin Ω (ambient Ω (f - g))) (closure Ω) x = _
  rw [fderivWithin_congr' hd hx]
  exact fderivWithin_sub (hu x hx)
    (hf'.differentiableOn (by norm_num) x hx)
    (hg'.differentiableOn (by norm_num) x hx)
/-- Each pointwise jet is bounded by the full second-jet norm. -/
 lemma rv_point_jets {f : Scalar n} (hf : C2Regular Ω f)
    {x : E n} (hx : x ∈ closure Ω) :
    ‖f x‖ ≤ c2Norm Ω f ∧
      ‖dWithin Ω f x‖ ≤ c2Norm Ω f ∧
      ‖d2Within Ω f x‖ ≤ c2Norm Ω f := by
  have h0 := rv_sup_nonneg (Ω := Ω) f
  have h1 := rv_sup_nonneg (Ω := Ω) (dWithin Ω f)
  have h2 := rv_sup_nonneg (Ω := Ω) (d2Within Ω f)
  unfold c2Norm c1Norm
  exact ⟨by linarith only [rv_norm_le_sup hf.2.1 hx, h1, h2],
    by linarith only [rv_norm_le_sup hf.2.2.1 hx, h0, h2],
    by linarith only [rv_norm_le_sup hf.2.2.2 hx, h0, h1]⟩
/-- A single all-positive-lag estimate controls both the spatial second jet
and the time derivative for spatially Hölder data. -/
 lemma rv_second_holder_all (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 < r → ∀ f : KFun Ω,
      HolderFinite Ω θ (ambient Ω f) →
      c2Norm Ω (ambient Ω (H.op r f)) + ‖H.dt r f‖ ≤
        C * (1 + r ^ (-(1 - θ / 2))) * holderNorm Ω θ (ambient Ω f) := by
  obtain ⟨C₀, hC₀, hsmall⟩ := heat_holder_second_estimate hn hΩ H hθ0 hθ1
  obtain ⟨C₁, hC₁, hlarge⟩ := heat_large_time_estimates hn hΩ H hθ0 hθ1
  refine ⟨C₀ + C₁, add_pos hC₀ hC₁, ?_⟩
  intro r hr f hf
  let W := holderNorm Ω θ (ambient Ω f)
  have hWf : ‖f‖ ≤ W := by
    unfold W holderNorm
    rw [(supNorm_ambient Ω f).2]
    exact le_add_of_nonneg_right (le_csSup hf (Set.mem_insert 0 _))
  have hW : 0 ≤ W := (norm_nonneg _).trans hWf
  have hp : 0 ≤ r ^ (-(1 - θ / 2)) := Real.rpow_nonneg hr.le _
  by_cases h : r ≤ 1
  · have he : -1 + θ / 2 = -(1 - θ / 2) := by ring
    have hb := hsmall r ⟨hr, h⟩ f hf
    rw [he] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (le_add_of_nonneg_right hC₁.le)
        (le_add_of_nonneg_left zero_le_one) hp (add_nonneg hC₀.le hC₁.le)) hW)
  · obtain ⟨hfin, hb⟩ := hlarge r (le_of_not_ge h) f
    have hnon : 0 ≤ c1HolderNorm Ω θ (ambient Ω (H.op r f)) := by
      unfold c1HolderNorm c1Norm
      exact add_nonneg (add_nonneg (rv_sup_nonneg _) (rv_sup_nonneg _))
        (le_csSup hfin (Set.mem_insert 0 _))
    calc
      _ ≤ c2Norm Ω (ambient Ω (H.op r f)) + ‖H.dt r f‖ +
          c1HolderNorm Ω θ (ambient Ω (H.op r f)) := le_add_of_nonneg_right hnon
      _ ≤ C₁ * ‖f‖ := hb
      _ ≤ C₁ * W := mul_le_mul_of_nonneg_left hWf hC₁.le
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (calc
          C₁ = C₁ * 1 := (mul_one _).symm
          _ ≤ (C₀ + C₁) * (1 + r ^ (-(1 - θ / 2))) :=
            mul_le_mul (le_add_of_nonneg_left hC₀.le)
              (le_add_of_nonneg_right hp) zero_le_one (add_nonneg hC₀.le hC₁.le)) hW
/-- Scalar multiplication commutes with the zero ambient extension. -/
 lemma rv_ambient_smul (c : ℝ) (f : KFun Ω) :
    ambient Ω (c • f) = c • ambient Ω f := by
  classical
  funext x
  by_cases hx : x ∈ closure Ω <;> simp [ambient, hx]
/-- A scalar multiple of Hölder data has the corresponding Hölder bound. -/
 lemma rv_holder_smul {η : ℝ} {f : KFun Ω}
    (hf : HolderFinite Ω η (ambient Ω f)) (c : ℝ) :
    HolderFinite Ω η (ambient Ω (c • f)) ∧
      holderNorm Ω η (ambient Ω (c • f)) ≤
        ‖c‖ * holderNorm Ω η (ambient Ω f) := by
  have hs : 0 ≤ holderSeminorm Ω η (ambient Ω f) :=
    le_csSup hf (Set.mem_insert 0 _)
  have hb : ∀ r ∈ holderValues Ω η (ambient Ω (c • f)),
      r ≤ ‖c‖ * holderSeminorm Ω η (ambient Ω f) := by
    intro r hr
    change r ∈ insert 0 {z | ∃ x ∈ closure Ω, ∃ y ∈ closure Ω,
      x ≠ y ∧ z = ‖ambient Ω (c • f) x - ambient Ω (c • f) y‖ / ‖x - y‖ ^ η} at hr
    rcases Set.mem_insert_iff.mp hr with hzero | hrest
    · rw [hzero]
      exact mul_nonneg (norm_nonneg _) hs
    · obtain ⟨x, hx, y, hy, hxy, rfl⟩ := hrest
      rw [rv_ambient_smul]
      change ‖c • ambient Ω f x - c • ambient Ω f y‖ / ‖x - y‖ ^ η ≤ _
      rw [← smul_sub, norm_smul, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left
        (le_csSup hf (Set.mem_insert_of_mem 0 ⟨x, hx, y, hy, hxy, rfl⟩))
        (norm_nonneg c)
  have hb' : holderSeminorm Ω η (ambient Ω (c • f)) ≤
      ‖c‖ * holderSeminorm Ω η (ambient Ω f) :=
    csSup_le ⟨0, Set.mem_insert 0 _⟩ hb
  refine ⟨⟨_, hb⟩, ?_⟩
  unfold holderNorm
  rw [(supNorm_ambient Ω (c • f)).2, (supNorm_ambient Ω f).2, norm_smul, mul_add]
  exact add_le_add (le_refl (‖c‖ * ‖f‖)) hb'
/-- A continuous scalar path times fixed Hölder data is Hölder-norm continuous. -/
 lemma rv_holder_path {η : ℝ} {f : KFun Ω} {I : Set ℝ}
    (hf : HolderFinite Ω η (ambient Ω f)) {a : ℝ → ℝ} (ha : Continuous a) :
    HolderTimeContinuous Ω η I (fun t => a t • f) := by
  refine ⟨fun t _ => (rv_holder_smul hf (a t)).1, ?_⟩
  intro t ht
  let W := holderNorm Ω η (ambient Ω f)
  have hc : Continuous (fun s => ‖a s - a t‖ * W) :=
    (ha.sub continuous_const).norm.mul continuous_const
  have hlim : Tendsto (fun s => ‖a s - a t‖ * W) (𝓝[I] t) (𝓝 0) := by
    simpa only [sub_self, norm_zero, zero_mul] using
      (hc.tendsto t).mono_left (nhdsWithin_le_nhds : 𝓝[I] t ≤ 𝓝 t)
  apply squeeze_zero' ?_ ?_ hlim
  · apply Eventually.of_forall
    intro s
    change 0 ≤ holderNorm Ω η (ambient Ω (a s • f - a t • f))
    rw [← sub_smul]
    unfold holderNorm
    exact add_nonneg (rv_sup_nonneg _)
      (le_csSup (rv_holder_smul hf (a s - a t)).1 (Set.mem_insert 0 _))
  · apply Eventually.of_forall
    intro s
    change holderNorm Ω η (ambient Ω (a s • f - a t • f)) ≤ ‖a s - a t‖ * W
    rw [← sub_smul]
    exact (rv_holder_smul hf (a s - a t)).2
/-- The exponential resolvent orbit solves the mild equation at every positive time. -/
 lemma rv_evolution_scaled (H : NeumannHeat Ω φ) {μ : ℝ}
    (hμ : 0 < μ) (f : KFun Ω) {t : ℝ} (ht : 0 < t) :
    evolutionFrom H 0 (Real.exp (-μ) • resolventValue H μ f)
      (fun s => Real.exp (μ * (s - 1)) • f) t =
        Real.exp (μ * (t - 1)) • resolventValue H μ f := by
  let G : ℝ → KFun Ω := fun s => Real.exp (-μ * s) • H.op s f
  let k : ℝ := Real.exp (μ * (t - 1))
  have hi : IntegrableOn G (Ioi 0) := resolvent_integrable H hμ f
  have hit : IntegrableOn G (Ioi t) := hi.mono_set (Ioi_subset_Ioi ht.le)
  have hsplit : (∫ s in Ioo (0 : ℝ) t, G s) + (∫ s in Ioi t, G s) =
      resolventValue H μ f := by
    have hs := intervalIntegral.integral_interval_add_Ioi hi hit
    simpa only [resolventValue, G, intervalIntegral.integral_of_le ht.le,
      integral_Ioc_eq_integral_Ioo] using hs
  have htail0 : (∫ s in Ioi t, G s) =
      Real.exp (-μ * t) • H.op t (resolventValue H μ f) := by
    calc
      _ = ∫ s in Ioi (0 : ℝ), G (s + t) := rv_translate G t
      _ = ∫ s in Ioi (0 : ℝ), Real.exp (-μ * t) • H.op t (G s) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro s hs
        change Real.exp (-μ * (s + t)) • H.op (s + t) f =
          Real.exp (-μ * t) • H.op t (Real.exp (-μ * s) • H.op s f)
        rw [add_comm s t, H.spec.add t s ht.le (le_of_lt hs),
          ContinuousLinearMap.comp_apply, show -μ * (t + s) = -μ * t + -μ * s by ring,
          Real.exp_add, map_smul, smul_smul]
      _ = _ := by (rw [integral_smul, (H.op t).integral_comp_comm hi]; rfl)
  have htail : k • (∫ s in Ioi t, G s) =
      H.op t (Real.exp (-μ) • resolventValue H μ f) := by
    rw [htail0, smul_smul, map_smul]
    dsimp only [k]
    rw [← Real.exp_add, show μ * (t - 1) + -μ * t = -μ by ring]
  have hreflect : (∫ s in Ioo (0 : ℝ) t, G (t - s)) =
      ∫ s in Ioo (0 : ℝ) t, G s := by
    have he := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := t) G t
    simpa only [sub_self, sub_zero, intervalIntegral.integral_of_le ht.le,
      integral_Ioc_eq_integral_Ioo] using he
  have hprefix : duhamelFrom H 0 (fun s => Real.exp (μ * (s - 1)) • f) t =
      k • (∫ s in Ioo (0 : ℝ) t, G s) := by
    unfold duhamelFrom
    calc
      _ = ∫ s in Ioo (0 : ℝ) t, k • G (t - s) := by
        apply setIntegral_congr_fun measurableSet_Ioo
        intro s _
        change H.op (t - s) (Real.exp (μ * (s - 1)) • f) =
          Real.exp (μ * (t - 1)) • (Real.exp (-μ * (t - s)) • H.op (t - s) f)
        rw [map_smul, smul_smul, ← Real.exp_add,
          show μ * (t - 1) + -μ * (t - s) = μ * (s - 1) by ring]
      _ = _ := by rw [integral_smul, hreflect]
  unfold evolutionFrom
  rw [sub_zero, hprefix, ← htail, ← smul_add,
    add_comm (∫ s in Ioi t, G s) (∫ s in Ioo (0 : ℝ) t, G s), hsplit]
/-- Classical lifting of the exponential orbit at the interior time one. -/
 lemma rv_classical_equation (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ)
    {μ η : ℝ} (hμ : 0 < μ) (hη : 0 < η) (hη1 : η < 1)
    (f : KFun Ω) (hf : HolderFinite Ω η (ambient Ω f)) :
    C2Regular Ω (ambient Ω (resolventValue H μ f)) ∧
      NeumannBC Ω φ (ambient Ω (resolventValue H μ f)) ∧
      ∀ x ∈ closure Ω,
        μ * ambient Ω (resolventValue H μ f) x -
          lapWithin Ω (ambient Ω (resolventValue H μ f)) x = ambient Ω f x := by
  let R := resolventValue H μ f
  let h : KFun Ω := Real.exp (-μ) • R
  let a : ℝ → ℝ := fun t => Real.exp (μ * (t - 1))
  let F : ℝ → KFun Ω := fun t => a t • f
  have ha : Continuous a := by
    dsimp only [a]
    fun_prop
  have hFc : Continuous F := ha.smul continuous_const
  have hFθ : HolderTimeContinuous Ω η (Icc 0 2) F := rv_holder_path hf ha
  obtain ⟨_, hC2, _, hbc⟩ := evolution_classical_upgrade hn hΩ H
    (a := 0) (a' := 1 / 2) (b := 2) (by norm_num) (by norm_num)
    hη hη1 h F hFc.continuousOn hFθ
  have h1 : (1 : ℝ) ∈ Icc (1 / 2) 2 := by norm_num
  have he : evolutionFrom H 0 h F 1 = R := rv_evolution_one H hμ f
  have hr := hC2.1 1 h1
  have hb := hbc 1 h1
  rw [he] at hr hb
  obtain ⟨hd, heq⟩ := evolution_classical_equation hn hΩ H
    (a := 0) (b := 2) (by norm_num) hη hη1 h F hFc.continuousOn hFθ
    1 (by norm_num)
  have ha' : HasDerivAt a μ 1 := by
    have hh := (((hasDerivAt_id (1 : ℝ)).sub_const 1).const_mul μ).exp
    simpa [a] using hh
  have hd' : HasDerivAt (evolutionFrom H 0 h F) (μ • R) 1 := by
    apply (ha'.smul_const R).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with t ht
    exact rv_evolution_scaled H hμ f ht
  have hdEq := hd.unique hd'
  have hF1 : F 1 = f := by simp [F, a]
  rw [hdEq, he, hF1] at heq
  refine ⟨hr, hb, ?_⟩
  intro x hx
  have hh := heq x hx
  rw [rv_ambient_smul] at hh
  change μ * ambient Ω R x = lapWithin Ω (ambient Ω R) x + ambient Ω f x at hh
  change μ * ambient Ω R x - lapWithin Ω (ambient Ω R) x = ambient Ω f x
  linarith only [hh]
/-- Both within derivative traces scale linearly on classical data. -/
 lemma rv_smul_jets (hΩ : IsSmoothBoundedDomain Ω φ) {f : KFun Ω}
    (hf : C2Regular Ω (ambient Ω f)) (c : ℝ) :
    C2Regular Ω (ambient Ω (c • f)) ∧
      EqOn (dWithin Ω (ambient Ω (c • f))) (c • dWithin Ω (ambient Ω f)) (closure Ω) ∧
      EqOn (d2Within Ω (ambient Ω (c • f))) (c • d2Within Ω (ambient Ω f)) (closure Ω) := by
  have hu := uniqueDiffOn_closure hΩ
  have hc : ContDiffOn ℝ 2 (ambient Ω (c • f)) (closure Ω) := by
    rw [rv_ambient_smul]
    exact contDiffOn_const.smul hf.1
  have hd : EqOn (dWithin Ω (ambient Ω (c • f)))
      (c • dWithin Ω (ambient Ω f)) (closure Ω) := by
    intro x hx
    change fderivWithin ℝ (ambient Ω (c • f)) (closure Ω) x =
      c • fderivWithin ℝ (ambient Ω f) (closure Ω) x
    rw [rv_ambient_smul]
    exact fderivWithin_const_smul (hu x hx)
      (hf.1.differentiableOn (by norm_num) x hx) c
  refine ⟨c2Regular_of_contDiffOn hΩ hc, hd, ?_⟩
  intro x hx
  have hcd : ContDiffOn ℝ 1 (dWithin Ω (ambient Ω f)) (closure Ω) :=
    hf.1.fderivWithin hu (by norm_num)
  change fderivWithin ℝ (dWithin Ω (ambient Ω (c • f))) (closure Ω) x =
    c • fderivWithin ℝ (dWithin Ω (ambient Ω f)) (closure Ω) x
  rw [fderivWithin_congr' hd hx]
  exact fderivWithin_const_smul (hu x hx)
    (hcd.differentiableOn (by norm_num) x hx) c
/-- The classical heat orbit is continuous at each fixed spatial jet evaluation. -/
 lemma rv_trace_cont {Y : Type*} [NormedAddCommGroup Y]
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ) (f : KFun Ω)
    (J : KFun Ω → Y)
    (hJ : ∀ {u : KFun Ω}, C2Regular Ω (ambient Ω u) →
      ‖J u‖ ≤ c2Norm Ω (ambient Ω u))
    (hsub : ∀ {u v : KFun Ω}, C2Regular Ω (ambient Ω u) →
      C2Regular Ω (ambient Ω v) → J (u - v) = J u - J v) :
    ContinuousOn (fun s => J (H.op s f)) (Ioi 0) := by
  intro t ht
  change Tendsto (fun s => J (H.op s f)) (𝓝[Ioi 0] t) (𝓝 (J (H.op t f)))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    ((H.spec.classical f).2 t ht)
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hu := (H.spec.classical f).1 s hs
  have hv := (H.spec.classical f).1 t ht
  rw [← hsub hu hv]
  exact hJ (rv_sub_jets hΩ hu hv).1
/-- The scalar profile is continuous at strictly positive times. -/
 lemma rv_profile_continuous (μ p : ℝ) :
    ContinuousOn (fun s : ℝ => Real.exp (-μ * s) * (1 + s ^ (-p))) (Ioi 0) := by
  have hec : Continuous (fun s : ℝ => Real.exp (-μ * s)) := by fun_prop
  have hpc : ContinuousOn (fun s : ℝ => s ^ (-p)) (Ioi 0) :=
    continuousOn_id.rpow_const (fun _ hs => Or.inl (ne_of_gt (Set.mem_Ioi.mp hs)))
  exact hec.continuousOn.mul (continuousOn_const.add hpc)
/-- At small lags the exponential weight is at most one. -/
 lemma rv_profile_small_le {μ p s : ℝ} (hμ : 0 < μ) (hs : 0 < s) :
    ‖Real.exp (-μ * s) * (1 + s ^ (-p))‖ ≤ 1 + s ^ (-p) := by
  have hq : 0 ≤ 1 + s ^ (-p) :=
    add_nonneg zero_le_one (Real.rpow_nonneg hs.le _)
  have hexp : Real.exp (-μ * s) ≤ 1 := by
    calc
      _ ≤ Real.exp 0 :=
        Real.exp_le_exp.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hμ.le) hs.le)
      _ = 1 := Real.exp_zero
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hq)]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hexp hq
/-- At large lags the inverse power is at most one. -/
 lemma rv_profile_large_le {μ p s : ℝ} (hp0 : 0 ≤ p) (hs : 1 < s) :
    ‖Real.exp (-μ * s) * (1 + s ^ (-p))‖ ≤ Real.exp (-μ * s) * 2 := by
  have hp : s ^ (-p) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hs.le (neg_nonpos.mpr hp0)
  have hq : 0 ≤ 1 + s ^ (-p) :=
    add_nonneg zero_le_one (Real.rpow_nonneg (zero_lt_one.trans hs).le _)
  have hle : 1 + s ^ (-p) ≤ 2 := by linarith only [hp]
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hq)]
  exact mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
/-- The singular power is integrable on the first unit interval. -/
 lemma rv_profile_small_integrable {μ p : ℝ} (hμ : 0 < μ) (hp1 : p < 1) :
    IntegrableOn (fun s : ℝ => Real.exp (-μ * s) * (1 + s ^ (-p))) (Ioc 0 1) := by
  have hpow : IntervalIntegrable (fun s : ℝ => s ^ (-p)) volume 0 1 :=
    Chemotaxis.PDE.rpow_neg_intervalIntegrable hp1
  have hconst : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 1 :=
    intervalIntegrable_const
  have hsum : IntervalIntegrable (fun s : ℝ => 1 + s ^ (-p)) volume 0 1 :=
    hconst.add hpow
  have hi : IntegrableOn (fun s : ℝ => 1 + s ^ (-p)) (Ioc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (zero_le_one : (0 : ℝ) ≤ 1)).mp hsum
  have hsub : Ioc (0 : ℝ) 1 ⊆ Ioi 0 :=
    fun _ hs => Set.mem_Ioi.mpr (Set.mem_Ioc.mp hs).1
  have hc := (rv_profile_continuous μ p).mono hsub
  exact hi.mono' (hc.aestronglyMeasurable measurableSet_Ioc)
    (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs =>
      rv_profile_small_le hμ (p := p) (Set.mem_Ioc.mp hs).1)
/-- The tail is dominated by twice an integrable exponential. -/
 lemma rv_profile_large_integrable {μ p : ℝ} (hμ : 0 < μ) (hp0 : 0 ≤ p) :
    IntegrableOn (fun s : ℝ => Real.exp (-μ * s) * (1 + s ^ (-p))) (Ioi 1) := by
  have hi : IntegrableOn (fun s : ℝ => Real.exp (-μ * s) * 2) (Ioi 1) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hμ) (1 : ℝ)).mul_const 2
  have hsub : Ioi (1 : ℝ) ⊆ Ioi 0 := Ioi_subset_Ioi zero_le_one
  have hc := (rv_profile_continuous μ p).mono hsub
  exact hi.mono' (hc.aestronglyMeasurable measurableSet_Ioi)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs =>
      rv_profile_large_le (μ := μ) hp0 (Set.mem_Ioi.mp hs))
/-- The scalar majorant for the full resolvent is integrable, including at zero. -/
 lemma rv_profile_integrable {μ p : ℝ} (hμ : 0 < μ)
    (hp0 : 0 ≤ p) (hp1 : p < 1) :
    IntegrableOn (fun s : ℝ => Real.exp (-μ * s) * (1 + s ^ (-p))) (Ioi 0) := by
  have hsplit : Ioc (0 : ℝ) 1 ∪ Ioi 1 = Ioi 0 := by
    ext s
    simp only [Set.mem_union, Set.mem_Ioc, Set.mem_Ioi]
    constructor
    · rintro (⟨h0, _⟩ | h1)
      · exact h0
      · exact zero_lt_one.trans h1
    · intro h0
      by_cases h1 : s ≤ 1
      · exact Or.inl ⟨h0, h1⟩
      · exact Or.inr (lt_of_not_ge h1)
  rw [← hsplit]
  exact (rv_profile_small_integrable hμ hp1).union (rv_profile_large_integrable hμ hp0)
/-- Two dominated spatial differentiations identify both jets in the interior. -/
 lemma rv_integrated_jets (hΩ : IsSmoothBoundedDomain Ω φ)
    {v : KFun Ω}
    (F : ℝ → KFun Ω) (b : ℝ → ℝ) (hb : IntegrableOn b (Ioi (0 : ℝ)))
    (hreg : ∀ s ∈ Ioi (0 : ℝ), C2Regular Ω (ambient Ω (F s)))
    (hbound : ∀ s ∈ Ioi (0 : ℝ), c2Norm Ω (ambient Ω (F s)) ≤ b s)
    (hc : ContinuousOn F (Ioi (0 : ℝ)))
    (hc1 : ∀ x ∈ Ω, ContinuousOn (fun s => dWithin Ω (ambient Ω (F s)) x)
      (Ioi (0 : ℝ)))
    (hc2 : ∀ x ∈ Ω, ContinuousOn (fun s => d2Within Ω (ambient Ω (F s)) x)
      (Ioi (0 : ℝ)))
    (he : ∀ x ∈ closure Ω, ambient Ω v x =
      ∫ s in Ioi (0 : ℝ), ambient Ω (F s) x) :
    ∀ x ∈ Ω,
      dWithin Ω (ambient Ω v) x =
        (∫ s in Ioi (0 : ℝ), dWithin Ω (ambient Ω (F s)) x) ∧
      d2Within Ω (ambient Ω v) x =
        (∫ s in Ioi (0 : ℝ), d2Within Ω (ambient Ω (F s)) x) := by
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let F₀ : E n → ℝ → ℝ := fun x s => ambient Ω (F s) x
  let F₁ : E n → ℝ → E n →L[ℝ] ℝ := fun x s => dWithin Ω (ambient Ω (F s)) x
  let F₂ : E n → ℝ → E n →L[ℝ] (E n →L[ℝ] ℝ) :=
    fun x s => d2Within Ω (ambient Ω (F s)) x
  have hae : ∀ᵐ s ∂μ, s ∈ Ioi (0 : ℝ) := ae_restrict_mem measurableSet_Ioi
  have hb' : Integrable b μ := hb
  have hpoint : ∀ s ∈ Ioi (0 : ℝ), ∀ x ∈ closure Ω,
      ‖F₀ x s‖ ≤ b s ∧ ‖F₁ x s‖ ≤ b s ∧ ‖F₂ x s‖ ≤ b s := by
    intro s hs x hx
    obtain ⟨h0, h1, h2⟩ := rv_point_jets (hreg s hs) hx
    exact ⟨h0.trans (hbound s hs), h1.trans (hbound s hs),
      h2.trans (hbound s hs)⟩
  have hm0 (x : E n) (hx : x ∈ closure Ω) : AEStronglyMeasurable (F₀ x) μ := by
    have h := (BoundedContinuousFunction.evalCLM ℝ
      (⟨x, hx⟩ : ↥(closure Ω))).continuous.comp_continuousOn hc
    apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
    apply h.congr
    intro s _
    exact ambient_apply (F s) hx
  have hm1 (x : E n) (hx : x ∈ Ω) : AEStronglyMeasurable (F₁ x) μ :=
    (hc1 x hx).aestronglyMeasurable measurableSet_Ioi
  have hm2 (x : E n) (hx : x ∈ Ω) : AEStronglyMeasurable (F₂ x) μ :=
    (hc2 x hx).aestronglyMeasurable measurableSet_Ioi
  have hi0 (x : E n) (hx : x ∈ closure Ω) : Integrable (F₀ x) μ :=
    hb'.mono' (hm0 x hx) (hae.mono fun s hs => (hpoint s hs x hx).1)
  have hi1 (x : E n) (hx : x ∈ Ω) : Integrable (F₁ x) μ :=
    hb'.mono' (hm1 x hx)
      (hae.mono fun s hs => (hpoint s hs x (subset_closure hx)).2.1)
  have hD1 (x : E n) (hx : x ∈ Ω) :
      HasFDerivAt (fun y => ∫ s, F₀ y s ∂μ) (∫ s, F₁ x s ∂μ) x := by
    apply hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F' := F₁) (s := Ω) (hΩ.isOpen.mem_nhds hx)
    · filter_upwards [hΩ.isOpen.mem_nhds hx] with y hy
      exact hm0 y (subset_closure hy)
    · exact hi0 x (subset_closure hx)
    · exact hm1 x hx
    · exact hae.mono fun s hs y hy => (hpoint s hs y (subset_closure hy)).2.1
    · exact hb'
    · filter_upwards [hae] with s hs y hy
      have hd := ((hreg s hs).1.differentiableOn (by norm_num)
        y (subset_closure hy)).hasFDerivWithinAt
      exact hd.hasFDerivAt (mem_of_superset (hΩ.isOpen.mem_nhds hy) subset_closure)
  have hE1 (x : E n) (hx : x ∈ Ω) :
      dWithin Ω (ambient Ω v) x = ∫ s, F₁ x s ∂μ := by
    have hEq : ambient Ω v =ᶠ[𝓝 x] (fun y => ∫ s, F₀ y s ∂μ) := by
      filter_upwards [hΩ.isOpen.mem_nhds hx] with y hy
      exact he y (subset_closure hy)
    rw [dWithin_eq_fderiv hΩ.isOpen _ hx, ((hD1 x hx).congr_of_eventuallyEq hEq).fderiv]
  have hD2 (x : E n) (hx : x ∈ Ω) :
      HasFDerivAt (fun y => ∫ s, F₁ y s ∂μ) (∫ s, F₂ x s ∂μ) x := by
    apply hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F' := F₂) (s := Ω) (hΩ.isOpen.mem_nhds hx)
    · filter_upwards [hΩ.isOpen.mem_nhds hx] with y hy
      exact hm1 y hy
    · exact hi1 x hx
    · exact hm2 x hx
    · exact hae.mono fun s hs y hy => (hpoint s hs y (subset_closure hy)).2.2
    · exact hb'
    · filter_upwards [hae] with s hs y hy
      have hcd : ContDiffOn ℝ 1 (dWithin Ω (ambient Ω (F s))) (closure Ω) :=
        (hreg s hs).1.fderivWithin (uniqueDiffOn_closure hΩ) (by norm_num)
      have hd := (hcd.differentiableOn (by norm_num)
        y (subset_closure hy)).hasFDerivWithinAt
      exact hd.hasFDerivAt (mem_of_superset (hΩ.isOpen.mem_nhds hy) subset_closure)
  have hE2 (x : E n) (hx : x ∈ Ω) :
      d2Within Ω (ambient Ω v) x = ∫ s, F₂ x s ∂μ := by
    have hEq : dWithin Ω (ambient Ω v) =ᶠ[𝓝 x] (fun y => ∫ s, F₁ y s ∂μ) := by
      filter_upwards [hΩ.isOpen.mem_nhds hx] with y hy
      exact hE1 y hy
    rw [d2Within, fderivWithin_of_mem_nhds
      (mem_of_superset (hΩ.isOpen.mem_nhds hx) subset_closure),
      ((hD2 x hx).congr_of_eventuallyEq hEq).fderiv]
  exact fun x hx => ⟨hE1 x hx, hE2 x hx⟩
/-- An integrable majorant for the jets bounds the norm of their value integral. -/
 lemma rv_integrated_norm (hΩ : IsSmoothBoundedDomain Ω φ)
    {v : KFun Ω} (hv : C2Regular Ω (ambient Ω v))
    (F : ℝ → KFun Ω) (b : ℝ → ℝ) (hb : IntegrableOn b (Ioi 0))
    (hbn : ∀ s ∈ Ioi (0 : ℝ), 0 ≤ b s)
    (hreg : ∀ s ∈ Ioi (0 : ℝ), C2Regular Ω (ambient Ω (F s)))
    (hbound : ∀ s ∈ Ioi (0 : ℝ), c2Norm Ω (ambient Ω (F s)) ≤ b s)
    (he : ∀ x ∈ closure Ω, ambient Ω v x =
      ∫ s in Ioi (0 : ℝ), ambient Ω (F s) x)
    (hjets : ∀ x ∈ Ω,
      dWithin Ω (ambient Ω v) x =
        (∫ s in Ioi (0 : ℝ), dWithin Ω (ambient Ω (F s)) x) ∧
      d2Within Ω (ambient Ω v) x =
        (∫ s in Ioi (0 : ℝ), d2Within Ω (ambient Ω (F s)) x)) :
    c2Norm Ω (ambient Ω v) ≤ 3 * (∫ s in Ioi (0 : ℝ), b s) := by
  let B := ∫ s in Ioi (0 : ℝ), b s
  have hB : 0 ≤ B :=
    integral_nonneg_of_ae (ae_restrict_of_forall_mem measurableSet_Ioi hbn)
  have hpoint (s : ℝ) (hs : s ∈ Ioi 0) (x : E n) (hx : x ∈ closure Ω) :
      ‖ambient Ω (F s) x‖ ≤ b s ∧
      ‖dWithin Ω (ambient Ω (F s)) x‖ ≤ b s ∧
      ‖d2Within Ω (ambient Ω (F s)) x‖ ≤ b s := by
    obtain ⟨h0, h1, h2⟩ := rv_point_jets (hreg s hs) hx
    exact ⟨h0.trans (hbound s hs), h1.trans (hbound s hs), h2.trans (hbound s hs)⟩
  have h0 (x : E n) (hx : x ∈ closure Ω) : ‖ambient Ω v x‖ ≤ B := by
    rw [he x hx]
    exact norm_integral_le_of_norm_le hb
      (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs => (hpoint s hs x hx).1)
  have h1 (x : E n) (hx : x ∈ Ω) : ‖dWithin Ω (ambient Ω v) x‖ ≤ B := by
    rw [(hjets x hx).1]
    exact norm_integral_le_of_norm_le hb
      (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs =>
        (hpoint s hs x (subset_closure hx)).2.1)
  have h2 (x : E n) (hx : x ∈ Ω) : ‖d2Within Ω (ambient Ω v) x‖ ≤ B := by
    rw [(hjets x hx).2]
    exact norm_integral_le_of_norm_le hb
      (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs =>
        (hpoint s hs x (subset_closure hx)).2.2)
  have hc : ContDiffOn ℝ 1 (dWithin Ω (ambient Ω v)) (closure Ω) :=
    hv.1.fderivWithin (uniqueDiffOn_closure hΩ) (by norm_num)
  have hc2 : ContDiffOn ℝ 0 (d2Within Ω (ambient Ω v)) (closure Ω) :=
    hc.fderivWithin (uniqueDiffOn_closure hΩ) (by norm_num)
  have h1' : ∀ x ∈ closure Ω, ‖dWithin Ω (ambient Ω v) x‖ ≤ B :=
    le_on_closure h1 hc.continuousOn.norm continuousOn_const
  have h2' : ∀ x ∈ closure Ω, ‖d2Within Ω (ambient Ω v) x‖ ≤ B :=
    le_on_closure h2 hc2.continuousOn.norm continuousOn_const
  unfold c2Norm c1Norm
  change _ ≤ 3 * B
  linarith only [rv_sup_le hB h0, rv_sup_le hB h1', rv_sup_le hB h2']
/-- Both jets of the exponentially weighted heat orbit are continuous for positive lags. -/
 lemma rv_weighted_jet_cont (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ) (μ : ℝ) (f : KFun Ω) :
    (∀ x ∈ Ω, ContinuousOn
      (fun s => dWithin Ω (ambient Ω (Real.exp (-μ * s) • H.op s f)) x) (Ioi 0)) ∧
    (∀ x ∈ Ω, ContinuousOn
      (fun s => d2Within Ω (ambient Ω (Real.exp (-μ * s) • H.op s f)) x) (Ioi 0)) := by
  have hec : Continuous (fun s : ℝ => Real.exp (-μ * s)) := by fun_prop
  constructor
  · intro x hx
    have hc := rv_trace_cont hΩ H f (fun u => dWithin Ω (ambient Ω u) x)
      (fun hu => (rv_point_jets hu (subset_closure hx)).2.1)
      (fun hu hv => (rv_sub_jets hΩ hu hv).2.1 (subset_closure hx))
    apply (hec.continuousOn.smul hc).congr
    intro s hs
    exact (rv_smul_jets hΩ ((H.spec.classical f).1 s hs)
      (Real.exp (-μ * s))).2.1 (subset_closure hx)
  · intro x hx
    have hc := rv_trace_cont hΩ H f (fun u => d2Within Ω (ambient Ω u) x)
      (fun hu => (rv_point_jets hu (subset_closure hx)).2.2)
      (fun hu hv => (rv_sub_jets hΩ hu hv).2.2 (subset_closure hx))
    apply (hec.continuousOn.smul hc).congr
    intro s hs
    exact (rv_smul_jets hΩ ((H.spec.classical f).1 s hs)
      (Real.exp (-μ * s))).2.2 (subset_closure hx)
/-- The resolvent satisfies the uniform second-order bound on Hölder data. -/
 lemma rv_classical_bound (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ)
    {μ η : ℝ} (hμ : 0 < μ) (hη : 0 < η) (hη1 : η < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : KFun Ω, HolderRegular Ω η (ambient Ω f) →
      C2Regular Ω (ambient Ω (resolventValue H μ f)) →
      c2Norm Ω (ambient Ω (resolventValue H μ f)) ≤
        C * holderNorm Ω η (ambient Ω f) := by
  obtain ⟨C, hC, hheat⟩ := rv_second_holder_all hn hΩ H hη hη1
  let p : ℝ := 1 - η / 2
  let m : ℝ → ℝ := fun s => Real.exp (-μ * s) * (1 + s ^ (-p))
  have hp0 : 0 ≤ p := by dsimp only [p]; linarith only [hη1]
  have hp1 : p < 1 := by dsimp only [p]; linarith only [hη]
  have hm : IntegrableOn m (Ioi 0) := rv_profile_integrable hμ hp0 hp1
  have hm0 (s : ℝ) (hs : s ∈ Ioi 0) : 0 ≤ m s :=
    mul_nonneg (Real.exp_pos _).le (add_nonneg zero_le_one (Real.rpow_nonneg hs.le _))
  let M := ∫ s in Ioi (0 : ℝ), m s
  have hM : 0 ≤ M :=
    integral_nonneg_of_ae (ae_restrict_of_forall_mem measurableSet_Ioi hm0)
  refine ⟨3 * M * C, mul_nonneg (mul_nonneg (by norm_num) hM) hC.le, ?_⟩
  intro f hf hv
  let W := holderNorm Ω η (ambient Ω f)
  have hW : 0 ≤ W := (rv_sup_nonneg (ambient Ω f)).trans (holder_controls_values hf)
  let G : ℝ → KFun Ω := fun s => Real.exp (-μ * s) • H.op s f
  let b : ℝ → ℝ := fun s => m s * (C * W)
  have hb : IntegrableOn b (Ioi 0) := hm.mul_const _
  have hb0 (s : ℝ) (hs : s ∈ Ioi 0) : 0 ≤ b s :=
    mul_nonneg (hm0 s hs) (mul_nonneg hC.le hW)
  have hreg (s : ℝ) (hs : s ∈ Ioi 0) : C2Regular Ω (ambient Ω (G s)) :=
    (rv_smul_jets hΩ ((H.spec.classical f).1 s hs) (Real.exp (-μ * s))).1
  have hbound (s : ℝ) (hs : s ∈ Ioi 0) : c2Norm Ω (ambient Ω (G s)) ≤ b s := by
    have hsc := rv_holder_smul hf.2.2 (Real.exp (-μ * s))
    have hsc' : holderNorm Ω η (ambient Ω (Real.exp (-μ * s) • f)) ≤
        Real.exp (-μ * s) * W := by
      simpa only [Real.norm_of_nonneg (Real.exp_pos _).le, W] using hsc.2
    have hh := hheat s hs (Real.exp (-μ * s) • f) hsc.1
    have he : G s = H.op s (Real.exp (-μ * s) • f) := by
      dsimp only [G]
      rw [map_smul]
    rw [← he] at hh
    calc
      _ ≤ _ + ‖H.dt s (Real.exp (-μ * s) • f)‖ :=
        le_add_of_nonneg_right (norm_nonneg _)
      _ ≤ C * (1 + s ^ (-p)) *
          holderNorm Ω η (ambient Ω (Real.exp (-μ * s) • f)) := hh
      _ ≤ C * (1 + s ^ (-p)) * (Real.exp (-μ * s) * W) :=
        mul_le_mul_of_nonneg_left hsc'
          (mul_nonneg hC.le (add_nonneg zero_le_one (Real.rpow_nonneg hs.le _)))
      _ = b s := by dsimp only [b, m]; ring
  have hec : Continuous (fun s : ℝ => Real.exp (-μ * s)) := by fun_prop
  have hc : ContinuousOn G (Ioi 0) :=
    hec.continuousOn.smul
      ((H.spec.continuous f).mono
        (fun _ hs => Set.mem_Ici.mpr (le_of_lt (Set.mem_Ioi.mp hs))))
  obtain ⟨hc1, hc2⟩ := rv_weighted_jet_cont hΩ H μ f
  have he (x : E n) (hx : x ∈ closure Ω) : ambient Ω (resolventValue H μ f) x =
      ∫ s in Ioi (0 : ℝ), ambient Ω (G s) x := by
    let L : KFun Ω →L[ℝ] ℝ :=
      BoundedContinuousFunction.evalCLM ℝ (⟨x, hx⟩ : ↥(closure Ω))
    calc
      _ = L (∫ s in Ioi (0 : ℝ), G s) := ambient_apply _ hx
      _ = ∫ s in Ioi (0 : ℝ), L (G s) :=
        (L.integral_comp_comm (resolvent_integrable H hμ f)).symm
      _ = _ := setIntegral_congr_fun measurableSet_Ioi
        (fun s _ => (ambient_apply (G s) hx).symm)
  have hj := rv_integrated_jets hΩ G b hb hreg hbound hc hc1 hc2 he
  have hnorm := rv_integrated_norm hΩ hv G b hb hb0 hreg hbound he hj
  calc
    _ ≤ 3 * (∫ s in Ioi (0 : ℝ), b s) := hnorm
    _ = (3 * M * C) * W := by
      dsimp only [b]
      rw [integral_mul_const]
      change 3 * (M * (C * W)) = _
      ring
/-- E02: Hölder inputs give the classical elliptic inverse on the closure. -/
theorem resolvent_classical (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ)
    {μ η : ℝ} (hμ : 0 < μ) (hη : 0 < η) (hη1 : η < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : KFun Ω,
      HolderRegular Ω η (ambient Ω f) →
      C2Regular Ω (ambient Ω (resolventValue H μ f)) ∧
      NeumannBC Ω φ (ambient Ω (resolventValue H μ f)) ∧
      c2Norm Ω (ambient Ω (resolventValue H μ f)) ≤
        C * holderNorm Ω η (ambient Ω f) ∧
      ∀ x ∈ closure Ω,
        μ * ambient Ω (resolventValue H μ f) x -
          lapWithin Ω (ambient Ω (resolventValue H μ f)) x = ambient Ω f x := by
  obtain ⟨C, hC, hbound⟩ := rv_classical_bound hn hΩ H hμ hη hη1
  refine ⟨C, hC, ?_⟩
  intro f hf
  obtain ⟨hr, hb, heq⟩ := rv_classical_equation hn hΩ H hμ hη hη1 f hf.2.2
  exact ⟨hr, hb, hbound f hf hr, heq⟩
end
end Chemotaxis.HigherDim.Existence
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
/-- The zero ambient representative commutes with differences. -/
 lemma ms_ambient_sub (f g : KFun Ω) :
    ambient Ω (f - g) = ambient Ω f - ambient Ω g := by
  classical
  funext x
  by_cases hx : x ∈ closure Ω
  · simp [ambient, hx]
  · simp [ambient, hx]
/-- On nonnegative data the scaled source agrees with the ordinary power,
also outside the closure because the positive exponent annihilates zero. -/
 lemma ms_source_ambient (P : Parameters) (f : KFun Ω)
    (hf : ∀ x : ↥(closure Ω), 0 ≤ f x) :
    ambient Ω (P.ν • positivePartPower P.γ P.γ_pos f) =
      fun x => P.ν * ambient Ω f x ^ P.γ := by
  classical
  funext x
  by_cases hx : x ∈ closure Ω
  · rw [ambient_apply (P.ν • positivePartPower P.γ P.γ_pos f) hx]
    change P.ν * (max (ambient Ω f x) 0) ^ P.γ =
      P.ν * ambient Ω f x ^ P.γ
    have h0 : 0 ≤ ambient Ω f x := by
      rw [ambient_apply f hx]
      exact hf ⟨x, hx⟩
    rw [max_eq_left h0]
  · simp [ambient, hx, Real.zero_rpow P.γ_pos.ne']
/-- The finite first-order norm is nonnegative. -/
 lemma ms_c1_nonneg {g : Scalar n} (hg : C1Regular Ω g) :
    0 ≤ c1Norm Ω g := by
  have h : 0 ≤ supNorm Ω g := le_csSup hg.2.1 (by simp [normValues])
  exact h.trans (c1_controls_values hg)
/-- Quarter-Hölder regularity follows linearly from the finite first-order norm. -/
 theorem ms_c1_to_quarter (hΩ : IsSmoothBoundedDomain Ω φ) :
    ∃ I : ℝ, 0 ≤ I ∧ ∀ g : Scalar n, C1Regular Ω g →
      HolderRegular Ω (1 / 4) g ∧ holderNorm Ω (1 / 4) g ≤ I * c1Norm Ω g := by
  obtain ⟨I, hI, h⟩ := c1_to_holder_interpolation hΩ
    (θ := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
  have hI0 : 0 ≤ I := zero_le_one.trans hI
  refine ⟨I, hI0, ?_⟩
  intro g hg
  obtain ⟨hr, hb⟩ := h g hg
  have h0 : 0 ≤ supNorm Ω g := le_csSup hg.2.1 (by simp [normValues])
  have hD := ms_c1_nonneg hg
  have hp := Real.rpow_le_rpow h0 (c1_controls_values hg)
    (by norm_num : 0 ≤ (1 : ℝ) - 1 / 4)
  have he : c1Norm Ω g ^ (1 - (1 / 4 : ℝ)) * c1Norm Ω g ^ (1 / 4 : ℝ) =
      c1Norm Ω g := by
    rw [← Real.rpow_add_of_nonneg hD
      (by norm_num : 0 ≤ (1 : ℝ) - 1 / 4) (by norm_num : 0 ≤ (1 / 4 : ℝ))]
    have he' : (1 : ℝ) - 1 / 4 + 1 / 4 = 1 := by norm_num
    rw [he', Real.rpow_one]
  refine ⟨hr, hb.trans ?_⟩
  calc
    _ ≤ I * (c1Norm Ω g ^ (1 - (1 / 4 : ℝ)) * c1Norm Ω g ^ (1 / 4 : ℝ)) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hp (Real.rpow_nonneg hD _)) hI0
    _ = _ := by rw [he]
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
    C2TimeContinuous Ω (Icc a b) (fun t => signalValue H P (U t)) ∧
      ∀ t ∈ Icc a b, IsSignal Ω φ P (ambient Ω (U t))
        (ambient Ω (signalValue H P (U t))) := by
  have hsub : Icc a b ⊆ Ioo 0 T :=
    fun _ hs => ⟨ha.trans_le hs.1, hs.2.trans_lt hbT⟩
  obtain ⟨δ, M, hδ, hδM, hband⟩ :=
    mild_prefix_band hΩ H P hU (ha.le.trans hab.le) hbT
  have hband' (t : ℝ) (ht : t ∈ Icc a b) :
      ∀ x ∈ closure Ω, ambient Ω (U t) x ∈ Icc (δ / 2) (2 * M) := by
    intro x hx
    rw [ambient_apply (U t) hx]
    have h := hband t ⟨ha.le.trans ht.1, ht.2⟩ ⟨x, hx⟩
    exact ⟨by linarith only [h.1, hδ], by linarith only [h.2, hδ, hδM]⟩
  obtain ⟨B, hB, hfirst⟩ := mild_first_holder hn hΩ H P hU ha hab hbT
  have hUbd (t : ℝ) (ht : t ∈ Icc a b) : c1Norm Ω (ambient Ω (U t)) ≤ B := by
    have h := hfirst t ht
    have hu := c1Holder_controls_c1 h.1
    have hv := c1Holder_controls_c1 h.2.1
    have hv0 := (ms_c1_nonneg hv.1).trans hv.2
    exact hu.2.trans ((le_add_of_nonneg_right hv0).trans h.2.2)
  let G : ℝ → KFun Ω := fun t => P.ν • positivePartPower P.γ P.γ_pos (U t)
  let V : ℝ → KFun Ω := fun t => signalValue H P (U t)
  let p : ℝ → ℝ := fun r => P.ν * r ^ P.γ
  have hG (t : ℝ) (ht : t ∈ Icc a b) :
      ambient Ω (G t) = fun x => p (ambient Ω (U t) x) :=
    ms_source_ambient P (U t) (fun x =>
      (hU.positive t ⟨(hsub ht).1.le, (hsub ht).2⟩ x).le)
  have hp (r : ℝ) (hr : r ∈ Icc (δ / 2) (2 * M)) : ContDiffAt ℝ 2 p r := by
    have hr0 : 0 < r := (half_pos hδ).trans_le hr.1
    have hpow : ContDiffAt ℝ 2 (fun y : ℝ => y ^ P.γ) r :=
      Real.contDiffAt_rpow_const_of_ne hr0.ne'
    exact contDiffAt_const.mul hpow
  have hlr : δ / 2 < 2 * M := by linarith only [hδ, hδM]
  obtain ⟨L, hL, hcomp⟩ :=
    composition_c1_difference hΩ hlr hB hp
  have hcmp (s t : ℝ) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
      C1Regular Ω (ambient Ω (G s)) ∧ C1Regular Ω (ambient Ω (G t)) ∧
      c1Norm Ω (ambient Ω (G s - G t)) ≤ L * c1Norm Ω (ambient Ω (U s - U t)) := by
    have h := hcomp (ambient Ω (U s)) (ambient Ω (U t))
      (hU.c1 s (hsub hs)) (hU.c1 t (hsub ht)) (hUbd s hs) (hUbd t ht)
      (hband' s hs) (hband' t ht)
    refine ⟨?_, ?_, ?_⟩
    · rw [hG s hs]
      exact h.1
    · rw [hG t ht]
      exact h.2.1
    · rw [ms_ambient_sub (G s) (G t), hG s hs, hG t ht, ms_ambient_sub (U s) (U t)]
      exact h.2.2
  obtain ⟨I, hI, hinterp⟩ := ms_c1_to_quarter hΩ
  obtain ⟨R, hR, hres⟩ := resolvent_classical hn hΩ H P.μ_pos
    (η := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
  have hVeq (s : ℝ) : V s = resolventValue H P.μ (G s) :=
    ms_signal_as_resolvent H P (U s)
  have hGholder (s : ℝ) (hs : s ∈ Icc a b) :
      HolderRegular Ω (1 / 4) (ambient Ω (G s)) :=
    (hinterp _ (hcmp s s hs hs).1).1
  have hVreg (s : ℝ) (hs : s ∈ Icc a b) :
      C2Regular Ω (ambient Ω (V s)) := by
    rw [hVeq s]
    exact (hres (G s) (hGholder s hs)).1
  have hdiff (s t : ℝ) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
      C2Regular Ω (ambient Ω (V s - V t)) ∧
      c2Norm Ω (ambient Ω (V s - V t)) ≤
        (R * I * L) * c1Norm Ω (ambient Ω (U s - U t)) := by
    have hh := hcmp s t hs ht
    have hGdiff : C1Regular Ω (ambient Ω (G s - G t)) := by
      apply c1Regular_of_contDiffOn hΩ
      rw [ms_ambient_sub]
      exact hh.1.1.sub hh.2.1.1
    have hi := hinterp _ hGdiff
    have h := hres (G s - G t) hi.1
    have he : V s - V t = resolventValue H P.μ (G s - G t) := by
      rw [hVeq s, hVeq t, ← resolventOperator_apply H P.μ_pos (G s),
        ← resolventOperator_apply H P.μ_pos (G t),
        ← resolventOperator_apply H P.μ_pos (G s - G t)]
      exact (map_sub (resolventOperator H P.μ_pos) (G s) (G t)).symm
    rw [he]
    refine ⟨h.1, ?_⟩
    calc
      _ ≤ R * holderNorm Ω (1 / 4) (ambient Ω (G s - G t)) := h.2.2.1
      _ ≤ R * (I * c1Norm Ω (ambient Ω (G s - G t))) :=
        mul_le_mul_of_nonneg_left hi.2 hR
      _ ≤ R * (I * (L * c1Norm Ω (ambient Ω (U s - U t)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh.2.2 hI) hR
      _ = _ := by ring
  change C2TimeContinuous Ω (Icc a b) V ∧
    ∀ t ∈ Icc a b, IsSignal Ω φ P (ambient Ω (U t)) (ambient Ω (V t))
  refine ⟨⟨hVreg, ?_⟩, ?_⟩
  · intro t ht
    have hlim := (hU.c1_continuous t (hsub ht)).mono_left (nhdsWithin_mono t hsub)
    have hlim' : Tendsto
        (fun s => (R * I * L) * c1Norm Ω (ambient Ω (U s - U t)))
        (𝓝[Icc a b] t) (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul hlim
    apply squeeze_zero' ?_ ?_ hlim'
    · filter_upwards [self_mem_nhdsWithin] with s hs
      have h := c2_controls_c1 hΩ (hdiff s t hs ht).1
      exact (ms_c1_nonneg h.1).trans h.2
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact (hdiff s t hs ht).2
  · intro t ht
    have h := hres (G t) (hGholder t ht)
    rw [hVeq t]
    refine ⟨h.1.1, h.2.1, ?_⟩
    intro x hx
    have he := h.2.2.2 x (subset_closure hx)
    rw [hG t ht, lapWithin_eq_laplacian hΩ h.1 hx] at he
    change P.μ * ambient Ω (resolventValue H P.μ (G t)) x -
      Δ (ambient Ω (resolventValue H P.μ (G t))) x =
        P.ν * ambient Ω (U t) x ^ P.γ at he
    linarith only [he]
