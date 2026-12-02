-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.paD_tsum
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T02:22:17.000687+00:00
-- url     : https://prove2.me/submissions/ee8496ed-50bb-4c55-9b6a-d7721a97baab

import Definitions.hex_8f.hex_2a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_PropAB
import Definitions.hex_cc.hex_04.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_PropAC
import Definitions.hex_de.hex_78.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_RCauchy
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open Classical Complex Metric in
theorem aux_cauchy {ι : Type} [Fintype ι] (G : EuclideanSpace ℂ ι → ℂ) (hG : Differentiable ℂ G)
    (R u : ℝ) (hu : ∀ v, ‖v‖ ≤ R + 1 → ‖G v‖ ≤ u) (y : EuclideanSpace ℂ ι) (hy : ‖y‖ ≤ R) (i : ι) :
    ‖fderiv ℂ G y (EuclideanSpace.single i (1:ℂ))‖ ≤ u := by
  set φ : ℂ → ℂ := fun t => G (y + t • EuclideanSpace.single i (1:ℂ)) with hφ
  have hφd : Differentiable ℂ φ := hG.comp ((differentiable_const y).add (differentiable_id.smul_const _))
  have hderiv : deriv φ 0 = fderiv ℂ G y (EuclideanSpace.single i (1:ℂ)) := by
    have h1 : HasDerivAt (fun t : ℂ => y + t • EuclideanSpace.single i (1:ℂ)) (EuclideanSpace.single i (1:ℂ)) 0 := by
      simpa using ((hasDerivAt_id (0:ℂ)).smul_const (EuclideanSpace.single i (1:ℂ))).const_add y
    have h2 : HasFDerivAt G (fderiv ℂ G y) (y + (0:ℂ) • EuclideanSpace.single i (1:ℂ)) := by
      simpa using (hG y).hasFDerivAt
    exact (h2.comp_hasDerivAt (0:ℂ) h1).deriv
  have hbd : ‖deriv φ 0‖ ≤ u / 1 := by
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le one_pos hφd.diffContOnCl ?_
    intro t ht
    apply hu
    have h1 : ‖t‖ = 1 := by simpa using ht
    calc ‖y + t • EuclideanSpace.single i (1:ℂ)‖ ≤ ‖y‖ + ‖t • EuclideanSpace.single i (1:ℂ)‖ := norm_add_le _ _
      _ ≤ R + 1 := by
        rw [norm_smul, EuclideanSpace.norm_single]
        simp [h1, hy]
  rw [hderiv] at hbd
  simpa using hbd

open Classical in
theorem aux_fderiv_norm {ι : Type} [Fintype ι] (G : EuclideanSpace ℂ ι → ℂ) (hG : Differentiable ℂ G)
    (R u : ℝ) (hu : ∀ v, ‖v‖ ≤ R + 1 → ‖G v‖ ≤ u) (y : EuclideanSpace ℂ ι) (hy : ‖y‖ ≤ R) :
    ‖fderiv ℂ G y‖ ≤ Fintype.card ι * u := by
  have hR : 0 ≤ R := le_trans (norm_nonneg _) hy
  have hu0 : 0 ≤ u := le_trans (norm_nonneg _) (hu 0 (by simpa using by linarith))
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun v => ?_)
  have hv : v = ∑ i, v i • EuclideanSpace.single i (1:ℂ) := by
    have := (EuclideanSpace.basisFun ι ℂ).sum_repr v
    simpa [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using this.symm
  calc ‖fderiv ℂ G y v‖ = ‖fderiv ℂ G y (∑ i, v i • EuclideanSpace.single i (1:ℂ))‖ := by rw [← hv]
    _ = ‖∑ i, v i • fderiv ℂ G y (EuclideanSpace.single i (1:ℂ))‖ := by simp [map_sum, map_smul]
    _ ≤ ∑ i, ‖v i • fderiv ℂ G y (EuclideanSpace.single i (1:ℂ))‖ := norm_sum_le _ _
    _ ≤ ∑ i : ι, ‖v‖ * u := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        rw [norm_smul]
        exact mul_le_mul (PiLp.norm_apply_le v i) (aux_cauchy G hG R u hu y hy i) (norm_nonneg _) (norm_nonneg _)
    _ = Fintype.card ι * u * ‖v‖ := by simp [Finset.sum_const]; ring

open Classical in
theorem aux_tsum {ι : Type} [Fintype ι] {κ : Type} (G : κ → EuclideanSpace ℂ ι → ℂ)
    (hG : ∀ k, Differentiable ℂ (G k))
    (hb : ∀ R : ℝ, ∃ u : κ → ℝ, Summable u ∧ ∀ k v, ‖v‖ ≤ R → ‖G k v‖ ≤ u k)
    (x : EuclideanSpace ℂ ι) :
    Summable (fun k => fderiv ℂ (G k) x) ∧
      HasFDerivAt (fun y => ∑' k, G k y) (∑' k, fderiv ℂ (G k) x) x := by
  set R' : ℝ := ‖x‖ + 1 with hR'
  obtain ⟨u, hus, hu⟩ := hb (R' + 1)
  have hR0 : 0 < R' := by positivity
  have hbound : ∀ k y, ‖y‖ ≤ R' → ‖fderiv ℂ (G k) y‖ ≤ Fintype.card ι * u k :=
    fun k y hy => aux_fderiv_norm (G k) (hG k) R' (u k) (fun v hv => hu k v hv) y hy
  have hxs : x ∈ Metric.ball (0 : EuclideanSpace ℂ ι) R' := by
    rw [mem_ball_zero_iff]; simp [hR']
  have hsum : Summable (fun k => (Fintype.card ι : ℝ) * u k) := hus.mul_left _
  refine ⟨?_, ?_⟩
  · exact Summable.of_norm_bounded hsum (fun k => hbound k x (by simp [hR']))
  · exact hasFDerivAt_tsum_of_isPreconnected hsum Metric.isOpen_ball (convex_ball (0 : EuclideanSpace ℂ ι) R').isPreconnected
      (fun k y _ => (hG k y).hasFDerivAt)
      (fun k y hy => hbound k y (le_of_lt (mem_ball_zero_iff.mp hy)))
      (Metric.mem_ball_self hR0)
      (Summable.of_norm_bounded hus (fun k => hu k 0 (by simp; linarith)))
      hxs

open Classical in
theorem aux_fam {ι : Type} [Fintype ι] {κ : Type} (G : κ → EuclideanSpace ℂ ι → ℂ)
    (hG : ∀ k, ContDiff ℂ (⊤ : ℕ∞) (G k))
    (hb : ∀ R : ℝ, ∃ u : κ → ℝ, Summable u ∧ ∀ k v, ‖v‖ ≤ R → ‖G k v‖ ≤ u k)
    (y : EuclideanSpace ℂ ι) :
    (∀ k, ContDiff ℂ (⊤ : ℕ∞) (fun x => fderiv ℂ (G k) x y)) ∧
    (∀ R : ℝ, ∃ u : κ → ℝ, Summable u ∧ ∀ k v, ‖v‖ ≤ R → ‖fderiv ℂ (G k) v y‖ ≤ u k) ∧
    (∀ x, fderiv ℂ (fun z => ∑' k, G k z) x y = ∑' k, fderiv ℂ (G k) x y) := by
  have hGd : ∀ k, Differentiable ℂ (G k) := fun k => (hG k).differentiable (by simp)
  refine ⟨fun k => ?_, fun R => ?_, fun x => ?_⟩
  · exact ((hG k).fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
  · obtain ⟨u, hus, hu⟩ := hb (R + 1)
    refine ⟨fun k => (Fintype.card ι * u k) * ‖y‖, (hus.mul_left _).mul_right _, fun k x hx => ?_⟩
    calc ‖fderiv ℂ (G k) x y‖ ≤ ‖fderiv ℂ (G k) x‖ * ‖y‖ := (fderiv ℂ (G k) x).le_opNorm y
      _ ≤ (Fintype.card ι * u k) * ‖y‖ :=
        mul_le_mul_of_nonneg_right (aux_fderiv_norm (G k) (hGd k) R (u k) (fun v hv => hu k v hv) x hx) (norm_nonneg _)
  · obtain ⟨hs, hh⟩ := aux_tsum G hGd hb x
    rw [hh.fderiv]
    exact ((ContinuousLinearMap.apply ℂ ℂ y).map_tsum hs)

open Classical in
theorem aux_smooth {ι : Type} [Fintype ι] (n : ℕ) : ∀ {κ : Type} (G : κ → EuclideanSpace ℂ ι → ℂ),
    (∀ k, ContDiff ℂ (⊤ : ℕ∞) (G k)) →
    (∀ R : ℝ, ∃ u : κ → ℝ, Summable u ∧ ∀ k v, ‖v‖ ≤ R → ‖G k v‖ ≤ u k) →
    ContDiff ℂ n (fun y => ∑' k, G k y) := by
  induction n with
  | zero =>
    intro κ G hG hb
    have hd : Differentiable ℂ (fun y => ∑' k, G k y) := fun x =>
      (aux_tsum G (fun k => (hG k).differentiable (by simp)) hb x).2.differentiableAt
    simpa using ((contDiff_zero (𝕜 := ℂ)).mpr hd.continuous)
  | succ n ih =>
    intro κ G hG hb
    have hd : Differentiable ℂ (fun y => ∑' k, G k y) := fun x =>
      (aux_tsum G (fun k => (hG k).differentiable (by simp)) hb x).2.differentiableAt
    rw [Nat.cast_succ]
    refine (contDiff_succ_iff_fderiv_apply).mpr ⟨hd, fun h => by simp at h, fun y => ?_⟩
    obtain ⟨h1, h2, h3⟩ := aux_fam G hG hb y
    have heq : (fun x => fderiv ℂ (fun y => ∑' k, G k y) x y) = fun x => ∑' k, fderiv ℂ (G k) x y := by
      funext x; exact h3 x
    rw [heq]
    exact ih (fun k x => fderiv ℂ (G k) x y) h1 h2

open Classical in
theorem aux_succ {ι : Type} [Fintype ι] {F : EuclideanSpace ℂ ι → ℂ} (hF : ContDiff ℂ (⊤ : ℕ∞) F) (n : ℕ)
    (mm : Fin (n + 1) → EuclideanSpace ℂ ι) (x : EuclideanSpace ℂ ι) :
    iteratedFDeriv ℂ (n + 1) F x mm =
      iteratedFDeriv ℂ n (fun y => fderiv ℂ F y (mm (Fin.last n))) x (Fin.init mm) := by
  rw [iteratedFDeriv_succ_apply_right]
  have hc : ContDiffAt ℂ (n : WithTop ℕ∞) (fderiv ℂ F) x :=
    ((hF.fderiv_right (m := (n : WithTop ℕ∞)) (by
      have : ((n : ℕ) : WithTop ℕ∞) + 1 ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
        exact_mod_cast (by simp : ((n + 1 : ℕ) : ℕ∞) ≤ ⊤)
      exact this)).contDiffAt)
  have := ContinuousLinearMap.iteratedFDeriv_comp_left (i := n) (ContinuousLinearMap.apply ℂ ℂ (mm (Fin.last n))) hc le_rfl
  have h3 : (fun y => fderiv ℂ F y (mm (Fin.last n))) =
      (ContinuousLinearMap.apply ℂ ℂ (mm (Fin.last n))) ∘ fderiv ℂ F := rfl
  rw [h3, this]
  rfl

open Classical in
theorem aux_iter {ι : Type} [Fintype ι] (n : ℕ) : ∀ {κ : Type} (G : κ → EuclideanSpace ℂ ι → ℂ),
    (∀ k, ContDiff ℂ (⊤ : ℕ∞) (G k)) →
    (∀ R : ℝ, ∃ u : κ → ℝ, Summable u ∧ ∀ k v, ‖v‖ ≤ R → ‖G k v‖ ≤ u k) →
    ∀ (m : Fin n → ι) (x : EuclideanSpace ℂ ι),
      HasSum (fun k => iteratedFDeriv ℂ n (G k) x (fun i => EuclideanSpace.single (m i) 1))
        (iteratedFDeriv ℂ n (fun y => ∑' k, G k y) x (fun i => EuclideanSpace.single (m i) 1)) := by
  induction n with
  | zero =>
    intro κ G hG hb m x
    obtain ⟨u, hus, hu⟩ := hb ‖x‖
    have hs : Summable (fun k => G k x) := Summable.of_norm_bounded hus (fun k => hu k x le_rfl)
    simpa [iteratedFDeriv_zero_apply] using hs.hasSum
  | succ n ih =>
    intro κ G hG hb m x
    have hS : ContDiff ℂ (⊤ : ℕ∞) (fun y => ∑' k, G k y) := by
      have := contDiff_infty.mpr (fun n : ℕ => aux_smooth n G hG hb)
      simpa using this
    set mm : Fin (n + 1) → EuclideanSpace ℂ ι := fun i => EuclideanSpace.single (m i) 1 with hmm
    set v : EuclideanSpace ℂ ι := mm (Fin.last n) with hv
    obtain ⟨h1, h2, h3⟩ := aux_fam G hG hb v
    have hih := ih (fun k x => fderiv ℂ (G k) x v) h1 h2 (fun i => m (Fin.castSucc i)) x
    have hL : ∀ k, iteratedFDeriv ℂ (n + 1) (G k) x mm =
        iteratedFDeriv ℂ n (fun y => fderiv ℂ (G k) y v) x (fun i => EuclideanSpace.single (m (Fin.castSucc i)) 1) :=
      fun k => aux_succ (hG k) n mm x
    have hR : iteratedFDeriv ℂ (n + 1) (fun y => ∑' k, G k y) x mm =
        iteratedFDeriv ℂ n (fun y => ∑' k, fderiv ℂ (G k) y v) x (fun i => EuclideanSpace.single (m (Fin.castSucc i)) 1) := by
      rw [aux_succ hS n mm x]
      have : (fun y => fderiv ℂ (fun y => ∑' k, G k y) y v) = fun y => ∑' k, fderiv ℂ (G k) y v := by
        funext y; exact h3 y
      rw [show (fun y => fderiv ℂ (fun y => ∑' k, G k y) y (mm (Fin.last n))) = fun y => ∑' k, fderiv ℂ (G k) y v from this]
      rfl
    rw [hR]
    simp only [hL]
    exact hih
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open MeasureTheory Complex Metric
noncomputable section
variable {ι : Type} [Fintype ι]
open Classical
theorem _root_.solution {κ : Type} (G : κ → EuclideanSpace ℂ ι → ℂ) (hG : ∀ k, ContDiff ℂ (⊤ : ℕ∞) (G k))
    (hb : ∀ R : ℝ, ∃ u : κ → ℝ, Summable u ∧ ∀ k v, ‖v‖ ≤ R → ‖G k v‖ ≤ u k) :
    Differentiable ℂ (fun v => ∑' k, G k v) ∧
      ∀ α : ι →₀ ℕ, HasSum (fun k => paD α (G k)) (paD α (fun v => ∑' k, G k v))  := by
  refine ⟨fun v => (aux_tsum G (fun k => (hG k).differentiable (by simp)) hb v).2.differentiableAt, fun α => ?_⟩
  have key : ∀ H : EuclideanSpace ℂ ι → ℂ, paD α H =
      iteratedFDeriv ℂ (Multiset.card (Finsupp.toMultiset α)) H 0
        (fun k => EuclideanSpace.single ((Finsupp.toMultiset α).toList.get (k.cast (Multiset.length_toList _).symm)) 1) := by
    intro H
    simp [paD, polyDeriv, MvPolynomial.support_monomial, MvPolynomial.coeff_monomial]
  simp only [key]
  exact aux_iter (Multiset.card (Finsupp.toMultiset α)) G hG hb
    (fun k => (Finsupp.toMultiset α).toList.get (k.cast (Multiset.length_toList _).symm)) 0

