-- Prove2me | solution 1 for FiniteEnergyPlane.exists_isGraphChart_lift_of_normalFrame
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-19T07:57:06.70742+00:00
-- url     : https://prove2.me/submissions/ed990de4-4673-4829-952c-c2883cf7d280

import Definitions.hex_be.hex_c3.Def_FiniteEnergyPlane_GraphChart
import Theorems.hex_e6.hex_f3.Thm_FiniteEnergyPlane_exists_contDiffOn_compl_eqOn_closedBall_diff
import Theorems.hex_1e.hex_62.Thm_FiniteEnergyPlane_exists_contDiff_comp_ccwLoop_eq
import Theorems.hex_67.hex_93.Thm_FiniteEnergyPlane_exists_symplCoord_model_of_expDecay
import Theorems.hex_e1.hex_3f.Thm_FiniteEnergyPlane_ReebOrbit_contDiff_x
import Mathlib



namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff Real Manifold

namespace TUBC

lemma scale_pos (H : V 1 → ℝ) (y : V 1) : 0 < scaleToS H y := by
  unfold scaleToS; split_ifs with h
  · exact (Classical.choose_spec h).1
  · exact one_pos

lemma exp_smul_proj (H : V 1 → ℝ) (y : V 1) : Real.exp (2 * aCoord H y) • proj H y = y := by
  have hr := scale_pos H y
  simp only [aCoord, proj]
  rw [show 2 * (-Real.log (scaleToS H y) / 2) = -Real.log (scaleToS H y) by ring,
    Real.exp_neg, Real.exp_log hr, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]

lemma exists_common_radius (Γ : Finset ℂ) (P : ℂ → ℝ → Prop)
    (hmono : ∀ w r r', 0 < r' → r' ≤ r → P w r → P w r') (h : ∀ w ∈ Γ, ∃ r > 0, P w r) :
    ∃ r > 0, ∀ w ∈ Γ, P w r := by
  classical
  induction Γ using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a s ha ih =>
    obtain ⟨r, hr, hrP⟩ := ih fun w hw => h w (Finset.mem_insert_of_mem hw)
    obtain ⟨r', hr', hrP'⟩ := h a (Finset.mem_insert_self _ _)
    refine ⟨min r r', lt_min hr hr', fun w hw => ?_⟩
    rcases Finset.mem_insert.1 hw with rfl | hw
    · exact hmono _ _ _ (lt_min hr hr') (min_le_right _ _) hrP'
    · exact hmono _ _ _ (lt_min hr hr') (min_le_left _ _) (hrP w hw)

lemma norm_cylEndAt_sub (w : ℂ) (s t : ℝ) :
    ‖cylEndAt w s t - w‖ = Real.exp (-(2 * π * s)) := by
  simp only [cylEndAt, cwLoop, add_sub_cancel_left, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  rw [show (-(2 * π * t : ℝ) : ℂ) * Complex.I = ((-(2 * π * t) : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]

lemma exists_cylEndAt_eq {w z : ℂ} (h : 0 < ‖z - w‖) :
    ∃ t : ℝ, cylEndAt w (-Real.log ‖z - w‖ / (2 * π)) t = z := by
  refine ⟨-Complex.arg (z - w) / (2 * π), ?_⟩
  have hpi : (2 * π) ≠ 0 := by positivity
  simp only [cylEndAt, cwLoop]
  rw [show -(2 * π * (-Real.log ‖z - w‖ / (2 * π))) = Real.log ‖z - w‖ by field_simp,
    Real.exp_log h, show (2 * π * (-Complex.arg (z - w) / (2 * π)) : ℝ) = -Complex.arg (z - w) by
      field_simp]
  rw [show (-((-Complex.arg (z - w) : ℝ) : ℂ)) * Complex.I = (Complex.arg (z - w) : ℂ) * Complex.I
    by push_cast; ring, Complex.norm_mul_exp_arg_mul_I]
  ring

lemma contDiff_cylMap (w : ℂ) :
    ContDiff ℝ ∞ (fun q : ℝ × ℝ × ℂ => (cylEndAt w q.1 q.2.1, q.2.2)) := by
  have hr : ContDiff ℝ ∞ (fun x : ℝ => (x : ℂ)) := Complex.ofRealCLM.contDiff
  unfold cylEndAt cwLoop
  fun_prop

lemma ccw_props : (∀ t, ‖ccwLoop 1 t‖ = 1) := fun t => by
  rw [ccwLoop, Complex.ofReal_one, one_mul, Complex.norm_exp_ofReal_mul_I]

/-- Uniform width for a loop in an open disk. -/
lemma exists_width (c v : ℝ → ℂ) (hc : Continuous c) (hv : Continuous v)
    (hcp : Function.Periodic c 1) (hvp : Function.Periodic v 1) (ρ : ℝ)
    (hcρ : ∀ t, c t ∈ ball (0 : ℂ) ρ) :
    ∃ δ > 0, ∀ t b : ℝ, |b| < δ → c t + (b : ℂ) * v t ∈ ball (0 : ℂ) ρ := by
  have hO : IsOpen {q : ℝ × ℝ | c q.1 + (q.2 : ℂ) * v q.1 ∈ ball (0 : ℂ) ρ} :=
    isOpen_ball.preimage ((hc.comp continuous_fst).add
      ((Complex.continuous_ofReal.comp continuous_snd).mul (hv.comp continuous_fst)))
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_Icc.prod isCompact_singleton :
    IsCompact (Icc (0 : ℝ) 1 ×ˢ ({0} : Set ℝ))).exists_thickening_subset_open hO (by
      rintro ⟨t, b⟩ ⟨-, hb⟩
      rw [show b = 0 from hb]; simpa using hcρ t)
  refine ⟨δ, hδ, fun t b hb => ?_⟩
  have hp : Function.Periodic (fun t => c t + (b : ℂ) * v t) 1 := fun t => by
    simp only [hcp t, hvp t]
  obtain ⟨y, hy, hyt⟩ := hp.exists_mem_Ico₀ one_pos t
  rw [show c t + (b : ℂ) * v t = c y + (b : ℂ) * v y from hyt]
  have hmem : ((y, b) : ℝ × ℝ) ∈ thickening δ (Icc (0 : ℝ) 1 ×ˢ ({0} : Set ℝ)) := by
    refine mem_thickening_iff.2 ⟨(y, 0), ⟨Ico_subset_Icc_self hy, rfl⟩, ?_⟩
    rw [Prod.dist_eq]
    simp only [dist_self, Real.dist_eq, sub_zero]
    exact max_lt hδ hb
  exact hsub hmem

lemma hasFDerivAt_comp_fst {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : ℂ → X}
    {z : ℂ} (h : DifferentiableAt ℝ f z) : HasFDerivAt (fun q : ℂ × ℂ => f q.1)
      ((fderiv ℝ f z).comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) (z, 0) :=
  HasFDerivAt.comp (g := f) (f := Prod.fst) ((z, 0) : ℂ × ℂ) h.hasFDerivAt hasFDerivAt_fst

/-- The second-order remainder of `e` along the field `v`. -/
noncomputable def Q (e : ℂ → V 1) (C v : ℂ → ℂ) (q : ℂ × ℂ) : V 1 :=
  e (C q.1 + q.2.re • v q.1) - e (C q.1) - q.2.re • fderiv ℝ e (C q.1) (v q.1)

lemma contDiff_Q {e : ℂ → V 1} {C v : ℂ → ℂ} (he : ContDiff ℝ ∞ e) (hC : ContDiff ℝ ∞ C)
    (hv : ContDiff ℝ ∞ v) : ContDiff ℝ ∞ (Q e C v) := by
  have h1 : ContDiff ℝ ∞ fun q : ℂ × ℂ => q.2.re := Complex.reCLM.contDiff.comp contDiff_snd
  have hC' : ContDiff ℝ ∞ fun q : ℂ × ℂ => C q.1 := hC.comp contDiff_fst
  have hv' : ContDiff ℝ ∞ fun q : ℂ × ℂ => v q.1 := hv.comp contDiff_fst
  exact ((he.comp (hC'.add (h1.smul hv'))).sub (he.comp hC')).sub
    (h1.smul ((((he.fderiv_right (m := ∞) (by simp)).comp hC')).clm_apply hv'))

lemma hasFDerivAt_Q {e : ℂ → V 1} {C v : ℂ → ℂ} (he : ContDiff ℝ ∞ e) (hC : ContDiff ℝ ∞ C)
    (hv : ContDiff ℝ ∞ v) (z : ℂ) : HasFDerivAt (Q e C v) (0 : ℂ × ℂ →L[ℝ] V 1) (z, 0) := by
  have h1 : HasFDerivAt (fun q : ℂ × ℂ => q.2.re)
      (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)) (z, 0) :=
    Complex.reCLM.hasFDerivAt.comp _ hasFDerivAt_snd
  have hC' : HasFDerivAt (fun q : ℂ × ℂ => C q.1)
      ((fderiv ℝ C z).comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) (z, 0) :=
    hasFDerivAt_comp_fst (hC.differentiable (by simp) z)
  have hv' : HasFDerivAt (fun q : ℂ × ℂ => v q.1)
      ((fderiv ℝ v z).comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) (z, 0) :=
    hasFDerivAt_comp_fst (hv.differentiable (by simp) z)
  have hin := hC'.add (h1.smul hv')
  have he1 : HasFDerivAt e (fderiv ℝ e (C z)) (C z) := (he.differentiable (by simp) _).hasFDerivAt
  have he1' : HasFDerivAt e (fderiv ℝ e (C z)) (C z + (0 : ℂ).re • v z) := by simpa using he1
  have e1 := he1'.comp ((z, 0) : ℂ × ℂ) hin
  have e2 := he1.comp ((z, 0) : ℂ × ℂ) hC'
  have hG : ContDiff ℝ ∞ fun y => fderiv ℝ e (C y) (v y) :=
    ((he.fderiv_right (m := ∞) (by simp)).comp hC).clm_apply hv
  have e3 := h1.smul (hasFDerivAt_comp_fst (hG.differentiable (by simp) z))
  have hh : HasFDerivAt (Q e C v) _ (z, 0) := (e1.sub e2).sub e3
  refine hh.congr_fderiv ?_
  ext q i
  · simp
  · simp
    rw [← Complex.real_smul, map_smul]; simp

end TUBC

open TUBC

theorem exists_isGraphChart_lift_of_normalFrame_aux (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (e : ℂ → V 1) (he : ContDiff ℝ ∞ e) (ρ : ℝ) (Γ₀ : Finset ℂ) (hΓ₀ : (Γ₀ : Set ℂ) ⊆ ball 0 1)
    (u₀ : ℂ → V 1) (hu₀ : ContDiffOn ℝ ∞ u₀ (closedBall 0 1 \ (Γ₀ : Set ℂ)))
    (hu0 : ∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ), u₀ z ≠ 0)
    (N : ℂ → ℂ →L[ℝ] V 1) (hN : ContDiffOn ℝ ∞ N (closedBall 0 1 \ (Γ₀ : Set ℂ)))
    (hNinj : ∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ), ∀ a b : ℂ,
      fderivWithin ℝ u₀ (closedBall 0 1) z a + N z b = 0 → a = 0 ∧ b = 0)
    (c v : ℝ → ℂ) (hc : ContDiff ℝ ∞ c) (hv : ContDiff ℝ ∞ v) (hcp : Function.Periodic c 1)
    (hvp : Function.Periodic v 1)
    (hcv : ∀ t : ℝ, c t ∈ ball (0 : ℂ) ρ ∧ u₀ (ccwLoop 1 t) = e (c t) ∧
      N (ccwLoop 1 t) 1 = fderiv ℝ e (c t) (v t))
    (hend : ∀ w ∈ Γ₀, ∃ (Q : ReebOrbit H) (d c₁ b : ℝ) (M : ℝ → ℂ →L[ℝ] V 1), 0 < b ∧
      ExpDecayCInfty (fun p : ℝ × ℝ => endA H u₀ (cylEndAt w) p + Q.T * p.1 - d) b ∧
      ExpDecayCInfty (fun p : ℝ × ℝ => endW H u₀ (cylEndAt w) p - Q.x (-(Q.T * p.2) + c₁)) b ∧
      ContDiff ℝ ∞ M ∧ Function.Periodic M 1 ∧
      ExpDecayCInfty (fun p : ℝ × ℝ =>
        Real.exp (-(2 * (d - Q.T * p.1))) • N (cylEndAt w p.1 p.2) - M p.2) b ∧
      ∀ (t p q : ℝ) (β : ℂ), p • Q.x (-(Q.T * t) + c₁) + q • reeb H (Q.x (-(Q.T * t) + c₁)) +
        M t β = 0 → p = 0 ∧ q = 0 ∧ β = 0) :
    ∃ (c : ℝ) (Φ : ℂ × ℂ → V 1), IsGraphChart H e ρ Γ₀ u₀ c Φ ∧
      ∃ g : ℝ × ℝ → ℂ, Continuous g ∧ ∀ t b : ℝ, |b| < c →
      g (t, b) ∈ ball (0 : ℂ) ρ ∧ Φ (ccwLoop 1 t, (b : ℂ)) = e (g (t, b)) := by
  classical
  set D : Set ℂ := closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ) with hD
  have hΓo : IsOpen (Γ₀ : Set ℂ)ᶜ := Γ₀.finite_toSet.isClosed.isOpen_compl
  have hccD : ∀ t, ccwLoop 1 t ∈ D := fun t =>
    ⟨by rw [mem_closedBall_zero_iff, ccw_props], fun h => by
      have := hΓ₀ h; rw [mem_ball_zero_iff, ccw_props] at this; exact lt_irrefl _ this⟩
  -- extensions past the circle
  obtain ⟨U, hU, hUe⟩ := exists_contDiffOn_compl_eqOn_closedBall_diff Γ₀ hΓ₀
    (fun z => (u₀ z, N z)) (hu₀.prodMk hN)
  set u : ℂ → V 1 := fun z => (U z).1 with hudef
  set N' : ℂ → ℂ →L[ℝ] V 1 := fun z => (U z).2 with hN'def
  have hus : ContDiffOn ℝ ∞ u (Γ₀ : Set ℂ)ᶜ := hU.fst
  have hN's : ContDiffOn ℝ ∞ N' (Γ₀ : Set ℂ)ᶜ := hU.snd
  have hue : ∀ z ∈ D, u z = u₀ z := fun z hz => congrArg Prod.fst (hUe hz)
  have hN'e : ∀ z ∈ D, N' z = N z := fun z hz => congrArg Prod.snd (hUe hz)
  obtain ⟨C, hC, hCe⟩ := exists_contDiff_comp_ccwLoop_eq c hc hcp
  obtain ⟨v', hv', hv'e⟩ := exists_contDiff_comp_ccwLoop_eq v hv hvp
  -- the cutoff
  have hΓc : IsCompact (Γ₀ : Set ℂ) := Γ₀.finite_toSet.isCompact
  obtain ⟨η, hη, hηs⟩ := hΓc.exists_cthickening_subset_open isOpen_ball hΓ₀
  obtain ⟨χ, hχ1, hχ0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := (⊤ : ℕ∞))
    𝓘(ℝ, ℂ) hΓc.isClosed (t := cthickening η (Γ₀ : Set ℂ))
    ((self_subset_thickening hη _).trans
      (interior_maximal (thickening_subset_cthickening _ _) isOpen_thickening))
  have hχ : ContDiff ℝ ∞ χ := χ.contMDiff.contDiff
  have hχc : ∀ t, χ (ccwLoop 1 t) = 0 := fun t => hχ0 _ fun h => by
    have := hηs h; rw [mem_ball_zero_iff, ccw_props] at this; exact lt_irrefl _ this
  -- the chart
  set Φ : ℂ × ℂ → V 1 := fun q => u q.1 + N' q.1 q.2 + (1 - χ q.1) • Q e C v' q with hΦ
  have hWo : IsOpen ((Γ₀ : Set ℂ)ᶜ ×ˢ (univ : Set ℂ)) := hΓo.prod isOpen_univ
  have hΦs : ContDiffOn ℝ ∞ Φ ((Γ₀ : Set ℂ)ᶜ ×ˢ (univ : Set ℂ)) := by
    have hm : MapsTo Prod.fst ((Γ₀ : Set ℂ)ᶜ ×ˢ (univ : Set ℂ)) (Γ₀ : Set ℂ)ᶜ := fun q hq => hq.1
    exact ((hus.comp contDiff_fst.contDiffOn hm).add
      ((hN's.comp contDiff_fst.contDiffOn hm).clm_apply contDiff_snd.contDiffOn)).add
      ((contDiff_const.sub (hχ.comp contDiff_fst)).smul (contDiff_Q he hC hv')).contDiffOn
  have hΦ0 : ∀ z, Φ (z, 0) = u z := fun z => by simp [hΦ, Q]
  have hΦD : ∀ z ∈ (Γ₀ : Set ℂ)ᶜ, ∀ a b : ℂ,
      fderiv ℝ Φ (z, 0) (a, b) = fderiv ℝ u z a + N' z b := by
    intro z hz a b
    have h1 : HasFDerivAt (fun q : ℂ × ℂ => u q.1) _ (z, (0 : ℂ)) :=
      hasFDerivAt_comp_fst ((hus.contDiffAt (hΓo.mem_nhds hz)).differentiableAt (by simp))
    have h2 : HasFDerivAt (fun q : ℂ × ℂ => N' q.1) _ (z, (0 : ℂ)) :=
      hasFDerivAt_comp_fst ((hN's.contDiffAt (hΓo.mem_nhds hz)).differentiableAt (by simp))
    have h3 : HasFDerivAt (fun q : ℂ × ℂ => 1 - χ q.1) _ (z, (0 : ℂ)) :=
      (hasFDerivAt_comp_fst (f := fun z => χ z) (hχ.differentiable (by simp) z)).const_sub 1
    have h := (h1.add (h2.clm_apply hasFDerivAt_snd)).add (h3.smul (hasFDerivAt_Q he hC hv' z))
    have hQ0 : Q e C v' (z, 0) = 0 := by simp [Q]
    rw [show fderiv ℝ Φ (z, 0) = _ from h.fderiv]
    simp [hQ0]
  -- the good set
  set O : Set (ℂ × ℂ) := {q | q ∈ ((Γ₀ : Set ℂ)ᶜ ×ˢ (univ : Set ℂ)) ∧
    (Φ q, fderiv ℝ Φ q) ∈ {y : V 1 | y ≠ 0} ×ˢ {L : ℂ × ℂ →L[ℝ] V 1 | Function.Injective L}}
    with hO
  have hOo : IsOpen O :=
    (hΦs.continuousOn.prodMk (hΦs.continuousOn_fderiv_of_isOpen hWo (by simp))).isOpen_inter_preimage
      hWo (isOpen_ne.prod ContinuousLinearMap.isOpen_injective)
  have hsU : UniqueDiffOn ℝ (closedBall (0 : ℂ) 1) :=
    uniqueDiffOn_convex (convex_closedBall (0 : ℂ) 1) (by
      rw [interior_closedBall _ one_ne_zero]; exact ⟨0, by simp⟩)
  have hbase : ∀ z ∈ D, (z, (0 : ℂ)) ∈ O := by
    intro z hz
    refine ⟨⟨hz.2, trivial⟩, ?_, ?_⟩
    · show Φ (z, 0) ≠ 0
      rw [hΦ0, hue z hz]; exact hu0 z hz
    · refine (injective_iff_map_eq_zero _).2 ?_
      rintro ⟨a, b⟩ hab
      have hd : fderivWithin ℝ u₀ (closedBall 0 1) z = fderiv ℝ u z := by
        have hev : u₀ =ᶠ[𝓝[closedBall 0 1] z] u := by
          filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hΓo.mem_nhds hz.2)]
            with y h1 h2 using (hue y ⟨h1, h2⟩).symm
        rw [hev.fderivWithin_eq (hue z hz).symm]
        exact ((hus.contDiffAt (hΓo.mem_nhds hz.2)).differentiableAt (by simp)).fderivWithin
          (hsU z hz.1)
      have h1 : fderiv ℝ Φ (z, 0) (a, b) = 0 := hab
      rw [hΦD z hz.2, ← hd, hN'e z hz] at h1
      obtain ⟨rfl, rfl⟩ := hNinj z hz a b h1
      rfl
  -- the ends
  have hends : ∀ w ∈ Γ₀, ∃ c₀ > 0, (∃ r > 0, ∀ z : ℂ, 0 < ‖z - w‖ → ‖z - w‖ < r →
        ∀ β : ℂ, ‖β‖ < c₀ → (z, β) ∈ O) ∧
      ∃ (T : ℝ) (Ψ₀ : ℝ × ℂ → ℝ × V 1), 0 < T ∧ ContDiff ℝ ∞ Ψ₀ ∧
      (∀ t : ℝ, ∀ b : ℂ, Ψ₀ (t + 1, b) = Ψ₀ (t, b)) ∧
      (∀ t : ℝ, ∀ b ∈ closedBall (0 : ℂ) c₀,
        Function.Injective (fderiv ℝ (fun q : ℝ × ℝ × ℂ =>
          ((-(T * q.1), (0 : V 1)) + Ψ₀ (q.2.1, q.2.2) : ℝ × V 1)) (0, t, b))) ∧
      ∀ k : ℕ, ∀ ε > (0 : ℝ), ∃ S : ℝ, ∀ s ≥ S, ∀ t : ℝ, ∀ b ∈ ball (0 : ℂ) c₀,
        ‖iteratedFDeriv ℝ k (fun q : ℝ × ℝ × ℂ =>
          symplCoord H (Φ (cylEndAt w q.1 q.2.1, q.2.2)) -
            (((-(T * q.1), (0 : V 1)) + Ψ₀ (q.2.1, q.2.2) : ℝ × V 1))) (s, t, b)‖ < ε := by
    intro w hw
    obtain ⟨P, d, c₁, b, M, hb, hA, hW, hMs, hMp, hL, hind⟩ := hend w hw
    set x : ℝ → V 1 := fun t => P.x (-(P.T * t) + c₁) with hx
    have hPs : ContDiff ℝ ∞ P.x := ReebOrbit.contDiff_x H hH P
    have hxs : ContDiff ℝ ∞ x := hPs.comp (by fun_prop)
    have hxp : Function.Periodic x 1 := fun t => by
      simp only [hx]
      rw [← P.periodic (-(P.T * (t + 1)) + c₁)]; congr 1; ring
    have hxd : ∀ t, deriv x t = (-P.T) • reeb H (x t) := fun t => by
      have h1 : HasDerivAt (fun t : ℝ => -(P.T * t) + c₁) (-P.T) t := by
        simpa using (((hasDerivAt_id t).const_mul P.T).neg).add_const c₁
      exact ((P.hasDerivAt _).scomp t h1).deriv
    obtain ⟨c₀, Ψ₀, hc₀, hΨs, hΨp, hΨi, hconv, S, hS⟩ :=
      exists_symplCoord_model_of_expDecay H hH P.T d b P.T_pos hb x hxs hxp M hMs hMp
        (fun t p q β h => by
          rw [hxd, smul_smul] at h
          obtain ⟨h1, h2, h3⟩ := hind t p _ β h
          exact ⟨h1, by simpa [P.T_pos.ne'] using h2, h3⟩)
        (fun p => endA H u₀ (cylEndAt w) p + P.T * p.1 - d) (endW H u₀ (cylEndAt w))
        (fun p => Real.exp (-(2 * (d - P.T * p.1))) • N (cylEndAt w p.1 p.2)) hA hW hL
    -- a punctured ball on which everything is given by `u₀` and `N`
    have hn1 : ∀ᶠ z in 𝓝 w, χ z = 1 ∧ z ∈ ball (0 : ℂ) 1 ∧
        z ∈ ((Γ₀.erase w : Finset ℂ) : Set ℂ)ᶜ := by
      have a1 : ∀ᶠ z in 𝓝 w, χ z = 1 := (mem_nhdsSet_iff_forall.1 hχ1) w hw
      have a2 : ∀ᶠ z in 𝓝 w, z ∈ ball (0 : ℂ) 1 := isOpen_ball.mem_nhds (hΓ₀ hw)
      have a3 : ∀ᶠ z in 𝓝 w, z ∈ ((Γ₀.erase w : Finset ℂ) : Set ℂ)ᶜ :=
        (Γ₀.erase w).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp)
      exact a1.and (a2.and a3)
    obtain ⟨r₁, hr₁, hr₁s⟩ := Metric.eventually_nhds_iff.1 hn1
    have hform : ∀ z, 0 < ‖z - w‖ → ‖z - w‖ < r₁ → z ∈ D ∧ ∀ β, Φ (z, β) = u₀ z + N z β := by
      intro z h0 hz
      obtain ⟨h1, h2, h3⟩ := hr₁s (by rwa [dist_eq_norm] : dist z w < r₁)
      have hzD : z ∈ D := ⟨ball_subset_closedBall h2, fun hzΓ => h3 (by
        rw [Finset.coe_erase]
        exact ⟨hzΓ, fun h => by rw [show z = w from h] at h0; simp at h0⟩)⟩
      exact ⟨hzD, fun β => by simp [hΦ, h1, hue z hzD, hN'e z hzD]⟩
    set S₀ : ℝ := -Real.log r₁ / (2 * π) with hS₀
    have hcyl : ∀ s > S₀, ∀ t, 0 < ‖cylEndAt w s t - w‖ ∧ ‖cylEndAt w s t - w‖ < r₁ := by
      intro s hs t
      rw [norm_cylEndAt_sub]
      refine ⟨Real.exp_pos _, ?_⟩
      rw [← Real.lt_log_iff_exp_lt hr₁]
      have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * π)).1 hs
      linarith
    set F : ℝ × ℝ × ℂ → V 1 := fun q => Real.exp (2 * (d - P.T * q.1)) •
      (Real.exp (2 * (endA H u₀ (cylEndAt w) (q.1, q.2.1) + P.T * (q.1, q.2.1).1 - d)) •
        endW H u₀ (cylEndAt w) (q.1, q.2.1) +
        (Real.exp (-(2 * (d - P.T * (q.1, q.2.1).1))) •
          N (cylEndAt w (q.1, q.2.1).1 (q.1, q.2.1).2)) q.2.2) with hF
    have hFe : ∀ q : ℝ × ℝ × ℂ, S₀ < q.1 → F q = Φ (cylEndAt w q.1 q.2.1, q.2.2) := by
      intro q hq
      obtain ⟨h1, h2⟩ := hcyl q.1 hq q.2.1
      rw [(hform _ h1 h2).2]
      simp only [hF, smul_add, ContinuousLinearMap.smul_apply, smul_smul, ← Real.exp_add]
      rw [show 2 * (d - P.T * q.1) + -(2 * (d - P.T * q.1)) = 0 by ring, Real.exp_zero, one_smul,
        show 2 * (d - P.T * q.1) + 2 * (endA H u₀ (cylEndAt w) (q.1, q.2.1) + P.T * q.1 - d) =
          2 * aCoord H (u₀ (cylEndAt w q.1 q.2.1)) by simp only [endA]; ring]
      simp only [endW]
      rw [exp_smul_proj]
    have hFev : ∀ s > S₀, ∀ (t : ℝ) (β : ℂ),
        F =ᶠ[𝓝 (s, t, β)] fun q => Φ (cylEndAt w q.1 q.2.1, q.2.2) := fun s hs t β => by
      filter_upwards [(continuous_fst.isOpen_preimage _ isOpen_Ioi).mem_nhds
        (show ((s, t, β) : ℝ × ℝ × ℂ) ∈ Prod.fst ⁻¹' Ioi S₀ from hs)] with q hq using hFe q hq
    refine ⟨c₀, hc₀, ⟨Real.exp (-(2 * π * (max S S₀ + 1))), Real.exp_pos _, ?_⟩,
      P.T, Ψ₀, P.T_pos, hΨs, hΨp, hΨi, ?_⟩
    · intro z h0 hz β hβ
      obtain ⟨t, ht⟩ := exists_cylEndAt_eq h0
      set s := -Real.log ‖z - w‖ / (2 * π) with hs
      have hsS : max S S₀ + 1 < s := by
        rw [hs, lt_div_iff₀ (by positivity)]
        have := (Real.log_lt_iff_lt_exp h0).2 hz
        linarith
      have hs1 : S ≤ s := by linarith [le_max_left S S₀]
      have hs2 : S₀ < s := by linarith [le_max_right S S₀]
      obtain ⟨hne, hinj⟩ := hS s hs1 t β (by simpa using hβ)
      have hzD : z ∈ D := (hform z h0 (by rw [← ht]; exact (hcyl s hs2 t).2)).1
      have hΦz : Φ (z, β) = F (s, t, β) := by rw [hFe (s, t, β) hs2, ht]
      refine ⟨⟨hzD.2, trivial⟩, ?_, ?_⟩
      · show Φ (z, β) ≠ 0
        rw [hΦz]; exact smul_ne_zero (Real.exp_pos _).ne' hne
      · have hinj' : Function.Injective (fderiv ℝ F (s, t, β)) := hinj
        have hκ : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℂ => (cylEndAt w q.1 q.2.1, q.2.2))
          (s, t, β) := (contDiff_cylMap w).differentiable (by simp) _
        have hΦd : DifferentiableAt ℝ Φ (cylEndAt w s t, β) := by
          rw [ht]
          exact (hΦs.contDiffAt (hWo.mem_nhds (show (z, β) ∈ (Γ₀ : Set ℂ)ᶜ ×ˢ (univ : Set ℂ) from
            ⟨hzD.2, trivial⟩))).differentiableAt (by simp)
        rw [(hFev s hs2 t β).fderiv_eq,
          fderiv_comp' (g := Φ) (s, t, β) hΦd hκ] at hinj'
        set K := fderiv ℝ (fun q : ℝ × ℝ × ℂ => (cylEndAt w q.1 q.2.1, q.2.2)) (s, t, β)
        have hKi : Function.Injective K := Function.Injective.of_comp hinj'
        have hfr : Module.finrank ℝ (ℝ × ℝ × ℂ) = Module.finrank ℝ (ℂ × ℂ) := by
          simp [Module.finrank_prod, Complex.finrank_real_complex]
        have hKs : Function.Surjective K :=
          (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := (K : _ →ₗ[ℝ] _)) hfr).1 hKi
        show Function.Injective (fderiv ℝ Φ (z, β))
        rw [← ht]
        intro p q hpq
        obtain ⟨p', rfl⟩ := hKs p
        obtain ⟨q', rfl⟩ := hKs q
        exact congrArg K (hinj' hpq)
    · intro k ε hε
      obtain ⟨S₃, hS₃⟩ := hconv k ε hε
      refine ⟨max S₃ (S₀ + 1), fun s hs t β hβ => ?_⟩
      have hs2 : S₀ < s := by linarith [le_max_right S₃ (S₀ + 1)]
      have h := hS₃ s ((le_max_left _ _).trans hs) t β hβ
      have hev : (fun q : ℝ × ℝ × ℂ => symplCoord H (Φ (cylEndAt w q.1 q.2.1, q.2.2)) -
            (((-(P.T * q.1), (0 : V 1)) + Ψ₀ (q.2.1, q.2.2) : ℝ × V 1))) =ᶠ[𝓝 (s, t, β)]
          fun q => symplCoord H (F q) -
            (((-(P.T * q.1), (0 : V 1)) + Ψ₀ (q.2.1, q.2.2) : ℝ × V 1)) := by
        filter_upwards [hFev s hs2 t β] with q hq
        rw [hq]
      rw [(hev.iteratedFDeriv (𝕜 := ℝ) k).eq_of_nhds]
      exact h
  -- uniform constants
  obtain ⟨c₀, hc₀, hc₀P⟩ := exists_common_radius Γ₀ _ (fun w c c' hc' hle h => by
    obtain ⟨⟨r, hr, h1⟩, T, Ψ₀, hT, h2, h3, h4, h5⟩ := h
    exact ⟨⟨r, hr, fun z h0 hz β hβ => h1 z h0 hz β (hβ.trans_le hle)⟩, T, Ψ₀, hT, h2, h3,
      fun t b hb => h4 t b (closedBall_subset_closedBall hle hb),
      fun k ε hε => (h5 k ε hε).imp fun S hS s hs t b hb => hS s hs t b (ball_subset_ball hle hb)⟩)
    hends
  obtain ⟨r, hr, hrP⟩ := exists_common_radius Γ₀ (fun w r => ball w r ⊆ ball 0 1 ∧
      ∀ z : ℂ, 0 < ‖z - w‖ → ‖z - w‖ < r → ∀ β : ℂ, ‖β‖ < c₀ → (z, β) ∈ O)
    (fun w r r' _ hle h => ⟨(ball_subset_ball hle).trans h.1,
      fun z h0 hz => h.2 z h0 (hz.trans_le hle)⟩) (fun w hw => by
      obtain ⟨r₁, hr₁, h₁⟩ := Metric.mem_nhds_iff.1 (isOpen_ball.mem_nhds (hΓ₀ hw))
      obtain ⟨⟨r₂, hr₂, h₂⟩, -⟩ := hc₀P w hw
      exact ⟨min r₁ r₂, lt_min hr₁ hr₂, (ball_subset_ball (min_le_left _ _)).trans h₁,
        fun z h0 hz => h₂ z h0 (hz.trans_le (min_le_right _ _))⟩)
  set K : Set ℂ := closedBall 0 1 ∩ {z | ∀ w ∈ Γ₀, r ≤ ‖z - w‖} with hK
  have hKc : IsCompact K := (isCompact_closedBall _ _).inter_right (by
    simp only [setOf_forall]
    exact isClosed_biInter fun w _ => isClosed_le continuous_const (by fun_prop))
  have hKD : K ⊆ D := fun z hz => ⟨hz.1, fun hzΓ => by
    have := hz.2 z hzΓ; simp at this; linarith⟩
  obtain ⟨δ, hδ, hδs⟩ := (hKc.prod (isCompact_singleton (x := (0 : ℂ)))).exists_thickening_subset_open
    hOo (by
      rintro ⟨z, b⟩ ⟨hz, hb⟩
      rw [show b = 0 from hb]; exact hbase z (hKD hz))
  obtain ⟨c₃, hc₃, hc₃P⟩ := exists_width c v hc.continuous hv.continuous hcp hvp ρ
    fun t => (hcv t).1
  set c' : ℝ := min c₀ (min δ c₃) with hc'
  have hc'0 : 0 < c' := lt_min hc₀ (lt_min hδ hc₃)
  have hgood : ∀ z ∈ ball (0 : ℂ) (1 + δ) \ (Γ₀ : Set ℂ), ∀ b ∈ ball (0 : ℂ) c', (z, b) ∈ O := by
    intro z hz b hb
    have hb' : ‖b‖ < c' := by simpa using hb
    by_cases h : ∃ w ∈ Γ₀, ‖z - w‖ < r
    · obtain ⟨w, hw, hzw⟩ := h
      exact (hrP w hw).2 z (norm_pos_iff.2 (sub_ne_zero.2 fun h => hz.2 (by rw [h]; exact hw))) hzw b
        (hb'.trans_le (min_le_left _ _))
    · push_neg at h
      have hbδ : ‖b‖ < δ := hb'.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      rcases le_or_gt ‖z‖ 1 with h1 | h1
      · refine hδs (mem_thickening_iff.2 ⟨(z, 0), ⟨⟨by simpa using h1, h⟩, rfl⟩, ?_⟩)
        rw [Prod.dist_eq]; simp [hδ, hbδ]
      · have hz0 : 0 < ‖z‖ := one_pos.trans h1
        have hn : ‖(‖z‖⁻¹ : ℝ) • z‖ = 1 := by
          rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hz0.ne']
        have hzδ : ‖z‖ < 1 + δ := by simpa using hz.1
        refine hδs (mem_thickening_iff.2 ⟨((‖z‖⁻¹ : ℝ) • z, 0), ⟨⟨by rw [mem_closedBall_zero_iff, hn], fun w hw => ?_⟩, rfl⟩,
          ?_⟩)
        · by_contra hlt
          push_neg at hlt
          have := (hrP w hw).1 (show (‖z‖⁻¹ : ℝ) • z ∈ ball w r by rwa [mem_ball, dist_eq_norm])
          rw [mem_ball_zero_iff, hn] at this; exact lt_irrefl _ this
        · have hd : dist z ((‖z‖⁻¹ : ℝ) • z) = ‖z‖ - 1 := by
            rw [dist_eq_norm, show z - (‖z‖⁻¹ : ℝ) • z = (1 - ‖z‖⁻¹) • z by rw [sub_smul, one_smul],
              norm_smul, Real.norm_of_nonneg (sub_nonneg.2 (inv_le_one_of_one_le₀ h1.le)), sub_mul,
              inv_mul_cancel₀ hz0.ne', one_mul]
          rw [Prod.dist_eq, hd]
          exact max_lt (by linarith) (by simpa using hbδ)
  have hfr : Module.finrank ℝ (ℂ × ℂ) = Module.finrank ℝ (V 1) := by
    simp [Module.finrank_prod, Complex.finrank_real_complex]
  have hbdy : ∀ t b : ℝ, |b| < c' → c t + (b : ℂ) * v t ∈ ball (0 : ℂ) ρ ∧
      Φ (ccwLoop 1 t, (b : ℂ)) = e (c t + (b : ℂ) * v t) := fun t b hb => by
    refine ⟨hc₃P t b (hb.trans_le ((min_le_right _ _).trans (min_le_right _ _))), Eq.symm ?_⟩
    have hNb : N (ccwLoop 1 t) (b : ℂ) = b • fderiv ℝ e (c t) (v t) := by
      rw [← (hcv t).2.2, ← map_smul]; congr 1; simp
    simp only [hΦ, Q, hχc t, hue _ (hccD t), hN'e _ (hccD t), hCe, hv'e, (hcv t).2.1, hNb,
      Complex.ofReal_re, sub_zero, one_smul, Complex.real_smul]
    abel
  refine ⟨c', Φ, ⟨hc'0, 1 + δ, by linarith, hΦs.mono (prod_mono (fun z hz => hz.2) (subset_univ _)),
    fun z hz b hb => ?_, fun z hz => by rw [hΦ0, hue z hz], fun t b hb => ⟨_, (hbdy t b hb).1, (hbdy t b hb).2.symm⟩,
    fun w hw => ?_⟩, fun q => c q.1 + (q.2 : ℂ) * v q.1, (hc.continuous.comp continuous_fst).add
      ((Complex.continuous_ofReal.comp continuous_snd).mul (hv.continuous.comp continuous_fst)), hbdy⟩
  · obtain ⟨-, h1, h2⟩ := hgood z hz b hb
    have h2' : Function.Injective (fderiv ℝ Φ (z, b)) := h2
    exact ⟨h1, h2', (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (fderiv ℝ Φ (z, b) : _ →ₗ[ℝ] _)) hfr).1 h2'⟩
  · have hle : c' ≤ c₀ := min_le_left _ _
    obtain ⟨-, T, Ψ₀, hT, h2, h3, h4, h5⟩ := hc₀P w hw
    exact ⟨T, Ψ₀, hT, h2, h3, fun t b hb => h4 t b (closedBall_subset_closedBall hle hb),
      fun k ε hε => (h5 k ε hε).imp fun S hS s hs t b hb => hS s hs t b (ball_subset_ball hle hb)⟩

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric
open scoped ContDiff

theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (e : ℂ → V 1) (he : ContDiff ℝ ∞ e) (ρ : ℝ) (Γ₀ : Finset ℂ) (hΓ₀ : (Γ₀ : Set ℂ) ⊆ ball 0 1)
    (u₀ : ℂ → V 1) (hu₀ : ContDiffOn ℝ ∞ u₀ (closedBall 0 1 \ (Γ₀ : Set ℂ)))
    (hu0 : ∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ), u₀ z ≠ 0)
    (N : ℂ → ℂ →L[ℝ] V 1) (hN : ContDiffOn ℝ ∞ N (closedBall 0 1 \ (Γ₀ : Set ℂ)))
    (hNinj : ∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ), ∀ a b : ℂ,
      fderivWithin ℝ u₀ (closedBall 0 1) z a + N z b = 0 → a = 0 ∧ b = 0)
    (c v : ℝ → ℂ) (hc : ContDiff ℝ ∞ c) (hv : ContDiff ℝ ∞ v) (hcp : Function.Periodic c 1)
    (hvp : Function.Periodic v 1)
    (hcv : ∀ t : ℝ, c t ∈ ball (0 : ℂ) ρ ∧ u₀ (ccwLoop 1 t) = e (c t) ∧
      N (ccwLoop 1 t) 1 = fderiv ℝ e (c t) (v t))
    (hend : ∀ w ∈ Γ₀, ∃ (Q : ReebOrbit H) (d c₁ b : ℝ) (M : ℝ → ℂ →L[ℝ] V 1), 0 < b ∧
      ExpDecayCInfty (fun p : ℝ × ℝ => endA H u₀ (cylEndAt w) p + Q.T * p.1 - d) b ∧
      ExpDecayCInfty (fun p : ℝ × ℝ => endW H u₀ (cylEndAt w) p - Q.x (-(Q.T * p.2) + c₁)) b ∧
      ContDiff ℝ ∞ M ∧ Function.Periodic M 1 ∧
      ExpDecayCInfty (fun p : ℝ × ℝ =>
        Real.exp (-(2 * (d - Q.T * p.1))) • N (cylEndAt w p.1 p.2) - M p.2) b ∧
      ∀ (t p q : ℝ) (β : ℂ), p • Q.x (-(Q.T * t) + c₁) + q • reeb H (Q.x (-(Q.T * t) + c₁)) +
        M t β = 0 → p = 0 ∧ q = 0 ∧ β = 0) :
    ∃ (c : ℝ) (Φ : ℂ × ℂ → V 1), IsGraphChart H e ρ Γ₀ u₀ c Φ ∧
      ∃ g : ℝ × ℝ → ℂ, Continuous g ∧ ∀ t b : ℝ, |b| < c →
      g (t, b) ∈ ball (0 : ℂ) ρ ∧ Φ (ccwLoop 1 t, (b : ℂ)) = e (g (t, b)) :=
  exists_isGraphChart_lift_of_normalFrame_aux H hH e he ρ Γ₀ hΓ₀ u₀ hu₀ hu0 N hN hNinj c v hc hv hcp hvp hcv hend
