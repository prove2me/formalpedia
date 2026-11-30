-- Prove2me | solution 1 for helmholtz_runge_entire_proof
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:05:52.677969+00:00
-- url     : https://prove2.me/submissions/ae02d969-35fb-412e-9318-3379e16e9590

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_b6.hex_aa.Thm_IsHelmholtzOn_mono
public import Theorems.hex_1b.hex_78.Thm_IsHelmholtzOn_continuousOn
public import Theorems.hex_ee.hex_b7.Thm_IsBesselSol_mono
public import Theorems.hex_2b.hex_f7.Thm_IsHelmholtzOn_sub
public import Theorems.hex_13.hex_d8.Thm_helmholtz_C1_le_L2
public import Theorems.hex_0d.hex_e5.Thm_helmholtz_L2_approx
public import Theorems.hex_1e.hex_91.Thm_isPreconnected_compl_image_closedBall
public import Theorems.hex_bc.hex_db.Thm_isOpen_image_of_injOn


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate FourierTransform
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution (F : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U)
    (hDU : closedBall (0 : ℂ) 1 ⊆ U) (hF : DifferentiableOn ℂ F U) (hinj : InjOn F U)
    {k : ℝ} (hk : 0 < k) {rs : ℝ} (hrs : rs ∈ Ioc (0 : ℝ) 1) {φ : ℂ → ℂ}
    (hφ : IsHelmholtzOn k φ (F '' ball 0 rs)) {r : ℝ} (hr : r ∈ Ioo 0 rs) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ ψ : ℂ → ℂ, IsHelmholtzOn k ψ univ ∧ ∀ z ∈ F '' closedBall 0 r,
      ‖ψ z - φ z‖ < ε ∧ ‖fderiv ℝ ψ z - fderiv ℝ φ z‖ < ε := by
  obtain ⟨r1, r2, hrr1, hr12, hr2s⟩ : ∃ r1 r2 : ℝ, r < r1 ∧ r1 < r2 ∧ r2 < rs :=
    ⟨r + (rs - r) / 3, r + 2 * (rs - r) / 3, by linarith [hr.2], by linarith [hr.2],
      by linarith [hr.2]⟩
  have hball1 : ball (0 : ℂ) 1 ⊆ U := ball_subset_closedBall.trans hDU
  have hcl1 : closedBall (0 : ℂ) 1 ⊆ U := hDU
  have hFc : ContinuousOn F U := hF.continuousOn
  have hopen : ∀ s : ℝ, s ≤ 1 → IsOpen (F '' ball 0 s) := fun s hs =>
    isOpen_image_of_injOn isOpen_ball (convex_ball _ _).isPreconnected
      (hF.mono hball1) (hinj.mono hball1) (ball_subset_ball hs) isOpen_ball
  have hcpt : ∀ s : ℝ, s ≤ 1 → IsCompact (F '' closedBall 0 s) := fun s hs =>
    (isCompact_closedBall 0 s).image_of_continuousOn
      (hFc.mono ((closedBall_subset_closedBall hs).trans hDU))
  have hcb : ∀ s t : ℝ, s < t → F '' closedBall 0 s ⊆ F '' ball 0 t := fun s t hst =>
    image_mono (closedBall_subset_ball hst)
  have hrs1 := hrs.2
  obtain ⟨D, hD⟩ : ∃ D, D = F '' ball 0 rs := ⟨_, rfl⟩
  rw [← hD] at hφ
  have hDo : IsOpen D := hD ▸ hopen rs hrs1
  obtain ⟨K, hKd⟩ : ∃ K, K = F '' closedBall 0 r := ⟨_, rfl⟩
  rw [← hKd]
  obtain ⟨Ω1, hΩ1d⟩ : ∃ Ω1, Ω1 = F '' ball 0 r1 := ⟨_, rfl⟩
  have hK : IsCompact K := hKd ▸ hcpt r (by linarith [hr.2])
  have hΩ1 : IsOpen Ω1 := hΩ1d ▸ hopen r1 (by linarith)
  obtain ⟨δ0, hδ0, hδ0K⟩ := hK.exists_cthickening_subset_open hΩ1
    (hKd ▸ hΩ1d ▸ hcb r r1 hrr1)
  obtain ⟨C, hC⟩ := helmholtz_C1_le_L2 hk hδ0
  have hA : IsCompact (F '' closedBall 0 r2) := hcpt r2 (by linarith)
  have hAD : F '' closedBall 0 r2 ⊆ D := hD ▸ hcb r2 rs hr2s
  have hAc : IsPreconnected (F '' closedBall 0 r2)ᶜ :=
    isPreconnected_compl_image_closedBall F U hU hDU hF hinj
      ⟨by linarith [hr.1], by linarith⟩
  have hK1 : IsCompact (F '' closedBall 0 r1) := hcpt r1 (by linarith)
  obtain ⟨δ1, hδ1, hδ1K⟩ := hK1.exists_cthickening_subset_open (hopen r2 (by linarith))
    (hcb r1 r2 hr12)
  have hΩ1sub : Ω1 ⊆ F '' closedBall 0 r1 := hΩ1d ▸ image_mono ball_subset_closedBall
  have hBA : cthickening δ1 Ω1 ⊆ F '' closedBall 0 r2 :=
by
    refine (cthickening_subset_of_subset δ1 hΩ1sub).trans (hδ1K.trans ?_)
    exact image_mono ball_subset_closedBall
  obtain ⟨η, hη⟩ : ∃ η, η = (ε / (|C| + 1)) ^ 2 := ⟨_, rfl⟩
  have hηpos : 0 < η := by rw [hη]; positivity
  obtain ⟨ψ, hψ, hψη⟩ := helmholtz_L2_approx hk hDo hA hAD hAc hΩ1.measurableSet
    (hK1.isBounded.subset hΩ1sub) hδ1 hBA hφ hηpos
  refine ⟨ψ, hψ, fun z hz => ?_⟩
  -- local estimate
  have hΩ1D : Ω1 ⊆ D := hD ▸ (hΩ1sub.trans (hcb r1 rs (by linarith)))
  have hballz : ball z δ0 ⊆ Ω1 :=
    ball_subset_closedBall.trans ((closedBall_subset_cthickening hz δ0).trans hδ0K)
  have hu : IsHelmholtzOn k (fun w => ψ w - φ w) (ball z δ0) :=
    ((hψ.mono (subset_univ D)).sub hDo hφ).mono (hballz.trans hΩ1D)
  obtain ⟨h1, h2⟩ := hC _ z hu
  -- the L² norm over the small disk is at most the L² norm over `Ω1`
  have hcl : closure Ω1 ⊆ D :=
    (closure_minimal hΩ1sub hK1.isClosed).trans (hD ▸ hcb r1 rs (by linarith))
  have hcontD : ContinuousOn (fun w => ψ w - φ w) D :=
    (hψ.1.continuousOn.mono (subset_univ D)).sub hφ.1.continuousOn
  have hint : IntegrableOn (fun w => ‖ψ w - φ w‖ ^ 2) Ω1 := by
    have hcc : IsCompact (closure Ω1) := hK1.closure_of_subset hΩ1sub
    refine (ContinuousOn.integrableOn_compact hcc ?_).mono_set subset_closure
    exact ((hcontD.mono hcl).norm).pow 2
  have hsmall : closedBall z (δ0 / 2) ⊆ Ω1 :=
    (closedBall_subset_ball (by linarith)).trans hballz
  have hI : ∫ w in closedBall z (δ0 / 2), ‖ψ w - φ w‖ ^ 2 ≤ η := by
    refine (setIntegral_mono_set hint (Eventually.of_forall fun _ => by positivity)
      (Eventually.of_forall hsmall)).trans hψη.le
  have hsq : Real.sqrt (∫ w in closedBall z (δ0 / 2), ‖ψ w - φ w‖ ^ 2) ≤ ε / (|C| + 1) := by
    rw [show ε / (|C| + 1) = Real.sqrt η by
      rw [hη, Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_le_sqrt hI
  have hCε : |C| * (ε / (|C| + 1)) < ε := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith [abs_nonneg C]
  have hfin : C * Real.sqrt (∫ w in closedBall z (δ0 / 2), ‖ψ w - φ w‖ ^ 2) < ε :=
    calc C * _ ≤ |C| * Real.sqrt (∫ w in closedBall z (δ0 / 2), ‖ψ w - φ w‖ ^ 2) :=
          mul_le_mul_of_nonneg_right (le_abs_self C) (Real.sqrt_nonneg _)
      _ ≤ |C| * (ε / (|C| + 1)) := mul_le_mul_of_nonneg_left hsq (abs_nonneg C)
      _ < ε := hCε
  have hzD : z ∈ D := hΩ1D (hδ0K (self_subset_cthickening _ hz))
  have hdψ : DifferentiableAt ℝ ψ z :=
    (hψ.1.differentiableOn (by norm_num)).differentiableAt (isOpen_univ.mem_nhds (mem_univ z))
  have hdφ : DifferentiableAt ℝ φ z :=
    (hφ.1.differentiableOn (by norm_num)).differentiableAt (hDo.mem_nhds hzD)
  have hfd : fderiv ℝ (fun w => ψ w - φ w) z = fderiv ℝ ψ z - fderiv ℝ φ z :=
    fderiv_sub hdψ hdφ
  exact ⟨h1.trans_lt hfin, hfd ▸ h2.trans_lt hfin⟩
