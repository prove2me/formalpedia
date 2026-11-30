-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.ExpLoc.chartMul_law
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T11:27:22.267689+00:00
-- url     : https://prove2.me/submissions/cf2f7a64-c499-45ea-abba-57a74b0ff219

import Mathlib
import Definitions.hex_89.hex_3d.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExponentialFamilyPeriods
import Definitions.hex_20.hex_72.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeGram
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_8f.hex_48.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalHolomorphicExponentialChartStatement
import Definitions.hex_2d.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RiemannFormPeriodDeterminantStatement
import Definitions.hex_b0.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IdealSheafComapIdealAffineOpenOfIsAffine
import Definitions.hex_a5.hex_4f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_HolPairA
import Definitions.hex_db.hex_67.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsHolToOfComponents
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_38.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsFamilyExponentialLocally
import Theorems.hex_8f.hex_15.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ExpLoc_isHolTo_precomp
import Theorems.hex_7c.hex_56.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ExpLoc_isHolTo_mul
import Theorems.hex_73.hex_f8.Thm_GlobalTheory_CompanionTheory_Ar_Flat_LocalLog_iter_zero
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_41.hex_2d.Thm_GlobalTheory_HolHom_isHolTo_mul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_68.hex_b8.Thm_GlobalTheory_SCV_analyticAt_of_differentiableOn
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CompanionTheory.Ar.Flat.LocalLog.iter_zero
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat Filter Topology Metric
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.ExpLoc
variable {R : Type} [CommRing R] {G : Over (Sp R)} [GrpObj G] {g n : ℕ}
variable [IsCommMonObj G] {ψ : (Fin n → ℂ) → (R →+* ℂ)} {b₀ : Fin n → ℂ} {V : G.left.Opens}
  {t : Fin g → Γ(G.left, V)} {N : ℕ} {f : Fin N → Γ(G.left, V)} {ε δ : ℝ}
  {Ψ : ∀ b : Fin n → ℂ, (Fin g → ℂ) → (Over.mk (spMap (ψ b)) ⟶ G)}
namespace GlobalTheory.CompanionTheory.Ar.Flat.ExpLoc
theorem _root_.solution (hε : 0 < ε) (hδ : 0 < δ)
    (hΨ : IsHolTo (ball b₀ ε ×ˢ ball (0 : Fin g → ℂ) ε) (fun bz : (Fin n → ℂ) × (Fin g → ℂ) => (Ψ bz.1 bz.2).left))
    (hone : ∀ b ∈ ball b₀ ε, Ψ b 0 = 1)
    (hV : ∀ b ∈ ball b₀ ε, ∀ z ∈ ball (0 : Fin g → ℂ) ε, ⊤ ≤ (Ψ b z).left ⁻¹ᵁ V)
    (ht : ∀ b ∈ ball b₀ ε, ∀ z ∈ ball (0 : Fin g → ℂ) ε, coord V t (Ψ b z) = z)
    (hret : ∀ b ∈ ball b₀ δ, ∀ x : Over.mk (spMap (ψ b)) ⟶ G, ⊤ ≤ x.left ⁻¹ᵁ V →
      (∀ j, ‖valAt' x.left V (f j) - valAt' (Ψ b₀ 0).left V (f j)‖ < δ) →
      coord V t x ∈ ball (0 : Fin g → ℂ) ε ∧ x = Ψ b (coord V t x)) :
    AnalyticAt ℂ (chartMul V t Ψ) (b₀, 0, 0) ∧ chartMul V t Ψ (b₀, 0, 0) = 0 ∧
      (∀ᶠ w in 𝓝 ((b₀, 0, 0) : (Fin n → ℂ) × (Fin g → ℂ) × (Fin g → ℂ)),
        Ψ w.1 w.2.1 * Ψ w.1 w.2.2 = Ψ w.1 (chartMul V t Ψ w)) ∧
      (∀ᶠ p : (Fin n → ℂ) × (Fin g → ℂ) in 𝓝 (b₀, 0),
        chartMul V t Ψ (p.1, p.2, 0) = p.2 ∧ chartMul V t Ψ (p.1, 0, p.2) = p.2) ∧
      (∀ᶠ p : (Fin n → ℂ) × (Fin g → ℂ) × (Fin g → ℂ) in 𝓝 (b₀, 0, 0),
        chartMul V t Ψ (p.1, p.2.1, p.2.2) = chartMul V t Ψ (p.1, p.2.2, p.2.1)) ∧
      (∀ᶠ p : (Fin n → ℂ) × (Fin g → ℂ) × (Fin g → ℂ) × (Fin g → ℂ) in 𝓝 (b₀, 0, 0, 0),
        chartMul V t Ψ (p.1, chartMul V t Ψ (p.1, p.2.1, p.2.2.1), p.2.2.2) =
          chartMul V t Ψ (p.1, p.2.1, chartMul V t Ψ (p.1, p.2.2.1, p.2.2.2))) := by
  have hb₀ : b₀ ∈ ball b₀ ε := mem_ball_self hε
  have h0ε : (0 : Fin g → ℂ) ∈ ball (0 : Fin g → ℂ) ε := mem_ball_self hε
  set W : Set ((Fin n → ℂ) × (Fin g → ℂ) × (Fin g → ℂ)) :=
    ball b₀ ε ×ˢ (ball (0 : Fin g → ℂ) ε ×ˢ ball (0 : Fin g → ℂ) ε) with hWdef
  have hWo : IsOpen W := isOpen_ball.prod (isOpen_ball.prod isOpen_ball)
  have hx : IsHolTo W (fun w => (Ψ w.1 w.2.1).left) :=
    isHolTo_precomp hΨ hWo (φ := fun w => (w.1, w.2.1)) (by fun_prop) fun w hw => ⟨hw.1, hw.2.1⟩
  have hy : IsHolTo W (fun w => (Ψ w.1 w.2.2).left) :=
    isHolTo_precomp hΨ hWo (φ := fun w => (w.1, w.2.2)) (by fun_prop) fun w hw => ⟨hw.1, hw.2.2⟩
  have hQ : IsHolTo W (fun w => (Ψ w.1 w.2.1 * Ψ w.1 w.2.2).left) :=
    isHolTo_mul hWo (fun w => ψ w.1) (fun w => Ψ w.1 w.2.1) (fun w => Ψ w.1 w.2.2) hx hy
  have hq0 : Ψ b₀ 0 * Ψ b₀ 0 = Ψ b₀ 0 := by rw [hone b₀ hb₀, _root_.one_mul]
  set w₀ : (Fin n → ℂ) × (Fin g → ℂ) × (Fin g → ℂ) := (b₀, 0, 0) with hw₀
  have hw₀W : w₀ ∈ W := ⟨hb₀, h0ε, h0ε⟩
  set O := {w ∈ W | ⊤ ≤ (Ψ w.1 w.2.1 * Ψ w.1 w.2.2).left ⁻¹ᵁ V} with hOdef
  have hOo : IsOpen O := (hQ V 0).1
  have hw₀O : w₀ ∈ O := by
    refine ⟨hw₀W, ?_⟩
    change ⊤ ≤ (Ψ b₀ 0 * Ψ b₀ 0).left ⁻¹ᵁ V
    rw [hq0]
    exact hV b₀ hb₀ 0 h0ε
  have hON : O ∈ 𝓝 w₀ := hOo.mem_nhds hw₀O
  have hmd : DifferentiableOn ℂ (chartMul V t Ψ) O :=
    differentiableOn_pi.2 fun a => (hQ V (t a)).2
  have hm0 : chartMul V t Ψ w₀ = 0 := by
    change coord V t (Ψ b₀ 0 * Ψ b₀ 0) = 0
    rw [hq0]
    exact ht b₀ hb₀ 0 h0ε
  have hK : ∀ᶠ w in 𝓝 w₀, Ψ w.1 w.2.1 * Ψ w.1 w.2.2 = Ψ w.1 (chartMul V t Ψ w) := by
    have hb : ∀ᶠ w in 𝓝 w₀, w.1 ∈ ball b₀ δ :=
      (continuous_fst.tendsto w₀).eventually (ball_mem_nhds b₀ hδ)
    have hj : ∀ᶠ w in 𝓝 w₀, ∀ j, ‖valAt' (Ψ w.1 w.2.1 * Ψ w.1 w.2.2).left V (f j) -
        valAt' (Ψ b₀ 0).left V (f j)‖ < δ := by
      refine eventually_all.2 fun j => ?_
      have hc : ContinuousAt (fun w : (Fin n → ℂ) × (Fin g → ℂ) × (Fin g → ℂ) =>
          valAt' (Ψ w.1 w.2.1 * Ψ w.1 w.2.2).left V (f j)) w₀ :=
        ((hQ V (f j)).2.differentiableAt hON).continuousAt
      have hval : valAt' (Ψ w₀.1 w₀.2.1 * Ψ w₀.1 w₀.2.2).left V (f j) = valAt' (Ψ b₀ 0).left V (f j) := by
        change valAt' (Ψ b₀ 0 * Ψ b₀ 0).left V (f j) = _
        rw [hq0]
      have := hc.tendsto
      rw [hval] at this
      have h2 := (Metric.tendsto_nhds.1 this) δ hδ
      filter_upwards [h2] with w hw
      simpa [dist_eq_norm] using hw
    filter_upwards [hON, hb, hj] with w hw1 hw2 hw3
    exact (hret w.1 hw2 _ hw1.2 hw3).2
  have hWN : W ∈ 𝓝 w₀ := hWo.mem_nhds hw₀W
  refine ⟨GlobalTheory.SCV.analyticAt_of_differentiableOn hmd hON, hm0, hK, ?_, ?_, ?_⟩
  · have hn : ball b₀ ε ×ˢ ball (0 : Fin g → ℂ) ε ∈ 𝓝 ((b₀, 0) : (Fin n → ℂ) × (Fin g → ℂ)) :=
      (isOpen_ball.prod isOpen_ball).mem_nhds ⟨hb₀, h0ε⟩
    filter_upwards [hn] with p hp
    constructor
    · change coord V t (Ψ p.1 p.2 * Ψ p.1 0) = p.2
      rw [hone p.1 hp.1, _root_.mul_one]
      exact ht _ hp.1 _ hp.2
    · change coord V t (Ψ p.1 0 * Ψ p.1 p.2) = p.2
      rw [hone p.1 hp.1, _root_.one_mul]
      exact ht _ hp.1 _ hp.2
  · refine Eventually.of_forall fun p => ?_
    change coord V t (Ψ p.1 p.2.1 * Ψ p.1 p.2.2) = coord V t (Ψ p.1 p.2.2 * Ψ p.1 p.2.1)
    rw [mul_comm]
  · have t1 : Tendsto (fun p : (Fin n → ℂ) × (Fin g → ℂ) × (Fin g → ℂ) × (Fin g → ℂ) =>
        ((p.1, p.2.1, p.2.2.1) : (Fin n → ℂ) × (Fin g → ℂ) × (Fin g → ℂ))) (𝓝 (b₀, 0, 0, 0)) (𝓝 w₀) :=
      (by fun_prop : Continuous (fun p : (Fin n → ℂ) × (Fin g → ℂ) × (Fin g → ℂ) × (Fin g → ℂ) =>
        ((p.1, p.2.1, p.2.2.1) : (Fin n → ℂ) × (Fin g → ℂ) × (Fin g → ℂ)))).tendsto (b₀, 0, 0, 0)
    have t2 : Tendsto (fun p : (Fin n → ℂ) × (Fin g → ℂ) × (Fin g → ℂ) × (Fin g → ℂ) =>
        ((p.1, p.2.2.1, p.2.2.2) : (Fin n → ℂ) × (Fin g → ℂ) × (Fin g → ℂ))) (𝓝 (b₀, 0, 0, 0)) (𝓝 w₀) :=
      (by fun_prop : Continuous (fun p : (Fin n → ℂ) × (Fin g → ℂ) × (Fin g → ℂ) × (Fin g → ℂ) =>
        ((p.1, p.2.2.1, p.2.2.2) : (Fin n → ℂ) × (Fin g → ℂ) × (Fin g → ℂ)))).tendsto (b₀, 0, 0, 0)
    filter_upwards [t1.eventually hK, t2.eventually hK] with p h1 h2
    have h1' : Ψ p.1 p.2.1 * Ψ p.1 p.2.2.1 = Ψ p.1 (chartMul V t Ψ (p.1, p.2.1, p.2.2.1)) := h1
    have h2' : Ψ p.1 p.2.2.1 * Ψ p.1 p.2.2.2 = Ψ p.1 (chartMul V t Ψ (p.1, p.2.2.1, p.2.2.2)) := h2
    change coord V t (Ψ p.1 (chartMul V t Ψ (p.1, p.2.1, p.2.2.1)) * Ψ p.1 p.2.2.2) =
      coord V t (Ψ p.1 p.2.1 * Ψ p.1 (chartMul V t Ψ (p.1, p.2.2.1, p.2.2.2)))
    rw [← h1', ← h2', _root_.mul_assoc]
end GlobalTheory.CompanionTheory.Ar.Flat.ExpLoc
