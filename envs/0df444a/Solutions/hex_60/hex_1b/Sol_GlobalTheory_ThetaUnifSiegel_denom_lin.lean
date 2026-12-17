-- Prove2me | solution 1 for GlobalTheory.ThetaUnifSiegel.denom_lin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:21:18.459161+00:00
-- url     : https://prove2.me/submissions/10277b29-3308-4bef-b482-456fc16f5b9d

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_af.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DHRealAdSmul
import Definitions.hex_3e.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicThetaSumNormLePolynomialScale
import Definitions.hex_8d.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardCharacterTrivialImpliesIntegralTrace
import Definitions.hex_c1.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceDualLatticeBoundedDenominator
import Definitions.hex_23.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergDerivativePreservesSchwartz
import Definitions.hex_25.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergDerivativeEquivarianceStatement
import Definitions.hex_dd.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanUnitHeightBoundStatement
import Definitions.hex_f7.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergWordL2Bound
import Definitions.hex_a4.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodicityLevelHeightBound
import Definitions.hex_e4.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SobolevUniformBoundPeriodicStatement
import Definitions.hex_d6.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvIInfScaleMul
import Definitions.hex_0c.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittFrameDarbouxCoordinatesStatement
import Definitions.hex_79.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxCoordsRationalPointsStatement
import Definitions.hex_c2.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusActionModelCoordinatesStatement
import Definitions.hex_ed.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelSetWittFrameCompactBound
import Theorems.hex_8a.hex_17.Thm_GlobalTheory_ThetaUnifSiegel_std_char_denom
import Theorems.hex_ce.hex_3a.Thm_P2M_GlobalTheory_ThetaUnifSiegel_fin_step__423e01f06012
import Theorems.hex_02.hex_95.Thm_GlobalTheory_ThetaUnifSiegel_fix_moved
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_2e.hex_0c.Thm_GlobalTheory_AdelicU_heightGL_inv
import Theorems.hex_1e.hex_60.Thm_GlobalTheory_BigNZ_Fam_std
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_d4.hex_9b.Thm_GlobalTheory_ThetaLevel_heis_fix
import Theorems.hex_c5.hex_f5.Thm_GlobalTheory_ThetaLevel_transport_denom
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThetaDecay GlobalTheory.ThetaDenom
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.ThetaUnifSiegel
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {n d : ℕ} {B : Base F E} {X : Spc F E n} {W : Spc F E d} {M : Model σ X W} {χX χW : Chr F E}
  {om : Rep σ X W} {r s r' s' : ℕ}
namespace GlobalTheory.ThetaUnifSiegel
theorem _root_.solution (hP : IsPair B M χX χW om r s r' s') {Φ : (Fin n × Fin d → AF F) → ℂ}
    (hΦ : Φ ∈ schA F (Fin n × Fin d)) : ∃ C : ℝ, ∀ g h, ∃ m : ℕ, 1 ≤ m ∧ (m : ℝ) ≤ C * ((ht g : ℝ) * ht h) ∧
      ∀ (x : Fin n × Fin d → AF F) (ξ : Fin n × Fin d → F), (∀ i, (x i).2 = (algebraMap F (AF F) (ξ i)).2) →
        om (g, h) Φ x ≠ 0 → ∀ i, IsIntegral ℤ ((m : F) * ξ i) := by
  have hstd : IsStd B.ψ := hP.base.std
  obtain ⟨m₀, hm₀, hinv⟩ := GlobalTheory.ThetaLevel.heis_fix B.ψ hstd.1 Φ hΦ
  obtain ⟨D, hD, hcond⟩ := std_char_denom B.ψ hstd
  obtain ⟨C, hC⟩ := GlobalTheory.ThetaLevel.transport_denom M.co.e
  refine ⟨D * m₀ * C, fun g h => ?_⟩
  obtain ⟨N, hN, hNle, hT⟩ := hC ((g : GL (Fin n) (AF F ⊗[F] E))⁻¹) ((h : GL (Fin d) (AF F ⊗[F] E))⁻¹)
  rw [heightGL_inv, heightGL_inv] at hNle
  refine ⟨D * m₀ * N, Nat.one_le_iff_ne_zero.2 (by positivity), ?_, ?_⟩
  · have : ((D * m₀ * N : ℕ) : ℝ) = D * m₀ * N := by push_cast; ring
    rw [this, mul_assoc (D * m₀ : ℝ) C]
    exact mul_le_mul_of_nonneg_left hNle (by positivity)
  intro x ξ hx hξ i
  have hfix : ∀ y : Fin n × Fin d → AF F, IsMulInt F (m₀ * N) y → schr B.ψ (0, y) (om (g, h) Φ) = om (g, h) Φ := by
    intro y hy
    obtain ⟨h1, h2⟩ := hT m₀ y hy
    exact fix_moved hP hΦ g h _ (hinv _ _ h1 h2)
  obtain ⟨o, ho⟩ := hcond _ (fin_step' B.ψ (m₀ * N) _ hfix x ξ hx hξ i)
  have e : ((D * m₀ * N : ℕ) : F) * ξ i = o := by rw [← ho]; push_cast; ring
  rw [e]
  exact o.isIntegral_coe
end GlobalTheory.ThetaUnifSiegel
