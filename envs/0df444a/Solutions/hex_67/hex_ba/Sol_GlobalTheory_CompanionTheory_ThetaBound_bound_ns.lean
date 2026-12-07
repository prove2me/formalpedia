-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ThetaBound.bound_ns
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T02:48:21.695652+00:00
-- url     : https://prove2.me/submissions/36f6e1ae-f9a1-46a1-afcc-4c74aa959b2f

import Mathlib
import Definitions.hex_50.hex_6b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_ConstantTermModerateGrowth
import Definitions.hex_99.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LFunctionEquationGlobal
import Definitions.hex_38.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitInducedRepresentationHypothesis
import Definitions.hex_22.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilInducedRepresentationHypothesisStatement
import Definitions.hex_dc.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitWeilActionTorusEquivariantStatement
import Definitions.hex_11.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedLocalThetaBoundedIntegral
import Theorems.hex_ba.hex_1c.Thm_GlobalTheory_CompanionTheory_ThetaBound_exists_nat_mul_mem
import Theorems.hex_8e.hex_32.Thm_GlobalTheory_CompanionTheory_ThetaBound_mul_mem_of_mem
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_d3.hex_40.Thm_GlobalTheory_CompanionTheory_BaseChangeFunctionalEquation_continuous_charInv
import Theorems.hex_28.hex_1c.Thm_GlobalTheory_CompanionTheory_BaseChangeFunctionalEquation_places_nonsplit
import Theorems.hex_e8.hex_10.Thm_GlobalTheory_CompanionTheory_RankinQ_isStd_local
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl
import Theorems.hex_b5.hex_96.Thm_GlobalTheory_SplitWeil_HasConductor_continuous
import Theorems.hex_34.hex_b6.Thm_GlobalTheory_T_weil_induced_representation_hypothesis
import Theorems.hex_25.hex_39.Thm_GroundTheory_Automorphic_AutomorphicForm_IsAutomorphicForm_continuous
import Theorems.hex_ab.hex_2f.Thm_GroundTheory_Automorphic_FourierWhittaker_IsUSmooth_continuous
import Theorems.hex_8e.hex_80.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_IsTestFunction_continuous
import Theorems.hex_20.hex_87.Thm_GroundTheory_Automorphic_Spherical_DomLE_refl
import Theorems.hex_3d.hex_41.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_refl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open Ad3.R (G2 Jd md KA LInv IsLoc2 pt pri dia2)
open scoped NumberField.AdeleRing ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ThetaBound
open Filter Topology ValuativeRel
open GroundTheory.Global.AdicLiesOver
variable {K : Type} [Field K] [NumberField K]
namespace GlobalTheory.CompanionTheory.ThetaBound
theorem _root_.solution (h2 : Module.finrank ℚ K = 2) (c : HeckeCharacter K) (v : Pl) (w : PlK K)
    [h : w.asIdeal.LiesOver v.asIdeal] (σ : Kv K w ≃ₐ[Qv v] Kv K w) (η : (Qv v)ˣ →* ℂˣ) (Φ : Kv K w → ℂ)
    (hu : ∀ w' : PlK K, w'.asIdeal.LiesOver v.asIdeal → w' = w) (hσ : σ ≠ AlgEquiv.refl)
    (hη : ∀ a, ((η a : ℂˣ) : ℂ) = GL2LocalData.nsg (Kv K w) (a : Qv v))
    (hΦ : Φ ∈ GL2LocalData.SBc (Qv v) (Kv K w) (localChar c w)) (g₀ : GL (Fin 2) (Qv v))
    (hp : ∃ t : (Kv K w)ˣ, Algebra.norm (Qv v) (t : Kv K w) = (g₀.val).det) :
    ∃ (B : ℝ) (N : ℕ), N ≠ 0 ∧ ∀ ξ : K,
      ‖GL2LocalData.piG (GP.psiF v)⁻¹ σ (selfDualMeasure (GL2LocalData.chE (Kv K w) (GP.psiF v)⁻¹))
                   (GL2LocalData.lamE (Kv K w) (GP.psiF v)⁻¹ η) (localChar c w) g₀ Φ (algebraMap K (Kv K w) ξ)‖ ≤ B ∧
      (GL2LocalData.piG (GP.psiF v)⁻¹ σ (selfDualMeasure (GL2LocalData.chE (Kv K w) (GP.psiF v)⁻¹))
                   (GL2LocalData.lamE (Kv K w) (GP.psiF v)⁻¹ η) (localChar c w) g₀ Φ (algebraMap K (Kv K w) ξ) ≠ 0 →
        ∀ w' : PlK K, w'.asIdeal.LiesOver v.asIdeal → algebraMap K (Kv K w') ((N : K) * ξ) ∈ 𝒪[Kv K w']) := by
  have d2 := GlobalTheory.CompanionTheory.BaseChangeFunctionalEquation.places_nonsplit h2 v w hu
  have hstd : IsStd (GP.psiF v) := GlobalTheory.CompanionTheory.RankinQ.isStd_local v
  have hχc := GlobalTheory.CompanionTheory.BaseChangeFunctionalEquation.continuous_charInv (GP.psiF v) hstd.1
  have hχ1 : (GP.psiF v)⁻¹ ≠ 1 := inv_ne_one.2 hstd.2.1
  have hf := (GlobalTheory.T.weil_induced_representation_hypothesis (Qv v) (GP.psiF v)⁻¹ hχc hχ1 (Kv K w) d2
    (_root_.continuous_algebraMap (Qv v) (Kv K w)) σ hσ η hη (localChar c w) Φ hΦ 1 g₀ hp).2
  set f := GL2LocalData.piG (GP.psiF v)⁻¹ σ (selfDualMeasure (GL2LocalData.chE (Kv K w) (GP.psiF v)⁻¹))
    (GL2LocalData.lamE (Kv K w) (GP.psiF v)⁻¹ η) (localChar c w) g₀ Φ with hfdef
  have hl : IsLocallyConstant f := hf.1
  have hc : HasCompactSupport f := hf.2.1
  obtain ⟨B, hB⟩ := hl.continuous.bounded_above_of_compact_support hc
  obtain ⟨N, hN, H⟩ := exists_nat_mul_mem (show IsCompact (tsupport f) from hc)
  refine ⟨B, N, hN, fun ξ => ⟨hB _, fun hz w' hw' => ?_⟩⟩
  obtain rfl := hu w' hw'
  exact mul_mem_of_mem w' (H _ (subset_tsupport f hz))
end GlobalTheory.CompanionTheory.ThetaBound
