-- Prove2me | solution 1 for GlobalTheory.PenLoc.transfer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T11:16:46.554257+00:00
-- url     : https://prove2.me/submissions/497c799a-0b78-4d4e-a7a2-9747bf6807f7

import Mathlib
import Definitions.hex_45.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_StepBeforeLastEqSSucc
import Definitions.hex_4e.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TupleFreeLevelLeCompact
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_68.hex_63.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnKernelDataCompatibleStepCharts
import Definitions.hex_d0.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdAtKStdOfTwist
import Definitions.hex_4e.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TwistPrimeRationalCosetSameOrbitIffLevel
import Definitions.hex_07.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsFiniteAdeleProjectionIntegralReduction
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceProjectionEqOfPrimeComponentEq
import Definitions.hex_34.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContinuousSwapR
import Definitions.hex_51.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TrueGeometryTwistLocalData
import Definitions.hex_bf.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BcPrVMemLevelVLOfMoves
import Definitions.hex_38.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TrueGeometryTupleFreeValue
import Theorems.hex_e3.hex_ce.Thm_GlobalTheory_PenLoc_conj_iff
import Theorems.hex_a4.hex_26.Thm_GlobalTheory_PenLoc_deep_mem
import Theorems.hex_8a.hex_6e.Thm_GlobalTheory_PenLoc_val_le_of_congAt
import Theorems.hex_1c.hex_d0.Thm_Formalism_FourierDecayAlt_P_A6x6_inv_mem
import Theorems.hex_d2.hex_bc.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_inv_mem
import Theorems.hex_d1.hex_c8.Thm_Formalism_FourierDecayAlt_P_BranchingSystems_Sys_box
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_3b.hex_81.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_mul_mem
import Theorems.hex_40.hex_31.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mul_mem
import Theorems.hex_8d.hex_b8.Thm_Formalism_GrowthSums_KapPrime_u1
import Theorems.hex_0a.hex_72.Thm_Formalism_GrowthSums_KapPrime_u2
import Theorems.hex_0e.hex_17.Thm_Formalism_HC_Der_conj_iff
import Theorems.hex_0d.hex_10.Thm_Formalism_IndefR_U2_u2
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_bc.hex_a9.Thm_Formalism_L2_Th1_A_Plus_map_inv
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_8c.hex_53.Thm_Formalism_TwoAdicCyclotomicDecomposition_UnitConjugation_conj_iff
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_0d.hex_90.Thm_GlobalTheory_LeastExponentCompare_conj_iff
import Theorems.hex_c4.hex_08.Thm_GlobalTheory_Segre_Embeds_box
import Theorems.hex_19.hex_32.Thm_PI_PolynomialProperness_GN_inv_mem
import Theorems.hex_98.hex_66.Thm_PI_PolynomialProperness_GN_mul_mem
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.TwBridge
open GlobalTheory.SymBridge (toLoc IsOrd yPos xPos IsCompl)
open GlobalTheory.PenVol GlobalTheory.TwBridge.Lev GlobalTheory.TwBridge.LevOrb
open scoped TensorProduct
open GlobalTheory GlobalTheory.PenLoc
variable {F E k : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
namespace GlobalTheory.PenLoc
theorem _root_.solution {A : Type} [Fintype A] [DecidableEq A] {J : Subgroup (GL (A ⊕ Fin 0) k)} (h1 : KOne k _ ≤ J) (hJ : J ≤ KO k _)
    {P : HeightOneSpectrum (𝓞 E)} (π : E ⊗[F] FiniteAdeleRing (𝓞 F) F →+* k) (hπ : ∀ z, IntAtA (F := F) P z → π z ∈ 𝒪[k]) {ϖ : kˣ}
    (hϖ : π (iA F E ((qOf P : ℕ) : E)) = ϖ) (hϖ1 : valuation k (ϖ : k) < 1) (e : A ⊕ Fin 0 ≃ Fin n) {M D : ℕ} (hD : 1 ≤ D)
    (hM : 2 * M ≤ D) {y : A → k} (hy : y ∈ box A (ϖ ^ M)⁻¹) {K f κ r : GL (Fin n) (E ⊗[F] FiniteAdeleRing (𝓞 F) F)}
    (hK : locG π e K ∈ J) (hf : GlobalTheory.TwU.CongAt P D (K⁻¹ * f)) (hr : GlobalTheory.TwU.CongAt P D ((f⁻¹ * κ * f)⁻¹ * r)) :
    locG π e r ∈ cosStab J (box A (ϖ ^ M)) (Submodule.Quotient.mk y) ↔
      locG π e κ ∈ cosStab J (box A (ϖ ^ M)) (Submodule.Quotient.mk ((locG π e K).val.toBlocks₁₁ *ᵥ y)) := by
  have u1 := deep_mem h1 hJ hϖ1 hD hM hy (val_le_of_congAt π hπ hϖ e hf)
  have u2 := deep_mem h1 hJ hϖ1 hD hM hy (val_le_of_congAt π hπ hϖ e hr)
  have er : r = (K⁻¹ * f)⁻¹ * ((K⁻¹ * κ * K) * ((K⁻¹ * f) * ((f⁻¹ * κ * f)⁻¹ * r))) := by group
  rw [← conj_iff hJ _ y hK, ← map_inv, ← map_mul, ← map_mul]
  conv_lhs => rw [er]
  rw [map_mul, map_mul _ (K⁻¹ * κ * K), map_mul _ (K⁻¹ * f), map_inv, Subgroup.mul_mem_cancel_left _ (inv_mem u1),
    Subgroup.mul_mem_cancel_right _ (mul_mem u1 u2)]
end GlobalTheory.PenLoc
