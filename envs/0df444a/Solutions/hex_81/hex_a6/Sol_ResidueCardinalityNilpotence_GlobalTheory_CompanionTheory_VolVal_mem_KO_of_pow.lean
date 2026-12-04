-- Prove2me | solution 1 for ResidueCardinalityNilpotence.GlobalTheory.CompanionTheory.VolVal.mem_KO_of_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T18:31:29.995635+00:00
-- url     : https://prove2.me/submissions/606f508e-376e-4f47-bc68-c0c79aadef0b

import Mathlib
import Definitions.hex_07.hex_2d.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_InfClassAt
import Definitions.hex_f1.hex_51.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_DictAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_af.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneCosetOfIsTensor
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumOKEx
import Definitions.hex_7e.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnfoldingTermCoefEqResidueCardZpow
import Definitions.hex_84.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnipotentLevelNilpotent
import Definitions.hex_a8.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsGivenStageEqOne
import Definitions.hex_95.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalBlockDetBlockTriangular
import Definitions.hex_e2.hex_fa.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_FormulaAtOfSubsingleton
import Definitions.hex_4e.hex_83.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_RamBasic
import Definitions.hex_e1.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BandMono
import Definitions.hex_a3.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsFurtherBis
import Definitions.hex_7d.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsFurtherTer
import Definitions.hex_56.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsFurtherMore
import Definitions.hex_f9.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteCoefficientBound
import Theorems.hex_44.hex_31.Thm_ResidueCardinalityNilpotence_GlobalTheory_CompanionTheory_VolVal_UT_pow_eq_zero
import Theorems.hex_39.hex_73.Thm_ResidueCardinalityNilpotence_GlobalTheory_CompanionTheory_VolVal_int_of_pow
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_9f.hex_4b.Thm_GlobalTheory_Orb_IsGroupCoord_inv_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ResidueCardinalityNilpotence
open GlobalTheory.SumSize GlobalTheory.RowClaim
noncomputable section
open ResidueCardinalityNilpotence.GlobalTheory ResidueCardinalityNilpotence.GlobalTheory.CompanionTheory ResidueCardinalityNilpotence.GlobalTheory.CompanionTheory.VolVal
open GlobalTheory.SplitWeil GlobalTheory.SplitFlip GlobalTheory.RootEx GlobalTheory.FunObj ValuativeRel Matrix
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {ι : Type} [Fintype ι] [DecidableEq ι]
namespace ResidueCardinalityNilpotence.GlobalTheory.CompanionTheory.VolVal
theorem _root_.solution {ℓ : ι → ℕ} {g : GL ι k} (hU : g ∈ UT k ℓ) {m : ℕ} (h0 : (m : k) ≠ 0)
    (hm : ((m : k))⁻¹ ∈ 𝒪[k]) (hg : g ^ m ∈ KO k ι) : g ∈ KO k ι := by
  obtain ⟨h1, h2⟩ := (mem_KO_iff _).1 hg
  refine (mem_KO_iff _).2 ⟨int_of_pow (UT_pow_eq_zero hU) h0 hm h1, ?_⟩
  refine int_of_pow (g := g⁻¹) (UT_pow_eq_zero (inv_mem hU)) h0 hm ?_
  rw [inv_pow]
  exact h2
end ResidueCardinalityNilpotence.GlobalTheory.CompanionTheory.VolVal
