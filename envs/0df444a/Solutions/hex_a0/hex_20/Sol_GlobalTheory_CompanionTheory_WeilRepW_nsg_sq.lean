-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WeilRepW.nsg_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:43:34.804477+00:00
-- url     : https://prove2.me/submissions/89b90f07-238e-4314-890f-2f328ac19f82

import Mathlib
import Definitions.hex_44.hex_6c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WSteps
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_c8.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnstatedLocalWeilLemma
import Definitions.hex_b4.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitRepresentationHypothesis
import Definitions.hex_4f.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilGaussSumExistenceHypothesisStatement
import Definitions.hex_bc.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilGaussConstantHypothesisStatement
import Definitions.hex_03.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilRepresentationWhittakerHypothesis
import Theorems.hex_5a.hex_1d.Thm_GlobalTheory_CompanionTheory_SplitRep_chi_add
import Theorems.hex_6e.hex_c5.Thm_GlobalTheory_CompanionTheory_SplitRep_modulus_neg_one
import Theorems.hex_b8.hex_84.Thm_GlobalTheory_CompanionTheory_WeilSB_continuous_norm_of
import Theorems.hex_52.hex_98.Thm_GlobalTheory_CompanionTheory_WeilSB_isLocallyConstant_char
import Theorems.hex_c6.hex_71.Thm_GlobalTheory_CompanionTheory_WeilSB_sb_comp
import Theorems.hex_1a.hex_4c.Thm_GlobalTheory_CompanionTheory_WeilSB_sb_mul
import Theorems.hex_25.hex_dc.Thm_P2M_GlobalTheory_CompanionTheory_SplitRep_modulus_neg__6735287b6630


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open GroundTheory.LocalField.FiltrationCocycleLiftCriterion.WeilRep
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilRepW
open GlobalTheory.CompanionTheory.WeilSB (sb_comp sb_mul isLocallyConstant_char continuous_norm_of)
open GlobalTheory.CompanionTheory.SplitRep (chi_add modulus_neg_one modulus_neg')
variable {F E : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
  [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [MeasurableSpace E] [BorelSpace E] [Algebra F E]
  [ValuativeExtension F E] [FiniteDimensional F E] [Algebra.IsSeparable F E]
  [Fact (Module.finrank F E = 2)]
omit [ValuativeExtension F E] [FiniteDimensional F E] [Algebra.IsSeparable F E]
  [Fact (Module.finrank F E = 2)] [MeasurableSpace F] [BorelSpace F] [MeasurableSpace E] [BorelSpace E]
  [ValuativeRel E] [IsNonarchimedeanLocalField E] [ValuativeRel F] [IsNonarchimedeanLocalField F]
  [TopologicalSpace F] [TopologicalSpace E]
namespace GlobalTheory.CompanionTheory.WeilRepW
theorem _root_.solution (x : F) : nsg E x * nsg E x = 1 := by
  unfold nsg
  split_ifs <;> norm_num
end GlobalTheory.CompanionTheory.WeilRepW
