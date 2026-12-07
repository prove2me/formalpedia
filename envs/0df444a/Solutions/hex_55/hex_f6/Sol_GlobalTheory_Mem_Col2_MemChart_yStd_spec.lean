-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.MemChart.yStd_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:19:52.597652+00:00
-- url     : https://prove2.me/submissions/cde3f7ba-b963-4dd4-a94c-5e05da074071

import Mathlib
import Definitions.hex_d7.hex_69.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SetStab
import Definitions.hex_3d.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPDivOfUnit
import Definitions.hex_3e.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseFieldsDefiniteLaws
import Definitions.hex_cd.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoordsStatement
import Definitions.hex_6d.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DecoratedLatticeDiagonalBasePointMulStatement
import Definitions.hex_d9.hex_23.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitaryDiagonalBasePointLevelPrimeStatement
import Definitions.hex_85.hex_85.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CouplingCosetInFramesEqIffReductionEqStatement
import Definitions.hex_d2.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColumnPointEqOfDecoAndCosetReductionStatement
import Definitions.hex_9d.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCouplingCosetWithGivenReductionStatement
import Definitions.hex_14.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAdelicPointDecoratedLatticeAllTwistsStatement
import Definitions.hex_95.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMemberStepCharts
import Theorems.hex_30.hex_69.Thm_GlobalTheory_Mem_Col2_IsPtOf_extTo
import Theorems.hex_08.hex_95.Thm_GlobalTheory_T_exists_adelicPoint_decoratedLattice_allTwists


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.MemChart
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
variable {B : Base} {X : PreX B.toPre} (I : TC B X)
namespace GlobalTheory.Mem.Col2.MemChart
theorem _root_.solution (hI : I.Ok) (u : B.Word) (i : ℕ) (c : (I.stp u I.mu0 i).Cl) :
    PtOf (I.yStd u i c * kStd X u (B.R.N i)) (extTo I.SQ ((I.stp u I.mu0 i).rep c).1.1) := by
  obtain ⟨g, hg⟩ := GlobalTheory.T.exists_adelicPoint_decoratedLattice_allTwists I hI u _ (extTo I.SQ ((I.stp u I.mu0 i).rep c).1.1)
  exact Classical.epsilon_spec (p := fun g : GA B (B.R.N i) => PtOf (g * kStd X u (B.R.N i)) (extTo I.SQ ((I.stp u I.mu0 i).rep c).1.1))
    ⟨g * (kStd X u (B.R.N i))⁻¹, by rwa [inv_mul_cancel_right]⟩
end GlobalTheory.Mem.Col2.MemChart
