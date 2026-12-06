-- Prove2me | solution 2 for GlobalTheory.H1fGeneratorBoundAlt.h1fGeneratorsAt_of_isStd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T18:43:52.595695+00:00
-- url     : https://prove2.me/submissions/c4b80cac-059c-4c7d-b544-89c78b029cd5

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_25.hex_98.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_BlochKatoGeneratorBound
import Definitions.hex_c9.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteQuotientPow
import Definitions.hex_e7.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsOpenOfFgOfSpanEqTop
import Definitions.hex_ed.hex_58.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SecondTwistSmallIffExactlyAtAndFinClause
import Definitions.hex_d2.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IotaInjOfTensorInj
import Definitions.hex_aa.hex_b5.Def_Development_AbelianVarietyTheory_Counterexamples_DegenerateExamples_H1fGeneratorsBis
import Definitions.hex_8c.hex_82.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsExtraTer
import Definitions.hex_bc.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoboundaryMemBlochKatoCocycles
import Theorems.hex_19.hex_f3.Thm_GlobalTheory_H1fGeneratorBoundAlt_h1fGeneratorsAt_of_isField
import Theorems.hex_f3.hex_7f.Thm_GlobalTheory_MemLoc_RingsModel_isField_of_isStd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.H1fGeneratorBoundAlt
open Module
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.IndefiniteRowSideFullHecke.GaloisLatticeModuleActions TensorProduct
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.H1fGeneratorBoundAlt
theorem _root_.solution (P : LocPrime l) (AI : LocAinf l P) (h : GlobalTheory.Per.IsStd P AI)
    (hBK : BlochKatoAt P) (hfin : TateFiniteAt P) : H1fGeneratorBoundAt P :=
  h1fGeneratorsAt_of_isField P (GlobalTheory.MemLoc.RingsModel.isField_of_isStd h) hBK hfin
end GlobalTheory.H1fGeneratorBoundAlt
