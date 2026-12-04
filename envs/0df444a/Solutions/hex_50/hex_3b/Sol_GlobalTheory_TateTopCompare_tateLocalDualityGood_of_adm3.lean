-- Prove2me | solution 1 for GlobalTheory.TateTopCompare.tateLocalDualityGood_of_adm3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T15:39:04.384335+00:00
-- url     : https://prove2.me/submissions/0eb0008d-78fb-4ca1-b536-0f326aba546e

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_c9.hex_e0.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_TateLocalDualityTopDegree
import Definitions.hex_c9.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteQuotientPow
import Definitions.hex_2f.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TateH2IffAllFiniteExtensions
import Theorems.hex_da.hex_70.Thm_GlobalTheory_TateTopCompare_tate_h2_iff_all_finite_extensions
import Theorems.hex_13.hex_7c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_TateLocalDualityDegreeTwo_TateLocalDualityDegreeTwoAll_tateDualityTop_of_all


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TateTopCompare
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N GlobalTheory.IndefiniteRowSideFullHecke.TateLocalDualityDegreeTwo
namespace GlobalTheory.TateTopCompare
theorem _root_.solution {D : D7} (h : Formalism.MainNotions.LocalSituation.adm3 D) : TateLocalDualityDegreeTwoGood D :=
  ((tate_h2_iff_all_finite_extensions D).1 h).tateDualityTop_of_all
end GlobalTheory.TateTopCompare
