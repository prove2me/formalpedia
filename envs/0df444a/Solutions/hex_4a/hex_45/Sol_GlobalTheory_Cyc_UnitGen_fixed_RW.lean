-- Prove2me | solution 1 for GlobalTheory.Cyc.UnitGen.fixed_RW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T06:13:58.793324+00:00
-- url     : https://prove2.me/submissions/221a51a0-c4d7-4380-a59c-2e764a56d8c7

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_37.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeNhds
import Definitions.hex_4d.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZlWcbInjective
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_62.hex_d7.Thm_GlobalTheory_ArtinSchreierWitt_main
import Theorems.hex_53.hex_86.Thm_GlobalTheory_Cyc_FontW_as_one
import Theorems.hex_6a.hex_51.Thm_GlobalTheory_Cyc_FontW_free_OL
import Theorems.hex_b9.hex_9b.Thm_GlobalTheory_Cyc_FontW_main
import Theorems.hex_3b.hex_8c.Thm_GlobalTheory_Cyc_TraceTilt_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation TensorProduct
open GlobalTheory GlobalTheory.Cyc GlobalTheory.Cyc.UnitGen
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.Cyc.UnitGen
theorem _root_.solution (LL : FinExt l) (b : RW LL) (hb : φRW LL b = b) :
    ∃ x : ↥(OL LL), b = algebraMap ↥(OL LL) (RW LL) x :=
  haveI := GlobalTheory.Cyc.FontW.free_OL LL
  (GlobalTheory.Cyc.FontW.as_one (O := ↥(OL LL)) (frobW l) (GlobalTheory.ArtinSchreierWitt.main l).1
    (GlobalTheory.ArtinSchreierWitt.main l).2.1).2 b hb
end GlobalTheory.Cyc.UnitGen
