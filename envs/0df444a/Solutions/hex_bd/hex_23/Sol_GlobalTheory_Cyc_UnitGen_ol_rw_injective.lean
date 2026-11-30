-- Prove2me | solution 1 for GlobalTheory.Cyc.UnitGen.ol_rw_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T00:31:23.873006+00:00
-- url     : https://prove2.me/submissions/7642352f-ff91-4178-bc25-728543164ce0

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_37.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeNhds
import Definitions.hex_4d.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZlWcbInjective
import Theorems.hex_49.hex_2c.Thm_GlobalTheory_Cyc_UnitGen_zl_wcb_injective
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_6a.hex_51.Thm_GlobalTheory_Cyc_FontW_free_OL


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
theorem _root_.solution (LL : FinExt l) : Function.Injective (algebraMap ↥(OL LL) (RW LL)) :=
  haveI := GlobalTheory.Cyc.FontW.free_OL LL
  Algebra.TensorProduct.includeLeft_injective (S := ↥(OL LL)) zl_wcb_injective
end GlobalTheory.Cyc.UnitGen
