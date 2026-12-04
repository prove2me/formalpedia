-- Prove2me | solution 1 for GlobalTheory.MemLoc.IsCrisP.on_ainf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T22:47:14.077293+00:00
-- url     : https://prove2.me/submissions/a4177b38-37c6-48ca-a110-e722cd8c3e60

import Mathlib
import Definitions.hex_dc.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PadicIntHomUnique
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_b3.hex_24.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisLoc
import Definitions.hex_15.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBcrisToBdR
import Theorems.hex_12.hex_46.Thm_GlobalTheory_RingIface_tower
import Theorems.hex_82.hex_0b.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_tower
import Theorems.hex_96.hex_94.Thm_ScalarTowerAlt_Bridge_tower


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
open GlobalTheory GlobalTheory.MemLoc
namespace GlobalTheory.MemLoc
namespace IsCrisP
theorem _root_.solution {l : ℕ} [Fact l.Prime] {j : Per.Acris l →+* Per.BdRp l} (hj : IsCrisP j)
    (a : Per.Ainf l) :
    j (algebraMap (Per.Ainf l) (Per.Acris l) a) =
      algebraMap (Per.AinfP l) (Per.BdRp l) (algebraMap (Per.Ainf l) (Per.AinfP l) a) := by
  rw [GlobalTheory.RingIface.tower]
  exact hj.on0 (algebraMap (Per.Ainf l) (Per.Acris0 l) a)
end IsCrisP
end GlobalTheory.MemLoc
