-- Prove2me | solution 1 for GlobalTheory.ExtDict.extension_rule
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T01:34:39.543121+00:00
-- url     : https://prove2.me/submissions/60d21a71-5d8b-4196-90c5-92db032e7605

import Mathlib
import Definitions.hex_14.hex_27.Def_Formalism_SharpRestriction_LevelLetterCocycles_InvariantsGenerators
import Definitions.hex_2c.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_JSmul
import Definitions.hex_d2.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DictKFree
import Definitions.hex_20.hex_30.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExtensionRuleStmt
import Theorems.hex_a3.hex_26.Thm_GlobalTheory_ExtDict_herrExt_of_dense
import Theorems.hex_c7.hex_1a.Thm_Formalism_MainNotions_N_Br_PD_p
import Theorems.hex_19.hex_01.Thm_GlobalTheory_ExtDict_algebraMap_RW_injective
import Theorems.hex_cc.hex_dc.Thm_GlobalTheory_ExtDict_dense_DelF_gamK


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AdmLoc GlobalTheory.TopSteps Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions
open TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ExtDict
namespace GlobalTheory.ExtDict
theorem _root_.solution (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) :
    InvariantsGenerators.HerrExtensionEtale D HW F := by
  intro l _ K LL hA
  let S := LocalSituation.sit D.loc HW l (D.locA l) K 1 LL hA.2.2
  let E : S.Comparison₂ := ((F l).E K 1 LL hA.2.2).tie
  have : IsTopologicalRing S.LL := inferInstanceAs (IsTopologicalRing ↥LL.1.toSubring)
  have : T2Space S.LL := inferInstanceAs (T2Space ↥LL.1)
  exact herrExt_of_dense S E (algebraMap_RW_injective LL)
    (fun h2 => absurd (((D.loc l).PD_p K).symm.trans h2) hA.2.1)
    (dense_DelF_gamK (D.loc l) S.W (D.locA l) fun h2 => absurd h2 hA.2.1)
end GlobalTheory.ExtDict
