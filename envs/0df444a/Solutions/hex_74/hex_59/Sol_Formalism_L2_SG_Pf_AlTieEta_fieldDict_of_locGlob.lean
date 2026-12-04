-- Prove2me | solution 1 for Formalism.L2.SG.Pf.AlTieEta.fieldDict_of_locGlob
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T07:34:27.18808+00:00
-- url     : https://prove2.me/submissions/af97a8db-4207-4b4a-a156-a8e02347e3bd

import Mathlib
import Definitions.hex_59.hex_c5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_AlTieFD
import Definitions.hex_69.hex_43.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocModel
import Definitions.hex_4b.hex_6f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_AlpBoundHolds
import Definitions.hex_61.hex_ee.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_AlTieEta
import Theorems.hex_a9.hex_05.Thm_Formalism_L2_SG_Pf_AlTieEta_etaV_eq_etaF
import Theorems.hex_e2.hex_a7.Thm_Formalism_L2_SG_Pf_AlTieEta_fieldDict_of_eta

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AlTieEta
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.Pf.AlTie
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable (X : HidaSetting D)
namespace Formalism.L2.SG.Pf.AlTieEta
theorem _root_.solution (hLG : LocGlobIdem) (u u' : D.what₂.Word) : Formalism.L2.SG.Pf.NcVal.FieldDict X u u' :=
  fieldDict_of_eta X (fun v => etaV_eq_etaF X hLG v) u u'
end Formalism.L2.SG.Pf.AlTieEta
