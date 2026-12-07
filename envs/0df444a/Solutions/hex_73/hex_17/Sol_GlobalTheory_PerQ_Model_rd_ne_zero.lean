-- Prove2me | solution 1 for GlobalTheory.PerQ.Model.rd_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:09:51.460388+00:00
-- url     : https://prove2.me/submissions/ce05b35b-81ba-4d15-a955-1627bdef3caf

import Mathlib
import Definitions.hex_3a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LowerTieTwAt
import Definitions.hex_fc.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KernelsOverOfFamily
import Definitions.hex_40.hex_99.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteDetermining
import Definitions.hex_70.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GoodTupleConditionOfIdempotentZero
import Definitions.hex_a5.hex_34.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ExistsRowValNeZero
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_03.hex_fd.Thm_GlobalTheory_ThetaMove_Dom_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.KerRat
open GlobalTheory GlobalTheory.PerQ GlobalTheory.PerQ.Model
attribute [local instance] GlobalTheory.Mem.Col2.starE
variable {B : Base} {X : PreX B.toPre} (I : TC B X) (l : I.Laws)
namespace GlobalTheory.PerQ.Model
theorem _root_.solution {u : B.Word} {a : I.ι} {G : (I.per l u a).Mt} (h0 : G ≠ 0) : (I.perIn u a).rd B.fields.emb B.embLL G ≠ 0 := by
  intro H
  refine h0 (Subtype.ext (funext fun b => funext fun d => ?_))
  have h1 := (G.2 b ((I.stX a).rep ((I.stX a).cl b d))).2 ((I.stX a).mv b d) trivial
  have h2 : G.1 b ((I.stX a).rep ((I.stX a).cl b d)) = 0 := congrFun H ((I.stX a).cl b d)
  rw [h2, map_zero, smul_zero] at h1
  exact (congrArg (G.1 b) ((I.stX a).mv_smul b d)).symm.trans h1
end GlobalTheory.PerQ.Model
