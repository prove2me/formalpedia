-- Prove2me | solution 1 for GlobalTheory.PerQ.Model.exists_rowVal_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:06:53.756861+00:00
-- url     : https://prove2.me/submissions/733e2655-f957-4e6d-82ad-dbf1f4203004

import Mathlib
import Definitions.hex_3a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LowerTieTwAt
import Definitions.hex_fc.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KernelsOverOfFamily
import Definitions.hex_40.hex_99.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteDetermining
import Definitions.hex_70.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GoodTupleConditionOfIdempotentZero
import Definitions.hex_a5.hex_34.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ExistsRowValNeZero
import Theorems.hex_94.hex_2d.Thm_GlobalTheory_PerQ_Model_rowInt_iff
import Theorems.hex_72.hex_4c.Thm_GlobalTheory_PerQ_Model_exists_ne_zero
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
theorem _root_.solution {Z : TC.Later B (I.cols l)} (hZ : RowInt I l Z) (u : B.Word) (a : (I.cols l).Tup)
    [Nontrivial (Z.W.Amb a)] : ∃ G : (I.per l u a).Mt, G ≠ 0 ∧ RowVal I l u a G := by
  obtain ⟨v, hv, h0⟩ := exists_ne_zero (Z.W.Mtilde a)
  exact ⟨_, fun h => h0 ((Z.W.eMtTw u a).symm.map_eq_zero_iff.1 h), ((rowInt_iff I l Z).1 hZ).2 u a v hv⟩
end GlobalTheory.PerQ.Model
