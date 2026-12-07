-- Prove2me | solution 1 for GlobalTheory.PerQ.Model.rowVal_rowForm_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:06:47.293034+00:00
-- url     : https://prove2.me/submissions/5801244d-113d-47b5-bee4-c569e3a99c1b

import Mathlib
import Definitions.hex_3a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LowerTieTwAt
import Definitions.hex_fc.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KernelsOverOfFamily
import Definitions.hex_40.hex_99.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteDetermining
import Definitions.hex_70.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GoodTupleConditionOfIdempotentZero
import Definitions.hex_a5.hex_34.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ExistsRowValNeZero
import Theorems.hex_7b.hex_78.Thm_GlobalTheory_PerQ_Model_mem_MtildeL_iff
import Theorems.hex_42.hex_1e.Thm_GlobalTheory_AdeleBaseChange_map_injective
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
theorem _root_.solution (h : I.Ok) (u : B.Word) (a : I.ι) (z : MtildeV (Pr := B.primes X) B.wts I.Ch I.sel (I.tup a) I.Ps) :
    RowVal I l u a (rowForm I l h u a z) ↔ z ∈ MtildeL (Pr := B.primes X) B.wts I.Ch I.sel (I.tup a) I.Ps := by
  refine Iff.trans (forall_congr' fun c => ?_) (mem_MtildeL_iff (Pr := B.primes X) B.wts I.Ch I.sel (I.tup a) I.Ps
    (base_fields_primes_ok B X).1 (tilOk I h u a).2.2 z).symm
  constructor
  · rintro ⟨y, hy, e⟩
    have e2 : z.1 (PeriodOnStep.rowPt (Pr := B.primes X) I.Ch I.sel (I.tup a) I.Ps c) = y :=
      Subtype.ext (MvPolynomial.map_injective B.embLL B.embLL.injective e)
    rw [e2]
    exact hy
  · intro H
    exact ⟨_, H, rfl⟩
end GlobalTheory.PerQ.Model
