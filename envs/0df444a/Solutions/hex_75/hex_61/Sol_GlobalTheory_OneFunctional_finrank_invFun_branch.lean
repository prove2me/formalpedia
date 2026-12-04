-- Prove2me | solution 1 for GlobalTheory.OneFunctional.finrank_invFun_branch
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T09:28:41.523816+00:00
-- url     : https://prove2.me/submissions/659def04-3c72-4dfa-9bad-abbe058f7036

import Mathlib
import Definitions.hex_50.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_BranchesAlongOfIrreducible
import Definitions.hex_5a.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SqRepTopVecOfUnitriangular
import Definitions.hex_89.hex_60.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NonemptyInvFunEquiv
import Definitions.hex_9f.hex_74.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsPiTensorShuffleEquivStatement
import Definitions.hex_10.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PiTensorMapSurjectiveAndKerStatement
import Definitions.hex_05.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContractsTensorProductChainStatement
import Definitions.hex_6b.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TensorRepresentationIntertwinerCompatStatement
import Definitions.hex_fe.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContractsOfIsoDirectSumStatement
import Definitions.hex_a5.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NonemptyInvFunDualTprodEquivStatement
import Definitions.hex_08.hex_14.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsoOuterDualStatement
import Definitions.hex_44.hex_94.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsoTwistDetIrrShiftStatement
import Definitions.hex_3f.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsoUnitaryIrrepConjDualStatement
import Definitions.hex_42.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryIrrepCompConjIsoDualStatement
import Definitions.hex_d8.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockOnePlaceIsoDirectSumPartitionsStatement
import Definitions.hex_d3.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OuterTensorFockOnePlaceIsoUnitaryFockStatement
import Definitions.hex_5e.hex_db.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OuterIrrIsoWeylRepStatement
import Definitions.hex_5c.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsGanGrossPrasadRowWeightsStatement
import Definitions.hex_de.hex_05.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsGanGrossPrasadColumnWeightsStatement
import Definitions.hex_e5.hex_93.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StrictInterlaceGanGrossPrasadBigSmallStatement
import Definitions.hex_77.hex_82.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FinrankInvFunBranch
import Theorems.hex_ef.hex_b4.Thm_GlobalTheory_OneFunctional_iso_dual_dual
import Theorems.hex_f5.hex_95.Thm_GlobalTheory_Branching_comult_unitary
import Theorems.hex_7e.hex_6b.Thm_GlobalTheory_LvT_Shared_refl
import Theorems.hex_aa.hex_f0.Thm_GlobalTheory_OneFunctional_Iso_dual
import Theorems.hex_ac.hex_22.Thm_GlobalTheory_OneFunctional_Iso_finrank_invFun
import Theorems.hex_1e.hex_71.Thm_GlobalTheory_OneFunctional_Iso_refl
import Theorems.hex_22.hex_a8.Thm_GlobalTheory_OneFunctional_Iso_symm
import Theorems.hex_44.hex_33.Thm_GlobalTheory_OneFunctional_Iso_tprod_comm
import Theorems.hex_7e.hex_eb.Thm_GlobalTheory_OneFunctional_Iso_trans
import Theorems.hex_03.hex_80.Thm_GlobalTheory_T_nonempty_invFun_dual_tprod_equiv_intertwiningMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.IndefiniteRowSideFullHecke.MinorOrderedEntries GlobalTheory.OneFunctional Formalism.BasicNotions GlobalTheory.Branching
open scoped TensorProduct DirectSum
noncomputable section
open GlobalTheory GlobalTheory.OneFunctional
namespace GlobalTheory.OneFunctional
theorem _root_.solution {n N : ℕ} (h : n + 1 = N) (hn : 0 < n) (lam : DomWeight N) (kap : DomWeight n)
    (hI : Formalism.MainNotions.PrimeDegreeVariant.Interlace h lam kap.dual) :
    Module.finrank ℂ (invFun (Representation.tprod ((irr N lam).comp (embed1 h)) (irr n kap))) = 1 := by
  have e : (irr N lam).comp (embed1 h) = resRep (unitaryIncl n) h lam :=
    MonoidHom.ext fun g => congrArg (sqRep ℂ N lam) (Units.ext rfl)
  rw [e, ((Iso.tprod_comm _ _).trans ((iso_dual_dual hn kap).symm.tprod (Iso.refl _))).finrank_invFun]
  obtain ⟨e⟩ := GlobalTheory.T.nonempty_invFun_dual_tprod_equiv_intertwiningMap _ _ _ (irr n kap.dual) (resRep (unitaryIncl n) h lam)
  rw [e.finrank_eq]
  exact (comult_unitary n N h lam kap.dual).1 hI
end GlobalTheory.OneFunctional
