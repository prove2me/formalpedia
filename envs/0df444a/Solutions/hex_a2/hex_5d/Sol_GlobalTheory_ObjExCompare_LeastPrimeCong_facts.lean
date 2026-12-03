-- Prove2me | solution 1 for GlobalTheory.ObjExCompare.LeastPrimeCong.facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T08:16:31.218853+00:00
-- url     : https://prove2.me/submissions/3000995a-e2ae-4a48-a543-9c75796683ec

import Mathlib
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_9b.hex_3e.Def_Formalism_LocalToGlobal_GlobalTheory_IsResidueClassZero
import Definitions.hex_ce.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ThinScalesIffHostBound
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_FewBadPrimes
import Definitions.hex_f9.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NcardPrimesOverOfStabilizer
import Definitions.hex_da.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_KitExOfHostWeightObj
import Definitions.hex_02.hex_04.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SamePointOfSameScale
import Definitions.hex_3e.hex_08.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsRefill
import Definitions.hex_5f.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ObjOnNarrowOfObjectsExist
import Theorems.hex_d0.hex_31.Thm_GlobalTheory_EX_HostVal_one_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ObjExCompare
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.GlobalTheoryTheory NumberField GlobalTheory.EX GlobalTheory.IndefiniteRowSideFullHecke.FewBadPrimes
variable {R : Ranks}
namespace GlobalTheory.ObjExCompare
namespace LeastPrimeCong
theorem _root_.solution {H : Host R} {q0 : ℕ} (h : LeastPrimeCong H q0) :
    q0 ≡ 1 [MOD condE H] ∧ q0 ≠ H.pde ∧ q0 ≠ H.pde' := by
  obtain ⟨r', ⟨⟨-, hr⟩, -⟩, hq⟩ := h
  have h1 : q0 ≡ 1 [MOD r'] := hq.of_mul_right _
  refine ⟨hq.of_mul_left _, fun e => hr ?_, fun e => hr ?_⟩
  · rw [e] at h1
    exact Dvd.dvd.mul_right (Dvd.dvd.mul_left ((Nat.modEq_iff_dvd' H.pde_prime.one_le).1 h1.symm) _) _
  · rw [e] at h1
    exact Dvd.dvd.mul_left ((Nat.modEq_iff_dvd' H.pde'_prime.one_le).1 h1.symm) _
end LeastPrimeCong
end GlobalTheory.ObjExCompare
