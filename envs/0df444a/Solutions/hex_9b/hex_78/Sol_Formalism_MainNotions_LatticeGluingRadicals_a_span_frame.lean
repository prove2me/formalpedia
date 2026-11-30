-- Prove2me | solution 1 for Formalism.MainNotions.LatticeGluingRadicals.a_span_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T07:51:32.350128+00:00
-- url     : https://prove2.me/submissions/5b558497-ac50-4ff3-ac4e-978d593ffe6e

import Mathlib
import Definitions.hex_42.hex_45.Def_Formalism_GelfandTransference_HadamardGelfand_Hadamard
import Definitions.hex_82.hex_fc.Def_Formalism_FlagUnipotentLattices_SignaturePreservingEntryNorms
import Definitions.hex_4e.hex_c6.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualBasic
import Definitions.hex_ae.hex_d2.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualLattice
import Definitions.hex_e3.hex_58.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualOrthSum
import Definitions.hex_78.hex_6c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IndexBasic
import Definitions.hex_8b.hex_79.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocBasic
import Definitions.hex_d7.hex_ae.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobalAssemblyOfStatements
import Definitions.hex_cd.hex_88.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GluingLemmasAndTheorems
import Definitions.hex_6e.hex_dc.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SignatureConjugationInvariant
import Definitions.hex_95.hex_82.Def_Formalism_SharpRestriction_CuspSpanNormBounds_JExistsNatSmulMemL
import Definitions.hex_09.hex_db.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MExistsNatSmulMem
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Theorems.hex_9c.hex_01.Thm_Formalism_MainNotions_LatticeGluingRadicals_a_frame_castSucc
import Theorems.hex_c3.hex_fe.Thm_Formalism_MainNotions_LatticeGluingRadicals_a_frame_last

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LatticeGluingRadicals
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
namespace Formalism.MainNotions.LatticeGluingRadicals
theorem _root_.solution {T : E} (F : LFlag S r T) :
    Submodule.span E (Set.range (frame F)) = Xplus F := by
  have h : Set.range (frame F) = Set.range F.fl.e ∪ {F.fl.z} := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      induction i using Fin.lastCases with
      | last => right; rw [a_frame_last]; rfl
      | cast i => left; exact ⟨i, (a_frame_castSucc F i).symm⟩
    · rintro (⟨i, rfl⟩ | h)
      · exact ⟨i.castSucc, a_frame_castSucc F i⟩
      · exact ⟨Fin.last r, by rw [a_frame_last]; exact h.symm⟩
  rw [h, Submodule.span_union]
  rfl
end Formalism.MainNotions.LatticeGluingRadicals
