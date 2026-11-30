-- Prove2me | solution 1 for Formalism.MainNotions.LatticeGluingRadicals.h_locLen_sat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:08:57.105555+00:00
-- url     : https://prove2.me/submissions/5270baa5-c190-4f15-b964-47040d1f5cfb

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
import Theorems.hex_c1.hex_cb.Thm_Formalism_MainNotions_LatticeGluingRadicals_i_locLen_congr
import Theorems.hex_3b.hex_c2.Thm_Formalism_MainNotions_LatticeGluingRadicals_h_quot_equiv
import Theorems.hex_bd.hex_cb.Thm_Formalism_MainNotions_LatticeGluingRadicals_h_sat_cancel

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
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module Formalism.HermitianLatticesTheory
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E}
namespace Formalism.MainNotions.LatticeGluingRadicals
theorem _root_.solution (p : Ideal (𝓞 E)) [p.IsPrime] {U X : Submodule E S.V} (hUX : U ⊓ X = ⊥)
    {A C : Submodule (𝓞 E) S.V} (hA : A ≤ toO S U) (hC : C ≤ A) :
    locLen p (A ⊔ toO S X) (C ⊔ toO S X) = locLen p A C := by
  obtain ⟨e⟩ := h_quot_equiv (A := A) (B := C) (A' := A ⊔ toO S X) (B' := C ⊔ toO S X) le_sup_left
    le_sup_left (sup_le le_sup_left (le_sup_of_le_right le_sup_right)) (by
      rintro x ⟨h1, h2⟩
      obtain ⟨c, hc, ξ, hξ, e⟩ := Submodule.mem_sup.1 h2
      have : x = c := h_sat_cancel hUX (hA h1) (hA (hC hc)) (zero_mem X) hξ (by rw [add_zero, e])
      rw [this]; exact hc)
  exact (i_locLen_congr p e).symm
end Formalism.MainNotions.LatticeGluingRadicals
