-- Prove2me | solution 1 for P2M_Formalism_MainNotions_LatticeGluingRadicals_c_Th___le_radR_7b61a26cac71
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:26:04.255319+00:00
-- url     : https://prove2.me/submissions/819c5151-aa26-4cde-857b-4f3ae3fc2ed4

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
import Theorems.hex_26.hex_77.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_Hp_orthX
import Theorems.hex_65.hex_07.Thm_P2M_Formalism_MainNotions_LatticeGluingRadicals_c_Hp_orthX__d345fb27d360
import Theorems.hex_0a.hex_b9.Thm_P2M_Formalism_MainNotions_LatticeGluingRadicals_c_Th___le_Hp_30e5666f760f
import Theorems.hex_52.hex_e3.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_b_vanish_right
import Theorems.hex_78.hex_ce.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_mem_radR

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
variable {T T' : E}
variable (Λ : Submodule (𝓞 E) S.V) (g : ℕ)
variable {Λ g}
variable {F : LFlag S r T} {F' F'' : LFlag S r T'} {β : S.V ≃ₗ[E] S.V}
namespace Formalism.MainNotions.LatticeGluingRadicals
theorem _root_.solution (hP : IsPair Λ F F' F'' β g) (hU' : HU Λ F F') :
    Th'' Λ F F' F'' β ≤ radR Λ F F' F'' β := by
  intro x hx
  exact c_mem_radR.2 ⟨c_Th''_le_Hp hx, fun x' hx' =>
    c_b_vanish_right hP hx (c_Hp_orthX Λ hU' hx') (c_Hp_orthX' Λ hU' hx')⟩
end Formalism.MainNotions.LatticeGluingRadicals
