-- Prove2me | solution 1 for Formalism.MainNotions.LatticeGluingRadicals.c_M_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:22:37.702496+00:00
-- url     : https://prove2.me/submissions/e351db4a-e6f6-4623-8821-1b518551b4ab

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
import Theorems.hex_71.hex_0b.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_mem_Th
import Theorems.hex_1d.hex_63.Thm_P2M_Formalism_MainNotions_LatticeGluingRadicals_c_mem_Th___d66cd3e39289
import Theorems.hex_07.hex_a9.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_La_partner
import Theorems.hex_bd.hex_b8.Thm_P2M_Formalism_MainNotions_LatticeGluingRadicals_c_La_partner__b350d7f66ca5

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
theorem _root_.solution (hP : IsPair Λ F F' F'' β g) :
    Mlat Λ F F' F'' β g ⊔ toO S (Xsp F) = Mlat'' Λ F F' F'' β g ⊔ toO S (Xsp F) := by
  apply le_antisymm
  · refine sup_le ?_ le_sup_right
    rintro x ⟨hx, hθ⟩
    obtain ⟨x₂, hh, ha, hb⟩ := c_mem_Th.1 hθ
    have h2 : x₂ ∈ Mlat'' Λ F F' F'' β g :=
      ⟨c_La_partner hP hx hh.2 ha hb, c_mem_Th''.2 ⟨x, hh, ha, hb⟩⟩
    have : x = x₂ + (x - x₂) := by abel
    rw [this]
    exact Submodule.add_mem_sup h2 ha
  · refine sup_le ?_ le_sup_right
    rintro x ⟨hx, hθ⟩
    obtain ⟨x₁, hh, ha, hb⟩ := c_mem_Th''.1 hθ
    have h2 : x₁ ∈ Mlat Λ F F' F'' β g :=
      ⟨c_La_partner' hP hx hh.1 ha hb, c_mem_Th.2 ⟨x, hh, ha, hb⟩⟩
    have : x = x₁ + -(x₁ - x) := by abel
    rw [this]
    exact Submodule.add_mem_sup h2 ((toO S (Xsp F)).neg_mem ha)
end Formalism.MainNotions.LatticeGluingRadicals
