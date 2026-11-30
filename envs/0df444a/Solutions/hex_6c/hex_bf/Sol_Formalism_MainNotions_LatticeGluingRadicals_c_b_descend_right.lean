-- Prove2me | solution 1 for Formalism.MainNotions.LatticeGluingRadicals.c_b_descend_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:20:43.481623+00:00
-- url     : https://prove2.me/submissions/49b4c9e2-684a-4e44-a70e-1072c5aec8d1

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
import Theorems.hex_2f.hex_d3.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_La_Hp
import Theorems.hex_f8.hex_db.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_La_orthX
import Theorems.hex_1c.hex_f5.Thm_P2M_Formalism_MainNotions_LatticeGluingRadicals_c_La_orthX__a4a59adea137
import Theorems.hex_ee.hex_de.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_bForm_sub_right
import Theorems.hex_52.hex_e3.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_b_vanish_right
import Theorems.hex_d8.hex_37.Thm_P2M_Formalism_MainNotions_LatticeGluingRadicals_c_Th___of_sup_8437a9567e57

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
theorem _root_.solution (hP : IsPair Λ F F' F'' β g) (hU : HU Λ F F'') (hN : HNd F F'')
    (W : Submodule E S.V) :
    ∀ x''₁ ∈ La Λ g F F'', ∀ x''₂ ∈ La Λ g F F'', ∀ s'' : S.V,
      IsProjS Λ F F' F'' β W x''₁ s'' → IsProjS Λ F F' F'' β W x''₂ s'' →
        ∀ x' ∈ La Λ g F F', bForm β x' x''₁ = bForm β x' x''₂ := by
  intro x₁ h₁ x₂ h₂ s'' p₁ p₂ x' hx'
  have h3 : x₁ - x₂ ∈ Th Λ F F' F'' β ⊔ Xsp F := by
    have := (Th Λ F F' F'' β ⊔ Xsp F).sub_mem p₁.2 p₂.2
    convert this using 1; abel
  have h4 := c_Th''_of_sup hU hN ((Hp Λ F F'').sub_mem (c_La_Hp Λ g h₁) (c_La_Hp Λ g h₂)) h3
  have h5 := c_b_vanish_right hP h4 (c_La_orthX Λ g hx') (c_La_orthX' Λ g hx')
  rw [c_bForm_sub_right] at h5
  exact sub_eq_zero.1 h5
end Formalism.MainNotions.LatticeGluingRadicals
