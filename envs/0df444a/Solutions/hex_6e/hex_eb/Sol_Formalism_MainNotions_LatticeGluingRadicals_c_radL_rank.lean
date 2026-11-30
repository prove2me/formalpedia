-- Prove2me | solution 1 for Formalism.MainNotions.LatticeGluingRadicals.c_radL_rank
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:07:46.676359+00:00
-- url     : https://prove2.me/submissions/a161cae3-3f96-439a-9461-b2482c9c07ef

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
import Theorems.hex_d3.hex_72.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_X_le_orthXplus
import Theorems.hex_1f.hex_de.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_Hp_orthXplus
import Theorems.hex_1f.hex_b4.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_Hp_X
import Theorems.hex_e2.hex_b9.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_mem_radL
import Theorems.hex_ae.hex_3d.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_finrank_orth_le
import Theorems.hex_c9.hex_65.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_finrank_X
import Theorems.hex_15.hex_1d.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_finrank_Xplus
import Theorems.hex_51.hex_88.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_radL_inf_le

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
theorem _root_.solution (hP : IsPair Λ F F' F'' β g) (hU' : HU Λ F F') (hU'' : HU Λ F F'')
    (hN'' : HNd F F'') (hPos'' : PosX F'') (hT : T ≠ 0) (k : ℕ)
    (hV : finrank E S.V = k + 2 * r + 1) (h2 : finrank E (Hp Λ F F'') = k - 1) (hk : 1 ≤ k) :
    finrank E (radL Λ F F' F'' β) ≤ finrank E (Th Λ F F' F'' β) + 1 := by
  have d1 := c_finrank_orth_le (Xplus F)
  have d2 := c_finrank_Xplus F hT
  have hinf : Hp Λ F F'' ⊓ Xsp F = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨hx, hx'⟩
    exact (Submodule.mem_bot E).2 (c_Hp_X Λ hU'' hN'' hx hx')
  have d3 := Submodule.finrank_sup_add_finrank_inf_eq (Hp Λ F F'') (Xsp F)
  rw [hinf, finrank_bot, c_finrank_X, h2] at d3
  have hle : radL Λ F F' F'' β ⊔ (Hp Λ F F'' ⊔ Xsp F) ≤ orth S (Xplus F) := by
    refine sup_le ?_ (sup_le (c_Hp_orthXplus Λ hU'') (c_X_le_orthXplus F))
    exact fun x hx => c_Hp_orthXplus Λ hU' (c_mem_radL.1 hx).1
  have d4 := Submodule.finrank_mono hle
  have d5 := Submodule.finrank_sup_add_finrank_inf_eq (radL Λ F F' F'' β) (Hp Λ F F'' ⊔ Xsp F)
  have d6 := Submodule.finrank_mono (c_radL_inf_le hP hU' hU'' hPos'')
  omega
end Formalism.MainNotions.LatticeGluingRadicals
