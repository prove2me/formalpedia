-- Prove2me | solution 1 for Formalism.MainNotions.LatticeGluingRadicals.h_idx_sup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T13:21:12.733254+00:00
-- url     : https://prove2.me/submissions/5d866539-397f-48f7-b1e7-4e7efcb4cf38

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
import Theorems.hex_de.hex_61.Thm_Formalism_MainNotions_LatticeGluingRadicals_g_idx_mul
import Theorems.hex_69.hex_a4.Thm_Formalism_MainNotions_LatticeGluingRadicals_h_idx_congr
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
theorem _root_.solution {U₁ U₂ : Submodule E S.V} (hd : U₁ ⊓ U₂ = ⊥) {A A' B B' : Submodule (𝓞 E) S.V}
    (hA : A ≤ toO S U₁) (hA' : A' ≤ A) (hB : B ≤ toO S U₂) (hB' : B' ≤ B) :
    g_idx (A ⊔ B) (A' ⊔ B') = g_idx A A' * g_idx B B' := by
  have hd' : U₂ ⊓ U₁ = ⊥ := by rw [inf_comm]; exact hd
  have e1 : g_idx A A' = g_idx (A ⊔ B') (A' ⊔ B') :=
    h_idx_congr le_sup_left le_sup_left (sup_le le_sup_left (le_sup_of_le_right le_sup_right)) (by
      rintro x ⟨h1, h2⟩
      obtain ⟨a, ha, b, hb, e⟩ := Submodule.mem_sup.1 h2
      have : x = a := h_sat_cancel hd (hA h1) (hA (hA' ha)) (zero_mem U₂) (hB (hB' hb))
        (by rw [add_zero, e])
      rw [this]; exact ha)
  have e2 : g_idx B B' = g_idx (A ⊔ B) (A ⊔ B') :=
    h_idx_congr le_sup_right le_sup_right (sup_le (le_sup_of_le_right le_sup_left) le_sup_left) (by
      rintro x ⟨h1, h2⟩
      obtain ⟨a, ha, b, hb, e⟩ := Submodule.mem_sup.1 h2
      have : x = b := h_sat_cancel hd' (hB h1) (hB (hB' hb)) (zero_mem U₁) (hA ha)
        (by rw [add_zero, ← e, add_comm])
      rw [this]; exact hb)
  rw [e1, e2]
  exact (g_idx_mul (sup_le_sup_right hA' B') (sup_le_sup_left hB' A)).symm
end Formalism.MainNotions.LatticeGluingRadicals
