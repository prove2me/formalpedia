-- Prove2me | solution 1 for Formalism.MainNotions.LatticeGluingRadicals.k_real
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:07:21.911346+00:00
-- url     : https://prove2.me/submissions/748b4cbe-5976-4b56-93ec-6ce0a6f30ebb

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
variable {T T' : ℕ}
variable {Λ : Submodule (𝓞 E) S.V} {g : ℕ}
variable {F : LFlag S r (T : E)} {F' F'' : LFlag S r (T' : E)} {β : S.V ≃ₗ[E] S.V}
namespace Formalism.MainNotions.LatticeGluingRadicals
theorem _root_.solution (Tr A B C Sx n a : ℝ) (hT : 0 ≤ Tr) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hS : 0 ≤ Sx)
    (hn : 0 ≤ n) (ha0 : 0 ≤ a) (ha : a ≤ A + B) (h1 : Tr * A ^ 2 = C ^ 2 * n) (h2 : Tr * B ^ 2 = Sx ^ 2 * n) :
    Tr * a ^ 2 ≤ (C + Sx) ^ 2 * n := by
  have h3 : (Tr * A * B) ^ 2 = (C * Sx * n) ^ 2 := by
    calc (Tr * A * B) ^ 2 = (Tr * A ^ 2) * (Tr * B ^ 2) := by ring
      _ = (C * Sx * n) ^ 2 := by rw [h1, h2]; ring
  have h4 : Tr * A * B = C * Sx * n :=
    (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).1 h3
  have h5 : a ^ 2 ≤ (A + B) ^ 2 := pow_le_pow_left₀ ha0 ha 2
  calc Tr * a ^ 2 ≤ Tr * (A + B) ^ 2 := mul_le_mul_of_nonneg_left h5 hT
    _ = Tr * A ^ 2 + Tr * B ^ 2 + 2 * (Tr * A * B) := by ring
    _ = (C + Sx) ^ 2 * n := by rw [h1, h2, h4]; ring
end Formalism.MainNotions.LatticeGluingRadicals
