-- Prove2me | solution 1 for Formalism.MainNotions.LatticeGluingRadicals.j_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T13:04:19.065206+00:00
-- url     : https://prove2.me/submissions/bb0deb22-eafc-46de-9b05-d5d3c0702e3d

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
import Theorems.hex_21.hex_75.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_sup_orth_top
import Theorems.hex_9d.hex_3b.Thm_Formalism_MainNotions_LatticeGluingRadicals_h_aniso_nd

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
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
namespace Formalism.MainNotions.LatticeGluingRadicals
theorem _root_.solution {Hs Θ : Submodule E S.V} (hΘ : Θ ≤ Hs) (han : ∀ x ∈ Hs, S.hT x x = 0 → x = 0) :
    Θ ⊔ (Hs ⊓ orth S Θ) = Hs ∧ Θ ⊓ (Hs ⊓ orth S Θ) = ⊥ := by
  have haniso : Θ ⊓ orth S Θ = ⊥ := h_aniso_nd han hΘ
  refine ⟨?_, ?_⟩
  · rw [inf_comm, ← sup_inf_assoc_of_le _ hΘ, c_sup_orth_top Θ haniso, top_inf_eq]
  · rw [eq_bot_iff, ← haniso]
    exact fun x hx => ⟨hx.1, hx.2.2⟩
end Formalism.MainNotions.LatticeGluingRadicals
