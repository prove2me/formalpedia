-- Prove2me | solution 1 for Formalism.MainNotions.LatticeGluingRadicals.g_hU_nondeg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T12:51:51.808102+00:00
-- url     : https://prove2.me/submissions/768c805b-ed0b-4b89-bcb6-187dcec3de2e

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
import Theorems.hex_9e.hex_71.Thm_Formalism_MainNotions_LatticeGluingRadicals_p_mem_orth
import Theorems.hex_4b.hex_12.Thm_Formalism_MainNotions_LatticeGluingRadicals_p_symm_zero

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
theorem _root_.solution (U : Submodule E S.V) (hU : U ⊓ orth S U = ⊥) : (g_hU S U).Nondegenerate := by
  have key : ∀ y : U, (∀ x : U, S.hT x y = 0) → y = 0 := by
    intro y hy
    have : (y : S.V) ∈ U ⊓ orth S U := ⟨y.2, p_mem_orth.2 fun x hx => hy ⟨x, hx⟩⟩
    rw [hU, Submodule.mem_bot] at this
    exact Subtype.ext this
  refine ⟨?_, ?_⟩
  · intro x hx
    exact key x fun y => p_symm_zero S (hx y)
  · intro y hy
    exact key y hy
end Formalism.MainNotions.LatticeGluingRadicals
