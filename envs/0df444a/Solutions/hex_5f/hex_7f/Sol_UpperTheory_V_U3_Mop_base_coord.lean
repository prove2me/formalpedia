-- Prove2me | solution 1 for UpperTheory.V.U3.Mop.base_coord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:17:48.548131+00:00
-- url     : https://prove2.me/submissions/257fcde0-ce55-4dee-b211-9a7d6b8591c2

import Definitions.hex_af.hex_1c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_IsLocPres
import Definitions.hex_64.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_Graded
import Definitions.hex_c2.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueFixedPointOfAdicContraction
import Definitions.hex_74.hex_51.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_MopBase
import Theorems.hex_f4.hex_ca.Thm_UpperTheory_V_U3_Mop_emb_push
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix IsLocalRing UpperTheory.V.Alg
open UpperTheory UpperTheory.V UpperTheory.V.U3 UpperTheory.V.U3.Mop
namespace UpperTheory.V.U3.Mop
theorem _root_.solution {O G R : Type} [CommRing O] [Group G] [CommRing R] [Algebra O R] {η : G →* ℤˣ} {Ψ : G →* Oˣ}
    {r : G →* GG 3 R} {x : R →ₐ[O] O} (hx : push x r = r0 η Ψ) (g : G) (a b : Fin 3 ⊕ Fin 3) :
    x (emb (r g) a b - algebraMap O R (emb (r0 η Ψ g) a b)) = 0 := by
  rw [map_sub, AlgHom.commutes, ← emb_push, hx]
  exact sub_self _
end UpperTheory.V.U3.Mop
