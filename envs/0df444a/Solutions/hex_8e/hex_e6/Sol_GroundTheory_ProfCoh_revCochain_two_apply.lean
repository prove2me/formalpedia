-- Prove2me | solution 1 for GroundTheory.ProfCoh.revCochain_two_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T00:46:13.673622+00:00
-- url     : https://prove2.me/submissions/f956600a-ee15-4505-bdcc-61ab2cfbe054

import Mathlib
import Definitions.hex_58.hex_3e.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_CompactCupEqCompactCupRight
import Definitions.hex_2b.hex_29.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_IsDiscreteRepResHomCoindRes
import Definitions.hex_ea.hex_6c.Def_GroundTheory_TateCohomology_CupGraded
import Definitions.hex_5d.hex_4d.Def_GroundTheory_ProfiniteCohomology_Bridge
import Definitions.hex_95.hex_c1.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_ConeProduct
import Definitions.hex_92.hex_32.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_BaseReverse

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory GroundTheory.GroupCoh
universe u
variable {k G : Type u} [CommRing k] [Group G] {A : Rep.{u} k G}
namespace GroundTheory.ProfCoh
theorem _root_.solution (x : (Fin 2 → G) → A) (a b : G) :
    revCochain 2 x ![a, b] = -A.ρ (a * b) (x ![b⁻¹, a⁻¹]) := by
  rw [revCochain_apply]
  have e1 : Fin.partialProd (![a, b] : Fin 2 → G) (Fin.last 2) = a * b := by
    rw [show (Fin.last 2 : Fin 3) = (1 : Fin 2).succ from rfl, Fin.partialProd_succ,
      show ((1 : Fin 2).castSucc : Fin 3) = (0 : Fin 2).succ from rfl, Fin.partialProd_succ,
      Fin.castSucc_zero, Fin.partialProd_zero, one_mul]
    rfl
  have e2 : revInv (![a, b] : Fin 2 → G) = ![b⁻¹, a⁻¹] := by
    funext i
    fin_cases i <;> rfl
  rw [e1, e2, show GroundTheory.GroupCoh.triangle 2 = 3 from rfl]
  have : ((-1 : k) ^ 3) = -1 := by norm_num
  rw [this, neg_one_smul]
end GroundTheory.ProfCoh
