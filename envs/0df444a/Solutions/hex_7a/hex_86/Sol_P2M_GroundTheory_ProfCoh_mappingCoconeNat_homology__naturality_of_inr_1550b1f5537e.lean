-- Prove2me | solution 1 for P2M_GroundTheory_ProfCoh_mappingCoconeNat_homology__naturality_of_inr_1550b1f5537e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:58:31.703743+00:00
-- url     : https://prove2.me/submissions/eb76880e-a870-48cb-8b95-71df59e19784

import Mathlib
import Definitions.hex_d9.hex_f1.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_ConeMap
import Definitions.hex_bb.hex_d8.Def_GroundTheory_ProfiniteCohomology_MackeyFormula_ConeHomotopy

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
open CategoryTheory Limits
universe u
variable {k : Type u} [CommRing k]
open GroundTheory.ProfCoh.mappingCoconeNat
variable {K L K' L' : CochainComplex (ModuleCat.{u} k) ℕ} {f : K ⟶ L} {f' : K' ⟶ L'}
  {α : K ⟶ K'} {β : L ⟶ L'}
open HomologicalComplex
namespace GroundTheory.ProfCoh.mappingCoconeNat
theorem _root_.solution (Φ : mappingCoconeNat f ⟶ mappingCoconeNat f')
    (hinr : inr f ≫ Φ = shiftNegOneMap β ≫ inr f') (n : ℕ) :
    homologyδ f n ≫ homologyMap Φ (n + 1) = homologyMap β n ≫ homologyδ f' n := by
  rw [homologyδ, homologyδ, Category.assoc, ← homologyMap_comp, hinr, homologyMap_comp,
    shiftNegOneHomologyHom_naturality_assoc]
end GroundTheory.ProfCoh.mappingCoconeNat
