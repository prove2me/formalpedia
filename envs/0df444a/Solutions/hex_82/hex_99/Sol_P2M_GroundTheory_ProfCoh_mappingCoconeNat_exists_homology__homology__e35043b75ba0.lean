-- Prove2me | solution 1 for P2M_GroundTheory_ProfCoh_mappingCoconeNat_exists_homology__homology__e35043b75ba0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T15:28:26.100272+00:00
-- url     : https://prove2.me/submissions/600a5a1c-59c2-44fd-9f8b-f388c16ce7a5

import Mathlib
import Definitions.hex_c5.hex_7a.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_Pairing
import Definitions.hex_b0.hex_6e.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_ShiftNegOneHomologyIsoSymmHom
import Definitions.hex_1d.hex_72.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_ConePairing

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
open GroundTheory.ProfCoh.LeibnizPairing
namespace GroundTheory.ProfCoh.LeibnizPairing
namespace _root_.GroundTheory.ProfCoh.mappingCoconeNat
theorem _root_.solution
    {K L : CochainComplex (ModuleCat.{u} k) ℕ} (f : K ⟶ L) (r : ℕ) (c : L.cycles r) :
    ∃ c' : (mappingCoconeNat f).cycles (r + 1),
      (mappingCoconeNat.homologyδ f r).hom ((L.homologyπ r).hom c) =
        ((mappingCoconeNat f).homologyπ (r + 1)).hom c' ∧
      ((mappingCoconeNat f).iCycles (r + 1)).hom c' =
        (((0 : K.X (r + 1)), shiftNegOneSucc L r ((L.iCycles r).hom c)) :
          K.X (r + 1) × shiftNegOneX L (r + 1)) := by
  let w := ((shiftNegOne L).liftCycles (L.iCycles r ≫ shiftNegOneSuccHom L r) (r + 1 + 1)
    (CochainComplex.next ℕ (r + 1)) (iCycles_shiftNegOneSuccHom_d L r)).hom c
  refine ⟨(HomologicalComplex.cyclesMap (mappingCoconeNat.inr f) (r + 1)).hom w, ?_, ?_⟩
  · change (HomologicalComplex.homologyMap (mappingCoconeNat.inr f) (r + 1)).hom
      ((shiftNegOneHomologyHom L r).hom ((L.homologyπ r).hom c)) = _
    rw [hom_apply_hom_apply_of_comp_eq (homologyπ_shiftNegOneHomologyHom L r) c]
    exact homologyMap_homologyπ_apply _ _ _
  · rw [iCycles_cyclesMap_apply,hom_apply_hom_apply_of_comp_eq ((shiftNegOne L).liftCycles_i _ _ _ _) c]
    rfl
end _root_.GroundTheory.ProfCoh.mappingCoconeNat
end GroundTheory.ProfCoh.LeibnizPairing
