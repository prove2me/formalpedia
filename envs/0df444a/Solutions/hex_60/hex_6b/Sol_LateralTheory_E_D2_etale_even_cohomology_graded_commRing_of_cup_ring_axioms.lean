-- Prove2me | solution 1 for LateralTheory.E.D2.etale_even_cohomology_graded_commRing_of_cup_ring_axioms
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:53:35.859259+00:00
-- url     : https://prove2.me/submissions/003549c0-8b2c-44f6-8df9-8fea84fd43f0

import Definitions.hex_c5.hex_13.Def_Development_EtaleCohomology_EtaleSheaves_InstCommRingR
import Definitions.hex_24.hex_2b.Def_Development_EtaleCohomology_EtaleSheaves_EtaleEvenCohomologyGradedCommRingOfCupRingAxioms
import Theorems.hex_5a.hex_dd.Thm_LateralTheory_E_D2_RingPf_mapOf_of
import Theorems.hex_6b.hex_61.Thm_GlobalTheory_EtC_cpow_succ
import Theorems.hex_0f.hex_f6.Thm_GlobalTheory_EtC_cpow_zero
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.D2
open RingPf
namespace LateralTheory.E.D2
theorem _root_.solution (hn : DivisorNaturality) (hr : DivisorRingCompatibility) : LeafRing := by
  intro q _
  exact ⟨{
    R := fun E _ => DirectSum ℕ (A q E)
    ring := fun E h => ringOf hr E h
    ι := fun {E} _ k => DirectSum.of (A q E) k
    π := fun {E} _ k => projOf E k
    map := fun f h h' => mapOf hn hr f h h'
    π_ι := fun {E} _ k a => by
      show (DirectSum.of (A q E) k a) k = a
      exact DirectSum.of_eq_same (β := A q E) k a
    ι_one := fun {E} _ => rfl
    ι_mul := fun {E} h k l a b => by
      letI := gcr hr h
      exact (DirectSum.of_mul_of (A := A q E) a b).symm
    ι_cpow := fun {E} h k x => by
      letI := gcr hr h
      induction k with
      | zero => rw [pow_zero, cpow_zero]; rfl
      | succ k ih =>
        rw [pow_succ, ← ih, cpow_succ]
        show _ = DirectSum.of (A q E) k _ * DirectSum.of (A q E) 1 _
        rw [DirectSum.of_mul_of]
        congr 1
    map_ι := fun {E E'} f h h' k a => by
      exact mapOf_of hn hr f h h' k a
    π_map := fun {E E'} f h h' k r => by
      letI := gcr hr h; letI := gcr hr h'
      induction r using DirectSum.induction_on with
      | zero => simp only [map_zero]
      | of j a =>
        show projOf E k (mapOf hn hr f h h' (DirectSum.of (A q E') j a)) = _
        rw [mapOf_of]
        show (DirectSum.of (A q E) j (pull (ZMod q) f _ _ a)) k = pull (ZMod q) f _ _ ((DirectSum.of (A q E') j a) k)
        by_cases hjk : j = k
        · subst hjk; rw [DirectSum.of_eq_same, DirectSum.of_eq_same]
        · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hjk), DirectSum.of_eq_of_ne _ _ _ (Ne.symm hjk), map_zero]
      | add x y hx hy => simp only [map_add, hx, hy] }⟩
end LateralTheory.E.D2
