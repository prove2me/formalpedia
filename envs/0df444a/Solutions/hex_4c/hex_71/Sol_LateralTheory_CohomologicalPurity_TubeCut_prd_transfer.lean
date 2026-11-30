-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.TubeCut.prd_transfer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:39:23.286322+00:00
-- url     : https://prove2.me/submissions/80dbadb9-d0ff-4b32-87d4-c27e708bf4e8

import Definitions.hex_a9.hex_41.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTubeCut
import Definitions.hex_1f.hex_00.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPrdRingPf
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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut
namespace LateralTheory.CohomologicalPurity.TubeCut
theorem _root_.solution (hAN : LeafActNat) (a6 : DivisorNaturality) {d q : ℕ} [NeZero q] {A' C : Type} [CommRing A'] [CommRing C]
    (IA : Ideal A') (K : Ideal C) (m : A' →+* C) (hm : off C K ≤ Spec.map (CommRingCat.ofHom m) ⁻¹ᵁ off A' IA)
    (cA : Hs q (opn (off A' IA)) (2 * d) d) (cC : Hs q (opn (off C K)) (2 * d) d)
    (hcl : Hs.pull q (opnMap (Spec.map (CommRingCat.ofHom m)) (off C K) (off A' IA) hm) _ _ cA = cC)
    (hexc : Exc q (opnMap (Spec.map (CommRingCat.ofHom m)) (off C K) (off A' IA) hm))
    (hpull : ∀ n i : ℤ, Function.Bijective (pull _ (spMap m) (tw q i) n))
    (hC : ∀ n i : ℤ, Function.Bijective fun b : Ht q (sp C) n i => Hs.act q (P := opn (off C K)) b cC)
    (n i : ℤ) : Function.Bijective fun a : Ht q (sp A') n i => Hs.act q (P := opn (off A' IA)) a cA := by
  refine (Function.Bijective.of_comp_iff' (hexc _ _) _).1 ?_
  have e : (⇑(Hs.pull q (opnMap (Spec.map (CommRingCat.ofHom m)) (off C K) (off A' IA) hm) (n + 2 * d) (i + d)) ∘
      fun a : Ht q (sp A') n i => Hs.act q (P := opn (off A' IA)) a cA) =
      (fun b : Ht q (sp C) n i => Hs.act q (P := opn (off C K)) b cC) ∘ ⇑(pull _ (spMap m) (tw q i) n) := by
    funext a
    simp only [Function.comp]
    have e2 := hAN a6 q _ _ (opnMap (Spec.map (CommRingCat.ofHom m)) (off C K) (off A' IA) hm) n (2 * d) i d a cA
    rw [hcl] at e2
    exact e2
  rw [e]; exact (hC n i).comp (hpull n i)
end LateralTheory.CohomologicalPurity.TubeCut
