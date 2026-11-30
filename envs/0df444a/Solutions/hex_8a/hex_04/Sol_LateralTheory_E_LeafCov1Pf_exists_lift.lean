-- Prove2me | solution 1 for LateralTheory.E.LeafCov1Pf.exists_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:53:20.103817+00:00
-- url     : https://prove2.me/submissions/cfa0c926-c02f-4b91-8766-c279ef87b6ca

import Definitions.hex_60.hex_1a.Def_Development_EtaleCohomology_EtaleSheaves_LeafExcRingOf
import Definitions.hex_23.hex_6a.Def_Development_EtaleCohomology_EtaleSheaves_LeafCov1Of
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
open CategoryTheory Limits AlgebraicGeometry Opposite
open LateralTheory LateralTheory.E LateralTheory.E.LeafCov1Pf
open LateralTheory.E.t_E6Cut LateralTheory.E.LeafExcRingPf
namespace LateralTheory.E.LeafCov1Pf
theorem _root_.solution {B W : Type} [CommRing B] [CommRing W] (α : B →+* W) (I : Ideal B)
    (hQ : QIso α I) (p : Ideal B) [hp : p.IsPrime] (hI : I ≤ p) :
    ∃ q : Ideal W, q.IsPrime ∧ q.comap α = p := by
  let e := RingEquiv.ofBijective _ hQ
  let f : W →+* B ⧸ I := (e.symm : W ⧸ I.map α →+* B ⧸ I).comp (Ideal.Quotient.mk (I.map α))
  have hf : f.comp α = Ideal.Quotient.mk I := by
    ext b
    simp only [f, RingHom.comp_apply, RingHom.coe_coe]
    rw [RingEquiv.symm_apply_eq]
    rfl
  have hpb : (p.map (Ideal.Quotient.mk I)).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact hI)
  refine ⟨(p.map (Ideal.Quotient.mk I)).comap f, Ideal.comap_isPrime _ _, ?_⟩
  rw [Ideal.comap_comap, hf, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
    ← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
  exact sup_eq_left.2 hI
end LateralTheory.E.LeafCov1Pf
