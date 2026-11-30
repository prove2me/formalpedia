-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.TubeCut.SumCut.HKSumPf.ext_cochain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:44:52.063977+00:00
-- url     : https://prove2.me/submissions/5247ec31-421e-4ed1-ba01-ae234d1fa6db

import Definitions.hex_1e.hex_24.Def_Development_EtaleCohomology_CohomologicalPurity_LeafSumPf
import Definitions.hex_b6.hex_0c.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHKSumPf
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
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut LateralTheory.CohomologicalPurity.TubeCut.SumCut LateralTheory.CohomologicalPurity.TubeCut.SumCut.HKSumPf
variable {R : Type} [CommRing R] {A : Type} {K : A → Cx R} {c : Cofan K}
variable {L : Cx R} {n : ℤ}
namespace LateralTheory.CohomologicalPurity.TubeCut.SumCut.HKSumPf
theorem _root_.solution (hc : IsColimit c) {z₁ z₂ : Cochain c.pt L n}
    (h : ∀ a, (Cochain.ofHom (c.inj a)).comp z₁ (zero_add n) = (Cochain.ofHom (c.inj a)).comp z₂ (zero_add n)) :
    z₁ = z₂ := by
  refine Cochain.ext _ _ fun p q hpq => ?_
  refine (hcp hc p).hom_ext fun ⟨a⟩ => ?_
  have := congrArg (fun z => z.v p q hpq) (h a)
  simp only [Cochain.zero_cochain_comp_v, Cochain.ofHom_v] at this
  exact this
end LateralTheory.CohomologicalPurity.TubeCut.SumCut.HKSumPf
