-- Prove2me | solution 1 for LateralTheory.E.LeafRelPf.core_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:33:36.064136+00:00
-- url     : https://prove2.me/submissions/a1a892a8-a4ad-42f4-88ed-202bfc7760d3

import Definitions.hex_91.hex_4f.Def_Development_EtaleCohomology_EtaleSheaves_LeafChartRing
import Definitions.hex_18.hex_69.Def_Development_EtaleCohomology_EtaleSheaves_LeafRelPf
import Theorems.hex_c9.hex_f6.Thm_P2M_LateralTheory_E_LeafRelPf___desc__574c0f439471
import Theorems.hex_50.hex_2f.Thm_LateralTheory_E_LeafRelPf_desc_zero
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
open CategoryTheory Limits CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafRelPf
universe v u
variable {C : Type u} [Category.{v} C] [Preadditive C] {A B : CochainComplex C ℤ} (φ : A ⟶ B)
  [HomologicalComplex.HasHomotopyCofiber φ] (M : CochainComplex C ℤ)
namespace LateralTheory.E.LeafRelPf
theorem _root_.solution (d p : ℤ) (hp : p + 1 = d)
    (hE : ∀ z : Cochain (mappingCone φ) M d, δ d (d + 1) z = 0 → ∃ y : Cochain (mappingCone φ) M p, δ p d y = z)
    (b : Cochain B M d) (hb : δ d (d + 1) b = 0) (g : Cochain A M p)
    (hg : δ p d g = (Cochain.ofHom φ).comp b (zero_add d)) : ∃ y : Cochain B M p, δ p d y = b := by
  obtain ⟨y, hy⟩ := hE (mappingCone.descCochain φ (-((d + 1).negOnePow • g)) b hp) (by
    rw [δ_desc' _ _ _ _ _ _ rfl]
    simp [hb, hg, desc_zero])
  refine ⟨(Cochain.ofHom (mappingCone.inr φ)).comp y (zero_add p), ?_⟩
  rw [δ_ofHom_comp, hy, mappingCone.inr_descCochain]
end LateralTheory.E.LeafRelPf
