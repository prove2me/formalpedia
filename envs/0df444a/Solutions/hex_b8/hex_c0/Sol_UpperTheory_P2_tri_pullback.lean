-- Prove2me | solution 1 for UpperTheory.P2.tri_pullback
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:59:29.399704+00:00
-- url     : https://prove2.me/submissions/0cd41358-d901-402a-b958-7fabc0a01fcd

import Definitions.hex_3c.hex_db.Def_Development_AutomorphicArithmetic_CupPullbacks_ConstCompSingle
import Definitions.hex_6d.hex_a8.Def_Development_AutomorphicArithmetic_CupPullbacks_TwoDefs
import Theorems.hex_04.hex_11.Thm_UpperTheory_P2_map_comp
import Theorems.hex_0a.hex_af.Thm_UpperTheory_P2_isPullback_of_sx
import Theorems.hex_f9.hex_cf.Thm_UpperTheory_P2_prod_sx_ext
import Theorems.hex_ca.hex_b7.Thm_UpperTheory_P2_prod_sx_mk
import Theorems.hex_4c.hex_b9.Thm_UpperTheory_P2_triv_arrow
import Theorems.hex_66.hex_30.Thm_UpperTheory_P2_um_arrow_eq
import Theorems.hex_e5.hex_0c.Thm_UpperTheory_P2_tri_w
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
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC UpperTheory.Pbf
noncomputable section
open UpperTheory UpperTheory.P2
variable {N p : ℕ} {T : Scheme.{0}}
namespace UpperTheory.P2
theorem _root_.solution (E : Spc) (N : ℕ) :
    IsPullback (prod.fst : E ⨯ Dv N ⟶ E) (prod.snd ≫ Dv.toPGL N) (triv E N) (PGL.pr N) := by
  refine isPullback_of_sx (tri_w E N) ?_ ?_
  · intro p T x y h1 h2
    refine prod_sx_ext h1 (vx_ext fun k => ?_)
    exact congrArg (fun z => vxP z k) h2
  · intro p T s t h
    have hp : ∀ i j : Fin (p + 1), ∃ u : Γ(T, ⊤)ˣ, (vxP t i).1 = (u : Γ(T, ⊤)) • (vxP t j).1 := by
      have key : ∀ i j : Fin (p + 1), i ≤ j → ∃ u : Γ(T, ⊤)ˣ, (vxP t i).1 = (u : Γ(T, ⊤)) • (vxP t j).1 := by
        intro i j hij
        let a := (show ComposableArrows (Um N Γ(T, ⊤)) p from t).map (homOfLE hij)
        refine ⟨a.1.2, ?_⟩
        have := a.2
        rw [triv_arrow s t h (homOfLE hij)] at this
        have h3 : ((show ComposableArrows (Um N Γ(T, ⊤)) p from t).obj i).1 = ((a.1.2 : Γ(T, ⊤)ˣ) : Γ(T, ⊤)) • ((show ComposableArrows (Um N Γ(T, ⊤)) p from t).obj j).1 := by simpa using this
        exact h3
      intro i j
      rcases le_total i j with hij | hij
      · exact key i j hij
      · obtain ⟨u, hu⟩ := key j i hij
        refine ⟨u⁻¹, ?_⟩
        rw [hu, smul_smul, Units.inv_mul, one_smul]
    obtain ⟨x, h1, h2⟩ := prod_sx_mk s (Dv.mk (vxP t) hp)
    refine ⟨x, h1, ?_⟩
    rw [map_comp, h2]
    refine CategoryTheory.Functor.ext (fun _ => rfl) (fun i j f => ?_)
    exact um_arrow_eq rfl rfl _ _ rfl (triv_arrow s t h f)
end UpperTheory.P2
