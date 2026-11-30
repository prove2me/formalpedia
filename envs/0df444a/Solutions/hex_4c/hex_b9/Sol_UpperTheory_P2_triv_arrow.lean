-- Prove2me | solution 1 for UpperTheory.P2.triv_arrow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:45:52.063067+00:00
-- url     : https://prove2.me/submissions/ebb0368f-de94-4f83-abb0-fd53be54844a

import Definitions.hex_3c.hex_db.Def_Development_AutomorphicArithmetic_CupPullbacks_ConstCompSingle
import Definitions.hex_6d.hex_a8.Def_Development_AutomorphicArithmetic_CupPullbacks_TwoDefs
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
theorem _root_.solution {E : Spc} (s : Sx E p T) (t : Sx (PGL N) p T) (h : s.map (triv E N) = t.map (PGL.pr N))
    {i j : Fin (p + 1)} (f : i ⟶ j) : ((show ComposableArrows (Um N Γ(T, ⊤)) p from t).map f).1.1 = 1 := by
  have := CategoryTheory.Functor.congr_hom (F := (Functor.const _).obj (SingleObj.star (GL (Fin N) Γ(T, ⊤))))
    (G := (show ComposableArrows (Um N Γ(T, ⊤)) p from t) ⋙ Um.toGL N _) h f
  have h2 := this.symm
  simp at h2
  exact h2
end UpperTheory.P2
