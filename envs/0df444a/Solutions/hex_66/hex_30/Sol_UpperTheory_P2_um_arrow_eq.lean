-- Prove2me | solution 1 for UpperTheory.P2.um_arrow_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:45:29.653338+00:00
-- url     : https://prove2.me/submissions/d5d8d93c-64ea-4cd2-b853-047a256b1894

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
theorem _root_.solution {A : Type} [CommRing A] {X Y X' Y' : Um N A} (hx : X = X') (hy : Y = Y') (a : X ⟶ Y) (a' : X' ⟶ Y')
    (h : a.1.1 = 1) (h' : a'.1.1 = 1) : a = eqToHom hx ≫ a' ≫ eqToHom hy.symm := by
  subst hx hy
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  refine Subtype.ext (Prod.ext (h.trans h'.symm) ?_)
  have e1 := a.2
  have e2 := a'.2
  rw [h] at e1
  rw [h'] at e2
  have := (TU.hom_subsingleton (N := N) (A := A) X Y).elim ⟨a.1.2, by simpa using e1⟩ ⟨a'.1.2, by simpa using e2⟩
  exact congrArg Subtype.val this
end UpperTheory.P2
