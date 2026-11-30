-- Prove2me | solution 1 for ModelDimension.Near.IsBas.comb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:22:42.594287+00:00
-- url     : https://prove2.me/submissions/f794a13b-975a-46cb-b91d-8ea5fe3986ba

import Mathlib
import Definitions.hex_9c.hex_41.Def_Formalism_LocalToGlobal_ProjectiveLattices_VAtVNeBot
import Definitions.hex_af.hex_e7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_LiePush
import Definitions.hex_00.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_OneArc
import Definitions.hex_09.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_LieCombBaseChange
import Definitions.hex_46.hex_99.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_IsEigenvectorIffLieBasisCoordinates
import Definitions.hex_ec.hex_46.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_CombComb
import Theorems.hex_4c.hex_d6.Thm_ModelDimension_Near_comb_comb
import Theorems.hex_12.hex_55.Thm_ModelDimension_Near_gc_iff
import Theorems.hex_61.hex_69.Thm_ModelDimension_Near_exists_lift
import Theorems.hex_ee.hex_78.Thm_ModelDimension_Near_GC_over
import Theorems.hex_15.hex_12.Thm_GlobalTheory_Reg_VecEig_isLieComb_iff_comb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ModelDimension ModelDimension.Near
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Chart (dualMapR)
open scoped CategoryTheory.Obj
variable {X X' : Scheme.{0}} {R R' : Type} [CommRing R] [CommRing R']
variable {G : Over X} [GrpObj G] {G' : Over X'} [GrpObj G'] {f : X' ⟶ X} {φ : G'.left ⟶ G.left}
variable [IsCommMonObj G] {x : Sp R ⟶ X} {n : ℕ} {V : Fin n → (Sp (DualNumber R) ⟶ G.left)}
omit [IsCommMonObj G]
namespace ModelDimension.Near
namespace IsBas
theorem _root_.solution (hV : IsBas G x V) {r : ℕ} {w : Fin r → (Sp (DualNumber R) ⟶ G.left)}
    {u : Matrix (Fin n) (Fin r) R} (hu : ∀ i, GC G x V (fun j => u j i) (w i)) {a : Fin r → R}
    {w' : Sp (DualNumber R) ⟶ G.left} (ha : GC G x w a w') : GC G x V (u.mulVec a) w' := by
  obtain ⟨A, _, _, φ, h, v, hv, hB⟩ := hV
  obtain rfl : (fun j => (v j).left ≫ φ) = V := funext hv
  choose w₁ hw₁ using fun i => exists_lift h (hu i).over
  obtain rfl : (fun j => (w₁ j).left ≫ φ) = w := funext hw₁
  obtain ⟨w₂, rfl⟩ := exists_lift h ha.over
  have e1 : w₁ = fun i => GlobalTheory.Reg.VecEig.comb v fun j => u j i :=
    funext fun i => (GlobalTheory.Reg.VecEig.isLieComb_iff_comb _ _ _).1 ((gc_iff h _ _ _).2 (hu i))
  have e2 := (GlobalTheory.Reg.VecEig.isLieComb_iff_comb _ _ _).1 ((gc_iff h _ _ _).2 ha)
  rw [e1, comb_comb hB.1] at e2
  exact (gc_iff h _ _ _).1 ((GlobalTheory.Reg.VecEig.isLieComb_iff_comb _ _ _).2 e2)
end IsBas
end ModelDimension.Near
