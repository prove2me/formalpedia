-- Prove2me | solution 1 for P2M_GlobalTheory_IndefiniteRowSideFullHecke_RigidAdjointFrameLaws_comp_lam__d87b039090dc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T17:14:57.441711+00:00
-- url     : https://prove2.me/submissions/9373e47e-7539-4f90-94d8-e5b11b86dbe4

import Mathlib
import Definitions.hex_c7.hex_49.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_JetChartLaws
import Definitions.hex_dc.hex_d0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_CubicalStructures_CubicalPullBaseChangeSt
import Definitions.hex_4d.hex_58.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_SymmetricAdjointUnits

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.RigidAdjointFrameLaws
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.JetChartLaws
variable {X₀ : Scheme.{0}} {S : Type} [CommRing S]
variable (G : Over X₀) [GrpObj G] [IsCommMonObj G]
variable (x : Sp S ⟶ X₀) {d : ℕ}
variable {G x}
namespace GlobalTheory.IndefiniteRowSideFullHecke.RigidAdjointFrameLaws
theorem _root_.solution {T T' : Over X₀} (h : T' ⟶ T) (p : Fin 2 → (T ⟶ G)) (I : ULift.{0} (Finset (Fin 2))) :
    h.left ≫ lamφ G p I = lamφ G (fun k => h ≫ p k) I := by
  simp only [lamφ, psum]
  rw [foldr_padd_pre, Over.comp_left]
end GlobalTheory.IndefiniteRowSideFullHecke.RigidAdjointFrameLaws
