-- Prove2me | solution 1 for GlobalTheory.Mean4O.GeomPt.push_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T08:56:59.909533+00:00
-- url     : https://prove2.me/submissions/7ca762d7-1a3d-41ec-9c84-bd8ba23758c7

import Mathlib
import Definitions.hex_e8.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NefFibOfIsNef
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_28.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqOfSpecializesOfFinite
import Theorems.hex_86.hex_2e.Thm_GlobalTheory_HermLB_IsArithHeight_closedPoint
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.WeightThresholdDefs GlobalTheory.ArInt GlobalTheory.Mean4
noncomputable section
open GlobalTheory GlobalTheory.Mean4O
attribute [instance] ArMod.ring ArMod.int
variable {k : Type} [CommRing k] {X X' : Scheme.{0}} {p : X ⟶ Sp k} {q : X' ⟶ Sp k} {ι : k →+* AlgebraicClosure ℚ}
namespace GlobalTheory.Mean4O
namespace GeomPt
theorem _root_.solution (π : X' ⟶ X) (hπ : π ≫ p = q) [Surjective π] [LocallyOfFiniteType π] :
    Function.Surjective (GeomPt.push (ι := ι) π hπ) := fun z => by
  let s := Limits.pullback.snd π z.1
  have : JacobsonSpace ↥(Limits.pullback π z.1) := LocallyOfFiniteType.jacobsonSpace s
  obtain ⟨w, -⟩ := s.surjective (IsLocalRing.closedPoint _)
  obtain ⟨x, -, hx⟩ := nonempty_inter_closedPoints (X := ↥(Limits.pullback π z.1)) ⟨w, Set.mem_univ w⟩
    isOpen_univ.isLocallyClosed
  obtain ⟨u, hu⟩ := (pointEquivClosedPoint s).symm ⟨x, hx⟩
  have e : (u ≫ Limits.pullback.fst π z.1) ≫ π = z.1 := by
    rw [Category.assoc, Limits.pullback.condition, ← Category.assoc, hu, Category.id_comp]
  exact ⟨⟨u ≫ Limits.pullback.fst π z.1, by rw [← hπ, ← Category.assoc, e, z.2]⟩, Subtype.ext e⟩
end GeomPt
end GlobalTheory.Mean4O
