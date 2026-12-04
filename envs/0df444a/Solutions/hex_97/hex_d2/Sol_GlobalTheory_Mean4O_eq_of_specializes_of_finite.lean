-- Prove2me | solution 1 for GlobalTheory.Mean4O.eq_of_specializes_of_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T08:57:11.286538+00:00
-- url     : https://prove2.me/submissions/40843d36-8708-47ef-a361-85dd96ff16ca

import Mathlib
import Definitions.hex_e8.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NefFibOfIsNef
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_28.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqOfSpecializesOfFinite
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_86.hex_2e.Thm_GlobalTheory_HermLB_IsArithHeight_closedPoint
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_44.hex_17.Thm_ReciprocityTheory_AnForm_R_WData_isEmbedding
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
variable {X Y : Scheme.{0}}
namespace GlobalTheory.Mean4O
theorem _root_.solution (f : X ⟶ Y) [LocallyOfFiniteType f] {x w : X} (h : x ⤳ w) (e : f w = f x)
    (hf : (f.residueFieldMap x).hom.Finite) : x = w := by
  let g : Spec (X.residueField x) ⟶ f.fiber (f x) := Limits.pullback.lift (X.fromSpecResidueField x)
    (Spec.map (f.residueFieldMap x)) (f.SpecMap_residueFieldMap_fromSpecResidueField x).symm
  have h₁ : g ≫ f.fiberι (f x) = X.fromSpecResidueField x := Limits.pullback.lift_fst _ _ _
  have h₂ : g ≫ f.fiberToSpecResidueField (f x) = Spec.map (f.residueFieldMap x) := Limits.pullback.lift_snd _ _ _
  have : LocallyOfFiniteType (f.fiberToSpecResidueField (f x)) :=
    inferInstanceAs (LocallyOfFiniteType (Limits.pullback.snd _ _))
  have : JacobsonSpace (f.fiber (f x)) := LocallyOfFiniteType.jacobsonSpace (f.fiberToSpecResidueField (f x))
  have : IsFinite (g ≫ f.fiberToSpecResidueField (f x)) := h₂ ▸ (IsFinite.SpecMap_iff _).2 hf
  have : LocallyOfFiniteType g := locallyOfFiniteType_of_comp g (f.fiberToSpecResidueField (f x))
  let o : Spec (X.residueField x) := IsLocalRing.closedPoint _
  have hc : IsClosed {g o} := g.closePoints_subset_preimage_closedPoints (IsLocalRing.isClosed_singleton_closedPoint _)
  have hx : f.fiberι (f x) (g o) = x := by
    rw [← Scheme.Hom.comp_apply, h₁, Scheme.fromSpecResidueField_apply]
  obtain ⟨w', hw⟩ : w ∈ Set.range (f.fiberι (f x)) := by rw [Scheme.Hom.range_fiberι]; exact e
  have hs : g o ⤳ w' := (f.fiberι (f x)).isEmbedding.isInducing.specializes_iff.1 (by rwa [hx, hw])
  rw [← hx, ← hw, (hs.mem_closed hc rfl : w' = g o)]
end GlobalTheory.Mean4O
