-- Prove2me | solution 1 for GlobalTheory.FormalPic.formalTwisting_ne_trivial
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:37:54.41202+00:00
-- url     : https://prove2.me/submissions/9da0dbf4-7c34-4e76-919d-e253b2273274

import Mathlib
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_e2.hex_16.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToNatLengthEqRangeAddRange
import Definitions.hex_30.hex_bb.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsFormOfEqRatioPowMul
import Definitions.hex_73.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FormalTwistingNeTrivial
import Theorems.hex_6f.hex_ca.Thm_GlobalTheory_FormalPic_level_fcls
import Theorems.hex_2b.hex_65.Thm_GlobalTheory_FormalPic_level_fpull
import Theorems.hex_d8.hex_a6.Thm_GlobalTheory_ProjSpace_Model_not_isGen_O1
import Theorems.hex_0d.hex_67.Thm_GlobalTheory_ProjSpace_O1_isLB
import Theorems.hex_02.hex_08.Thm_GlobalTheory_ProjSpace_baseChange_comp
import Theorems.hex_ec.hex_a8.Thm_GlobalTheory_ProjSpace_lbIso_pull_O1
import Theorems.hex_f8.hex_67.Thm_GlobalTheory_Vert_smallCls_eq_iff
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CechPic GlobalTheory.Vert
namespace GlobalTheory.FormalPic
variable {X : ℕ → Scheme.{0}} (i : ∀ e, X e ⟶ X (e + 1))
variable {i}
variable {Y Y' : Scheme.{0}} (q : ∀ e, X e ⟶ Y) (hq : ∀ e, i e ≫ q (e + 1) = q e)
section Projective
open GlobalTheory.ProjSpace
variable {R : Type} [CommRing R] (I : Ideal R) (N : ℕ)
end Projective
end GlobalTheory.FormalPic
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CechPic GlobalTheory.Vert
open GlobalTheory GlobalTheory.FormalPic
variable {X : ℕ → Scheme.{0}} (i : ∀ e, X e ⟶ X (e + 1))
variable {i}
variable {Y Y' : Scheme.{0}} (q : ∀ e, X e ⟶ Y) (hq : ∀ e, i e ≫ q (e + 1) = q e)
open GlobalTheory.ProjSpace
variable {R : Type} [CommRing R] (I : Ideal R) (N : ℕ)
theorem solution (hI : I ≠ ⊤) : fcls (formalTwistingSheaf I (N + 1)) ≠
    fpull (X := fun e => PSpace (R ⧸ I ^ (e + 1)) (N + 1)) (fun e => baseChange (N + 1) (Ideal.Quotient.mk (I ^ (e + 1))))
      (projTrans_comp I (N + 1)) 0 := by
  intro h
  have : Nontrivial (R ⧸ I ^ (0 + 1)) := Ideal.Quotient.nontrivial_iff.2 (by simpa using hI)
  have e := congrArg (level 0) h
  rw [level_fpull, level_fcls, map_zero] at e
  have e' := ((smallCls_eq_iff _ (O1_isLB _ _)).2 (lbIso_pull_O1 (N + 1) (Ideal.Quotient.mk (I ^ (0 + 1))))).symm.trans e
  obtain ⟨t, ht⟩ := (cls_eq_zero_iff _).1 ((smallPicEquiv _).symm.map_eq_zero_iff.1 e')
  exact Model.not_isGen_O1 t ht
