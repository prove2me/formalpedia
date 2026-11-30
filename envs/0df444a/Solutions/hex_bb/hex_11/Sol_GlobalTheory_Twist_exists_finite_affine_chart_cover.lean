-- Prove2me | solution 1 for GlobalTheory.Twist.exists_finite_affine_chart_cover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T20:36:48.365568+00:00
-- url     : https://prove2.me/submissions/de4cdfab-171b-4379-ad0a-c3bb4707548e

import Mathlib
import Definitions.hex_7b.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_PreservesFiniteColimitsTwistFunctor
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_b3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RestrictPullbackIsoHomAppPullbackSections
import Definitions.hex_d4.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsResMEqMulSecOfEqZpowSec
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart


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
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LB (resG_resG resG_self)
open GlobalTheory
open GlobalTheory.Twist
variable {X : Scheme.{0}} {F : X.Modules} {L : LB X} {m n : ℤ}
namespace GlobalTheory.Twist
theorem _root_.solution (hL : L.IsLB) {W : X.Opens} (hW : IsCompact (W : Set X)) :
    ∃ (κ : Type) (_ : Finite κ) (T : κ → X.Opens) (c : κ → L.ι),
      (∀ a, IsAffineOpen (T a)) ∧ (∀ a, T a ≤ W) ∧ (∀ a, T a ≤ L.U (c a)) ∧ W ≤ iSup T := by
  have h : ∀ x : W, ∃ (T : X.Opens) (c : L.ι), IsAffineOpen T ∧ x.1 ∈ T ∧ T ≤ W ⊓ L.U c := fun x => by
    obtain ⟨i, hi⟩ := exists_chart hL x.1
    obtain ⟨T, hT, hx, hle⟩ := exists_isAffineOpen_mem_and_subset (U := W ⊓ L.U i) (x := x.1) ⟨x.2, hi⟩
    exact ⟨T, i, hT, hx, hle⟩
  choose T c hT hx hle using h
  obtain ⟨S, hS⟩ := hW.elim_finite_subcover (fun x => (T x : Set X)) (fun x => (T x).isOpen)
    fun y hy => Set.mem_iUnion.2 ⟨⟨y, hy⟩, hx _⟩
  refine ⟨S, inferInstance, fun a => T a, fun a => c a, fun a => hT a,
    fun a => (hle a).trans inf_le_left, fun a => (hle a).trans inf_le_right, fun y hy => ?_⟩
  obtain ⟨a, ha, h⟩ := Set.mem_iUnion₂.1 (hS hy)
  exact Opens.mem_iSup.2 ⟨⟨a, ha⟩, h⟩
end GlobalTheory.Twist
