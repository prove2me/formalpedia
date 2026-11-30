-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.AddBlock.coordTie_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:05:32.887709+00:00
-- url     : https://prove2.me/submissions/6b5a5fe2-3b8e-4188-9424-cd5f029e961b

import Mathlib
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_d7.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Metric
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_0b.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordsProductRefinement
import Theorems.hex_36.hex_05.Thm_GlobalTheory_CompanionTheory_Ar_AddBlock_val_mem
import Theorems.hex_60.hex_09.Thm_GlobalTheory_CompanionTheory_Ar_AddBlock_mem_regAt_gen
import Theorems.hex_d6.hex_78.Thm_GlobalTheory_CompanionTheory_Ar_AddBlock_mem_chartOpen
import Theorems.hex_0c.hex_ca.Thm_GlobalTheory_CompanionTheory_Ar_AddBlock_chartOpen_affine
import Theorems.hex_62.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_AddBlock_mem_of_regular
import Theorems.hex_7f.hex_0c.Thm_GlobalTheory_CompanionTheory_Ar_AddBlock_inChart_of_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.AddBlock
open TopologicalSpace Opposite
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X)
variable {ξ}
namespace GlobalTheory.CompanionTheory.Ar.AddBlock
theorem _root_.solution {o : Type} [CommRing o] [Algebra o Ω] {κ κ' : Type} [Finite κ'] {x : κ → Ω}
    {s : κ' → Ω} (hx : CoordTie o ξ x) (hs : ∀ p : Cpt ξ, ∃ i, InChart ξ s i p) {T : Type}
    (z : T → Ω) (u : T → κ) (v : T → κ') (hz : ∀ q, z q = x (u q) * s (v q))
    (hsurj : ∀ c i, ∃ q, u q = c ∧ v q = i) : CoordTie o ξ z := by
  have hratio : ∀ q q', z q' / z q = x (u q') / x (u q) * (s (v q') / s (v q)) := fun q q' => by
    rw [hz, hz, mul_div_mul_comm]
  have hchart : ∀ (q : T) (p : Cpt ξ), InChart ξ z q p →
      InChart ξ x (u q) p ∧ InChart ξ s (v q) p := by
    intro q p ⟨h0, h⟩
    rw [hz] at h0
    refine inChart_of_mul (hx.cover p) (hs p) (left_ne_zero_of_mul h0) (right_ne_zero_of_mul h0)
      fun c' i' => ?_
    obtain ⟨q', rfl, rfl⟩ := hsurj c' i'
    rw [← hratio]
    exact h q'
  have hchart' : ∀ (q : T) (p : Cpt ξ), InChart ξ x (u q) p → InChart ξ s (v q) p →
      InChart ξ z q p := by
    intro q p ⟨h1, h2⟩ ⟨h3, h4⟩
    refine ⟨by rw [hz]; exact mul_ne_zero h1 h3, fun q' => ?_⟩
    rw [hratio]
    exact mul_mem (h2 _) (h4 _)
  have hne : ∀ q, z q ≠ 0 → x (u q) ≠ 0 ∧ s (v q) ≠ 0 := fun q h => by
    rw [hz] at h
    exact ⟨left_ne_zero_of_mul h, right_ne_zero_of_mul h⟩

  have hdata : ∀ q, z q ≠ 0 → ∃ (U : X.Opens) (hξ : genPt ξ ∈ U), IsAffineOpen U ∧
      (∀ q' ∈ U, genPt ξ ⤳ q') ∧ ∀ q' : X, q' ∈ U ↔ ∃ h : genPt ξ ⤳ q', InChart ξ x (u q) ⟨q', h⟩ := by
    intro q h
    obtain ⟨U, hU, hm⟩ := hx.affine (u q) (hne q h).1
    have hξ : genPt ξ ∈ U := (hm _).2 ⟨specializes_rfl, (hne q h).1,
      fun _ => mem_regAt_gen hx.gen _ _⟩
    exact ⟨U, hξ, hU, fun q' hq' => ((hm q').1 hq').1, hm⟩
  refine ⟨hx.gen, fun p => ?_, fun q h => ?_, fun q h a => ?_⟩
  · obtain ⟨c, hc⟩ := hx.cover p
    obtain ⟨i, hi⟩ := hs p
    obtain ⟨q, rfl, rfl⟩ := hsurj c i
    exact ⟨q, hchart' q p hc hi⟩
  · obtain ⟨U, hξ, hU, hcl, hm⟩ := hdata q h
    have hmem := mem_chartOpen (hξ := hξ) (s := s) (i := v q) hx.gen hU hcl (hne q h).2
    have hW : genPt ξ ∈ chartOpen U hξ s (v q) := (hmem _).2 ⟨hξ, specializes_rfl, (hne q h).2,
      fun _ => mem_regAt_gen hx.gen _ _⟩
    refine ⟨_, chartOpen_affine hx.gen hU hcl (hne q h).2 hs hW, fun q' => ?_⟩
    rw [hmem]
    constructor
    · rintro ⟨h1, h2, h3⟩
      obtain ⟨h4, h5⟩ := (hm q').1 h1
      exact ⟨h2, hchart' q ⟨q', h2⟩ h5 h3⟩
    · rintro ⟨h2, h3⟩
      obtain ⟨h4, h5⟩ := hchart q _ h3
      exact ⟨(hm q').2 ⟨h2, h4⟩, h2, h5⟩
  · obtain ⟨U, hξ, hU, hcl, hm⟩ := hdata q h
    have hmem := mem_chartOpen (hξ := hξ) (s := s) (i := v q) hx.gen hU hcl (hne q h).2
    constructor
    · intro ha p hp
      obtain ⟨h1, h2⟩ := hchart q p hp
      induction ha using Algebra.adjoin_induction with
      | mem a ha =>
        obtain ⟨q', rfl⟩ := ha
        exact hp.2 q'
      | algebraMap r =>
        exact (hx.ring (u q) (hne q h).1 _).1 (Subalgebra.algebraMap_mem _ r) p h1
      | add a b _ _ ha hb => exact add_mem ha hb
      | mul a b _ _ ha hb => exact mul_mem ha hb
    · intro ha
      set S := Algebra.adjoin o (Set.range fun j => z j / z q) with hS
      have hxS : ∀ c, x c / x (u q) ∈ S := by
        intro c
        obtain ⟨q', hu, hv⟩ := hsurj c (v q)
        have e : x c / x (u q) = z q' / z q := by
          rw [hratio, hu, hv, div_self (hne q h).2, _root_.mul_one]
        rw [e]
        exact Algebra.subset_adjoin ⟨q', rfl⟩
      have hsS : ∀ i, s i / s (v q) ∈ S := by
        intro i
        obtain ⟨q', hu, hv⟩ := hsurj (u q) i
        have e : s i / s (v q) = z q' / z q := by
          rw [hratio, hu, hv, div_self (hne q h).1, _root_.one_mul]
        rw [e]
        exact Algebra.subset_adjoin ⟨q', rfl⟩
      have hle : Algebra.adjoin o (Set.range fun j => x j / x (u q)) ≤ S :=
        Algebra.adjoin_le (by rintro _ ⟨c, rfl⟩; exact hxS c)
      refine mem_of_regular (hξ := hξ) (s := s) (i := v q) (B := S.toSubring) hx.gen hU hcl
        (hne q h).2 hs (fun f => ?_) hsS a fun p hp => ?_
      · apply hle
        refine (hx.ring (u q) (hne q h).1 _).2 fun p hp => ?_
        exact val_mem ξ U hξ p ((hm p.1).2 ⟨p.2, hp⟩) f
      · obtain ⟨h1, h2, h3⟩ := (hmem p.1).1 hp
        obtain ⟨h4, h5⟩ := (hm p.1).1 h1
        exact ha p (hchart' q p h5 h3)
end GlobalTheory.CompanionTheory.Ar.AddBlock
