-- Prove2me | solution 1 for GlobalTheory.Mum.exists_basicOpen_le_of_finite
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T08:33:01.41299+00:00
-- url     : https://prove2.me/submissions/8cdfa15b-f84b-44a7-9543-805ad5ac4075

import Mathlib
import Definitions.hex_eb.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiCompact
import Definitions.hex_4d.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisTransitiveOnFibresFlatBaseChangeStatement
import Definitions.hex_fd.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisQuotientAffineOpenSpecInvariantsStatement
import Definitions.hex_0a.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisDescentOpenInvariantSubscheme
import Theorems.hex_35.hex_9f.Thm_GlobalTheory_AmpleSpan_IsRatio_basicOpen
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
noncomputable section
open GlobalTheory GlobalTheory.Mum
theorem _root_.solution {A : Type} [CommRing A] (s : Set (PrimeSpectrum A)) (hs : s.Finite)
    (U : Set (PrimeSpectrum A)) (hU : IsOpen U) (hsU : s ⊆ U) :
    ∃ b : A, s ⊆ PrimeSpectrum.basicOpen b ∧ (PrimeSpectrum.basicOpen b : Set (PrimeSpectrum A)) ⊆ U := by
  classical
  obtain ⟨I, hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal Uᶜ).mp hU.isClosed_compl
  by_cases hs0 : s = ∅
  · refine ⟨0, by simp [hs0], ?_⟩
    simp
  obtain ⟨a, ha⟩ := Set.nonempty_iff_ne_empty.mpr hs0
  have hnot : ¬ ((I : Set A) ⊆ ⋃ p ∈ (↑hs.toFinset : Set (PrimeSpectrum A)), (p.asIdeal : Set A)) := by
    intro hsub
    obtain ⟨i, hi, hle⟩ := (Ideal.subset_union_prime a a (fun p _ _ _ => p.isPrime)).mp hsub
    have hiU : i ∈ Uᶜ := by rw [hI]; exact (PrimeSpectrum.mem_zeroLocus _ _).mpr hle
    exact hiU (hsU (hs.mem_toFinset.mp hi))
  obtain ⟨b, hbI, hb⟩ := Set.not_subset.mp hnot
  refine ⟨b, fun p hp => ?_, ?_⟩
  · exact (PrimeSpectrum.mem_basicOpen _ _).mpr fun h =>
      hb (Set.mem_biUnion (Finset.mem_coe.mpr (hs.mem_toFinset.mpr hp)) h)
  · intro p hp
    by_contra hpU
    have h1 : p ∈ Uᶜ := hpU
    rw [hI] at h1
    exact ((PrimeSpectrum.mem_basicOpen _ _).mp hp) ((PrimeSpectrum.mem_zeroLocus _ _).mp h1 hbI)
