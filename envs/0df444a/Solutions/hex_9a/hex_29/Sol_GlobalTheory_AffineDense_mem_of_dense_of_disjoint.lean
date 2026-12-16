-- Prove2me | solution 1 for GlobalTheory.AffineDense.mem_of_dense_of_disjoint
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T21:08:31.467484+00:00
-- url     : https://prove2.me/submissions/dc4d4cf0-3738-4353-b321-86a3e48a1e64

import Mathlib
import Definitions.hex_8e.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CuspIso
import Definitions.hex_e2.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WellChosen
import Definitions.hex_3f.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_P22
import Definitions.hex_b8.hex_ba.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsLogCanonicalMultipleCanonical_ba147a4b1805030e
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_7d.hex_36.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DenseInterior_23def473f6482931
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_5b.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArcZeroZero
import Definitions.hex_c2.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFramePointEigenframe
import Definitions.hex_79.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLieEigenspaceFrameFlagCoverChartDomain
import Definitions.hex_4e.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineOpenRingInjectsToRingMappingToDense
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory Formalism.L2.Pj Formalism.BasicNotions
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Vanishing GlobalTheory.HermTools GlobalTheory.Adelic GlobalTheory.CompHS GlobalTheory.CovTop
open GlobalTheory.AllWt (Psi wtOf cuspOn latOn normOn petOn GoodOn GoodW bergOn framesOn)
open GlobalTheory.FlagMod (FlagCover)
open GlobalTheory.FlagTan (dimFlag)
open GlobalTheory.HSApp
open Filter Topology
open GlobalTheory.ShFam GlobalTheory.ShFam.BdArc GlobalTheory.Toroidal
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AffineDense
theorem _root_.solution {R : Type} [CommRing R] [IsReduced R] [IsNoetherianRing R]
    (D : Set (PrimeSpectrum R)) (hDo : IsOpen D) (hD : Dense D) (P : PrimeSpectrum R)
    (hP : Disjoint (P.asIdeal : Set R) (nonZeroDivisors R)) : P ∈ D := by
  classical
  have hfin : (minimalPrimes R).Finite := Ideal.finite_minimalPrimes_of_isNoetherianRing R ⊥
  have hmin : ∃ q ∈ minimalPrimes R, P.asIdeal ≤ q := by
    have hfin : (minimalPrimes R).Finite := Ideal.finite_minimalPrimes_of_isNoetherianRing R ⊥
    have h0 : sInf (minimalPrimes R) = ⊥ := by
      show sInf (⊥ : Ideal R).minimalPrimes = ⊥
      rw [Ideal.sInf_minimalPrimes]
      exact nilradical_eq_zero R
    by_contra hne
    push_neg at hne
    have hsub : ¬ ((P.asIdeal : Set R) ⊆ ⋃ i ∈ (↑hfin.toFinset : Set (Ideal R)), id i) := by
      intro h
      obtain ⟨q, hq, hle⟩ := (Ideal.subset_union_prime (s := hfin.toFinset) (f := id) ⊥ ⊥
        (fun i hi _ _ => ((Set.Finite.mem_toFinset _).1 hi).1.1)).1 h
      exact hne q ((Set.Finite.mem_toFinset _).1 hq) hle
    rw [Set.not_subset] at hsub
    obtain ⟨x, hxP, hx⟩ := hsub
    have hx' : ∀ q ∈ minimalPrimes R, x ∉ q := by
      intro q hq hxq
      apply hx
      simp only [Set.mem_iUnion, Finset.mem_coe, Set.Finite.mem_toFinset, id]
      exact ⟨q, hq, hxq⟩
    have hnzd : x ∈ nonZeroDivisors R := by
      rw [mem_nonZeroDivisors_iff_right]
      intro y hy
      have hy' : y ∈ sInf (minimalPrimes R) := by
        rw [Submodule.mem_sInf]
        intro q hq
        have hyq : y * x ∈ q := by rw [hy]; exact zero_mem _
        exact ((hq.1.1).mem_or_mem hyq).resolve_right (hx' q hq)
      rw [h0] at hy'
      simpa using hy'
    exact Set.disjoint_left.1 hP hxP hnzd
  obtain ⟨q, hq, hPq⟩ := hmin
  have hqP : q = P.asIdeal := le_antisymm (hq.2 ⟨P.isPrime, bot_le⟩ hPq) hPq
  let U : Set (PrimeSpectrum R) :=
    (⋃ q' ∈ (minimalPrimes R \ {q}), PrimeSpectrum.zeroLocus (q' : Set R))ᶜ
  have hUo : IsOpen U :=
    (Set.Finite.isClosed_biUnion (hfin.subset Set.diff_subset)
      fun q' _ => PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl
  have hPU : P ∈ U := by
    simp only [U, Set.mem_compl_iff, Set.mem_iUnion, not_exists]
    intro q' hq' hmem
    rw [PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe] at hmem
    have hle : q' ≤ q := hmem.trans hqP.symm.le
    exact hq'.2 (le_antisymm hle (hq.2 ⟨hq'.1.1.1, bot_le⟩ hle))
  obtain ⟨x, hxU, hxD⟩ := hD.inter_open_nonempty U hUo ⟨P, hPU⟩
  obtain ⟨q', hq', hq'x⟩ := Ideal.exists_minimalPrimes_le (bot_le : ⊥ ≤ x.asIdeal)
  have hq'q : q' = q := by
    by_contra hne
    exact hxU (Set.mem_iUnion₂.2 ⟨q', ⟨hq', hne⟩, by
      rw [PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe]; exact hq'x⟩)
  have hle : P.asIdeal ≤ x.asIdeal := by rw [← hqP, ← hq'q]; exact hq'x
  exact ((PrimeSpectrum.le_iff_specializes P x).1 hle).mem_open hDo hxD
