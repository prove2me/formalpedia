-- Prove2me | solution 1 for GlobalTheory.AffineDense.exists_annihilator_of_minimal
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T21:04:36.454481+00:00
-- url     : https://prove2.me/submissions/1e2a6c74-8984-404f-93e5-76e24584a745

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
    (q : Ideal R) (hq : q ∈ minimalPrimes R) : ∃ s ∉ q, ∀ a ∈ q, s * a = 0 := by
  classical
  have hfin : (minimalPrimes R).Finite := Ideal.finite_minimalPrimes_of_isNoetherianRing R ⊥
  have hnot : ¬ (hfin.toFinset.erase q).inf id ≤ q := by
    intro h
    obtain ⟨q', hq', hle⟩ := (Ideal.IsPrime.inf_le' hq.1.1).1 h
    rw [Finset.mem_erase, Set.Finite.mem_toFinset] at hq'
    exact hq'.1 (le_antisymm hle (hq.2 ⟨hq'.2.1.1, bot_le⟩ hle))
  obtain ⟨s, hs, hsq⟩ := SetLike.not_le_iff_exists.1 hnot
  refine ⟨s, hsq, fun a ha => ?_⟩
  have hmem : s * a ∈ sInf (minimalPrimes R) := by
    rw [Submodule.mem_sInf]
    intro q' hq'
    by_cases h : q' = q
    · subst h; exact Ideal.mul_mem_left _ _ ha
    · have hq'' : q' ∈ hfin.toFinset.erase q := by
        rw [Finset.mem_erase, Set.Finite.mem_toFinset]; exact ⟨h, hq'⟩
      exact Ideal.mul_mem_right _ _ (Finset.inf_le (f := id) hq'' hs)
  have h0 : sInf (minimalPrimes R) = ⊥ := by
    show sInf (⊥ : Ideal R).minimalPrimes = ⊥
    rw [Ideal.sInf_minimalPrimes]
    exact nilradical_eq_zero R
  rw [h0] at hmem
  simpa using hmem
