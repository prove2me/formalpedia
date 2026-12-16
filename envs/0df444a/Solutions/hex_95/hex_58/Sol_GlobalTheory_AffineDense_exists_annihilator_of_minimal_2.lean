-- Prove2me | solution 2 for GlobalTheory.AffineDense.exists_annihilator_of_minimal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T21:42:28.64365+00:00
-- url     : https://prove2.me/submissions/bac9c2fa-6431-4ee3-9eb6-65a8ccde9323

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
import Theorems.hex_b8.hex_1c.Thm_GlobalTheory_AffineDense_sInf_minimalPrimes_eq_bot
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_0b.hex_07.Thm_GlobalTheory_CuspFrom_Vanish_FrameBC_at
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_10.hex_27.Thm_GlobalTheory_IsSaturatedSubmodule_inf
import Theorems.hex_0a.hex_02.Thm_GlobalTheory_SepPoints_MeetsFibres_inf
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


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
namespace GlobalTheory.AffineDense
theorem _root_.solution {R : Type} [CommRing R] [IsReduced R] [IsNoetherianRing R]
    (q : Ideal R) (hq : q ∈ minimalPrimes R) : ∃ s ∉ q, ∀ a ∈ q, s * a = 0 := by
  classical
  obtain ⟨t, ht⟩ := (minimalPrimes.finite_of_isNoetherianRing R).exists_finset_coe
  have hqp : q.IsPrime := Ideal.minimalPrimes_isPrime hq
  have hnle : ¬ (t.erase q).inf (fun I : Ideal R => I) ≤ q := by
    rw [hqp.inf_le']
    rintro ⟨i, hi, hiq⟩
    have him : i ∈ minimalPrimes R := by rw [← ht]; exact Finset.mem_of_mem_erase hi
    have : q ≤ i := hq.2 ⟨Ideal.minimalPrimes_isPrime him, bot_le⟩ hiq
    exact Finset.ne_of_mem_erase hi (le_antisymm hiq this)
  obtain ⟨s, hs, hsq⟩ := Set.not_subset.1 hnle
  refine ⟨s, hsq, fun a ha => ?_⟩
  have : s * a ∈ sInf (minimalPrimes R) := by
    rw [Ideal.mem_sInf]
    intro I hI
    by_cases hIq : I = q
    · subst hIq; exact I.mul_mem_left s ha
    · have hIt : I ∈ t.erase q := Finset.mem_erase.2 ⟨hIq, by rw [← Finset.mem_coe, ht]; exact hI⟩
      exact I.mul_mem_right a (Finset.inf_le (f := fun I : Ideal R => I) hIt hs)
  rw [sInf_minimalPrimes_eq_bot] at this
  exact this
end GlobalTheory.AffineDense
