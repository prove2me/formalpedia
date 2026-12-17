-- Prove2me | solution 2 for GlobalTheory.AffineDense.mem_of_dense_of_disjoint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T22:39:33.868226+00:00
-- url     : https://prove2.me/submissions/645a5afd-d437-4452-934d-0564445b3830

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
import Theorems.hex_8d.hex_23.Thm_GlobalTheory_AffineDense_exists_minimal_ge_of_disjoint
import Theorems.hex_95.hex_58.Thm_GlobalTheory_AffineDense_exists_annihilator_of_minimal
import Theorems.hex_35.hex_9f.Thm_GlobalTheory_AmpleSpan_IsRatio_basicOpen
import Theorems.hex_6d.hex_bc.Thm_GlobalTheory_DimCut_le_iff_specializes
import Theorems.hex_3a.hex_de.Thm_GlobalTheory_ThetaCone_isPrime
import Theorems.hex_68.hex_eb.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantOperators_zero_mem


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
    (D : Set (PrimeSpectrum R)) (hDo : IsOpen D) (hD : Dense D) (P : PrimeSpectrum R)
    (hP : Disjoint (P.asIdeal : Set R) (nonZeroDivisors R)) : P ∈ D := by
  obtain ⟨q, hq, hPq⟩ := exists_minimal_ge_of_disjoint P.asIdeal hP
  obtain ⟨s, hsq, hs⟩ := exists_annihilator_of_minimal q hq
  let Q : PrimeSpectrum R := ⟨q, Ideal.minimalPrimes_isPrime hq⟩
  obtain ⟨Q', hQ', hQ'D⟩ := hD.inter_open_nonempty (PrimeSpectrum.basicOpen s : Set (PrimeSpectrum R))
    (PrimeSpectrum.basicOpen s).isOpen ⟨Q, hsq⟩
  have hle : Q ≤ Q' := by
    intro a ha
    have h0 : s * a ∈ Q'.asIdeal := by rw [hs a ha]; exact Q'.asIdeal.zero_mem
    exact (Q'.isPrime.mem_or_mem h0).resolve_left hQ'
  have hQD : Q ∈ D := ((PrimeSpectrum.le_iff_specializes Q Q').1 hle).mem_open hDo hQ'D
  exact ((PrimeSpectrum.le_iff_specializes P Q).1 hPq).mem_open hDo hQD
end GlobalTheory.AffineDense
