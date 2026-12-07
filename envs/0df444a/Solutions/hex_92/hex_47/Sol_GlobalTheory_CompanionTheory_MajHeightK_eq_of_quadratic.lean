-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.MajHeightK.eq_of_quadratic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:08:28.731919+00:00
-- url     : https://prove2.me/submissions/ddc08ca1-8104-4c7a-b5b9-b9625cc412c3

import Mathlib
import Definitions.hex_e2.hex_68.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteAdelicGaussians_UpperRightUnipotentInvariance
import Definitions.hex_ba.hex_80.Def_GroundTheory_AutomorphicForms_ReductionFinite
import Definitions.hex_68.hex_ce.Def_GroundTheory_AutomorphicForms_ReductionMahler
import Definitions.hex_ce.hex_34.Def_GroundTheory_GlobalFields_TateThesis_AdelePoissonUniform
import Definitions.hex_df.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ImaginaryQuadraticAdelicNormBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.GA
open scoped NumberField.AdeleRing Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MajHeightK
variable {K : Type} [Field K] [NumberField K]
namespace GlobalTheory.CompanionTheory.MajHeightK
theorem _root_.solution (h2 : Module.finrank ℚ K = 2) (hc : IsTotallyComplex K)
    (w w' : InfinitePlace K) : w' = w := by
  have h := InfinitePlace.card_add_two_mul_card_eq_rank K
  rw [IsTotallyComplex.nrRealPlaces_eq_zero K, h2] at h
  have hcomplex : InfinitePlace.nrComplexPlaces K = 1 := by omega
  have hcard : Fintype.card (InfinitePlace K) = 1 := by
    have := InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces K
    rw [IsTotallyComplex.nrRealPlaces_eq_zero K, hcomplex] at this
    omega
  obtain ⟨a, ha⟩ := Fintype.card_eq_one_iff.1 hcard
  rw [ha w, ha w']
end GlobalTheory.CompanionTheory.MajHeightK
