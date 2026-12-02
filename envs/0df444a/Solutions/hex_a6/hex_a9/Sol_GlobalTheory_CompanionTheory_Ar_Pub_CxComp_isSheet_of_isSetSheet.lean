-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Pub.CxComp.isSheet_of_isSetSheet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T18:16:59.361172+00:00
-- url     : https://prove2.me/submissions/084c74d0-73bd-436c-9f32-afa636747aea

import Mathlib
import Definitions.hex_17.hex_d9.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Metrics__PoincareLelong_e61d89ea90cf58ae
import Definitions.hex_cd.hex_cd.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Metrics__SheetDensityEqSetSheetDensity_cb85824e9bfdd8ba
import Definitions.hex_04.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRed
import Definitions.hex_ed.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedF
import Definitions.hex_71.hex_1a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterGood
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_99.hex_6b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSheet
import Definitions.hex_4d.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterFib
import Definitions.hex_d5.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CxPosDens
import Definitions.hex_a5.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CxSimple
import Definitions.hex_d0.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PComponentsMeetNull
import Definitions.hex_86.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChartDimLt
import Definitions.hex_84.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChartRatioImageNull
import Definitions.hex_87.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PComponentResFibreSum
import Definitions.hex_c1.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ConePtsSubsetMcPtsOfMinimal
import Theorems.hex_38.hex_31.Thm_GlobalTheory_CompanionTheory_Ar_Pub_CxComp_conePts_subset_mcPts_of_minimal
import Theorems.hex_bd.hex_b1.Thm_GroundTheory_Arith_Toric_LowerBound_mono
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar.Pub.CxInt GlobalTheory.CompanionTheory.Ar.Pub.CxComp Filter Topology
open ReciprocityTheory.AnForm.R (conePts)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Pub GlobalTheory.CompanionTheory.Ar.Pub.CxComp
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {e : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Pub.CxComp
theorem _root_.solution {P : Ideal (MRing ι)} {Q : Ideal (MRingOver ℂ ι)}
    (hQ : Q ∈ (cxIdeal P).minimalPrimes) {Ψ : (((k : K) → ι k) → ℂ) →ₗ[ℂ] (Fin (e + 1) → ℂ)}
    {y : Fin e → ℂ} {w : ((k : K) → ι k) → ℂ} {γ : (Fin e → ℂ) → (Σ k, ι k) → ℂ}
    (h : IsSetSheet (conePts Q) Ψ y w γ) : IsSheet P Ψ y w γ :=
  ⟨h.1, h.2.mono fun _ h' => ⟨h'.1, conePts_subset_mcPts_of_minimal hQ h'.2.1, h'.2.2⟩⟩
end GlobalTheory.CompanionTheory.Ar.Pub.CxComp
