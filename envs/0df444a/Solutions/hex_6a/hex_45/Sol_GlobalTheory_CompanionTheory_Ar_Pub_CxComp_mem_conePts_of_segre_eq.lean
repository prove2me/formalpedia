-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Pub.CxComp.mem_conePts_of_segre_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T18:11:48.801729+00:00
-- url     : https://prove2.me/submissions/1eaf1945-499e-4ea7-8f26-def71fa00250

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
import Theorems.hex_3f.hex_d1.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ComponentResBridge_isMultiHomogIdeal_of_mem_minimalPrimes_492ca6c791df
import Theorems.hex_2d.hex_70.Thm_ReciprocityTheory_AnForm_R_eval_eq_zero_of_smul
import Theorems.hex_be.hex_ef.Thm_ReciprocityTheory_ChartRestriction_G_Geo_eq_bsmul_of_segre_eq
import Theorems.hex_d1.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_isMultiHomogIdeal_of_mem_minimalPrimes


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
theorem _root_.solution {P : Ideal (MRing ι)} {Q : Ideal (MRingOver ℂ ι)} (hP : IsArithVar P (e + 1))
    (hQ : Q ∈ (cxIdeal P).minimalPrimes) {z z' : (Σ k, ι k) → ℂ} (hz : z ∈ conePts Q)
    (hz' : ∀ k, ∃ i, z' ⟨k, i⟩ ≠ 0) (hs : segre z = segre z') : z' ∈ conePts Q := by
  classical
  choose i0 hi0 using hz.1
  obtain ⟨-, h4⟩ := eq_bsmul_of_segre_eq i0 hi0 hs
  have hJ := GroundTheory.Heights₂.Heights.HilbertSamuel.ComponentResBridge.isMultiHomogIdeal_of_mem_minimalPrimes hP hQ
  have h5 := ReciprocityTheory.AnForm.R.eval_eq_zero_of_smul hJ (fun k => z' ⟨k, i0 k⟩ / z ⟨k, i0 k⟩) z hz.2
  refine ⟨hz', fun f hf => ?_⟩
  rw [h4]
  exact h5 f hf
end GlobalTheory.CompanionTheory.Ar.Pub.CxComp
