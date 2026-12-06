-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.EpsteinUnfold.Hd.lines_eq_mellin
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:59:25.781925+00:00
-- url     : https://prove2.me/submissions/bc7f6e2b-40a0-4aa1-ac3a-24684f0b95e2

import Mathlib
import Definitions.hex_c1.hex_da.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_EisensteinSeriesG2_HeisenbergTheta_HeisenbergThetaConstant_ThetaC
import Definitions.hex_3c.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsNormTheta2TailLeOfLeOne
import Definitions.hex_aa.hex_55.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LinearChangeMemSchwartzBruhatPiStatement
import Definitions.hex_ab.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsSummableMajorantLatticeSumStatement
import Definitions.hex_5a.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaSubValueZeroRapidDecayStatement
import Definitions.hex_bd.hex_4d.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SchwartzBruhatMajorants_ThetaCScalCEq
import Definitions.hex_c1.hex_fd.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SchwartzBruhatMajorants_ExistsSchwartzBruhatPiMajorant
import Theorems.hex_33.hex_56.Thm_GlobalTheory_CompanionTheory_EpsteinUnfold_Hd_countable_proj
import Theorems.hex_c2.hex_76.Thm_GlobalTheory_CompanionTheory_EpsteinUnfold_Hd_integrable_Gc
import Theorems.hex_c8.hex_7b.Thm_GlobalTheory_CompanionTheory_EpsteinUnfold_Hd_integral_tsum_Gc_eq
import Theorems.hex_b6.hex_47.Thm_GlobalTheory_CompanionTheory_EpsteinUnfold_Hd_summable_integral_norm_Gc
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxSynthPendingDepth 1
set_option synthInstance.maxSize 1000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
set_option synthInstance.maxSize 1000
open NumberField Matrix MeasureTheory Filter Topology
open scoped NumberField.AdeleRing
open PositivityTheory.He2M1 GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.GJMatrix IdeleGroup PositivityTheory.RgEis
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EpsteinUnfold GlobalTheory.CompanionTheory.EpsteinUnfold.Hd
open NumberField.mixedEmbedding
open scoped SchwartzMap Classical
variable {k : Type} [Field k] [NumberField k] {ι : Type} [Fintype ι] [DecidableEq ι]
theorem solution (w : InfinitePlace k) (ω : HeckeCharacter k) {F : (ι → 𝔸[k]) → ℂ}
    (hF : F ∈ schwartzBruhatPi k ι) {z : ℂ} (hz : (Fintype.card ι : ℝ) < z.re) (hz1 : 1 < z.re) :
    Summable (fun l : Projectivization k (ι → k) ↦ ‖lineZeta F ω z (ratV l.rep)‖) ∧
      ∑' l : Projectivization k (ι → k), lineZeta F ω z (ratV l.rep) =
        mellin (fun x ↦ thetaCFun w F ω x - thetaCConst F ω)
          (z + (archExponent w ω : ℂ) * Complex.I) := by
  haveI := countable_proj (k := k) (ι := ι)
  have hsum := summable_integral_norm_Gc w hF ω hz hz1
  have hsec : ∀ l : Projectivization k (ι → k), lineZeta F ω z (ratV l.rep) =
      ∫ x, Gc F ω z l x ∂ideleMeasure k := fun l ↦ rfl
  refine ⟨Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun c ↦ ?_) hsum, ?_⟩
  · rw [hsec]
    exact norm_integral_le_integral_norm _
  · have hHS := hasSum_integral_of_summable_integral_norm
      (fun c ↦ integrable_Gc hF ω hz1 c) hsum
    simp only [hsec]
    rw [hHS.tsum_eq]
    exact integral_tsum_Gc_eq w hF ω hz hz1
