-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.EpsteinUnfold.Hd.tsum_finset_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T18:46:27.165291+00:00
-- url     : https://prove2.me/submissions/e5102918-d46f-443b-911f-5da2ccc0b55e

import Mathlib
import Definitions.hex_c1.hex_da.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_EisensteinSeriesG2_HeisenbergTheta_HeisenbergThetaConstant_ThetaC
import Definitions.hex_3c.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsNormTheta2TailLeOfLeOne
import Definitions.hex_aa.hex_55.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LinearChangeMemSchwartzBruhatPiStatement
import Definitions.hex_ab.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsSummableMajorantLatticeSumStatement
import Definitions.hex_5a.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaSubValueZeroRapidDecayStatement
import Definitions.hex_bd.hex_4d.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SchwartzBruhatMajorants_ThetaCScalCEq
import Definitions.hex_c1.hex_fd.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SchwartzBruhatMajorants_ExistsSchwartzBruhatPiMajorant
import Theorems.hex_d4.hex_19.Thm_GlobalTheory_CompanionTheory_EpsteinUnfold_Hd_summable_line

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
namespace GlobalTheory.CompanionTheory.EpsteinUnfold.Hd
theorem _root_.solution {F : (ι → 𝔸[k]) → ℂ} (hF : F ∈ schwartzBruhatPi k ι)
    (h : GL ι 𝔸[k]) (S : Finset (Projectivization k (ι → k))) :
    ∑' d : kˣ, ∑ l ∈ S, ‖F ((h : Matrix ι ι 𝔸[k]) *ᵥ ratV ((d : k) • l.rep))‖ ≤
      ∑' ξ : {ξ : ι → k // ξ ≠ 0}, ‖F ((h : Matrix ι ι 𝔸[k]) *ᵥ ratV ξ.1)‖ := by
  have hf := summable_line hF h
  have h1 : ∑' ξ : {ξ : ι → k // ξ ≠ 0}, ‖F ((h : Matrix ι ι 𝔸[k]) *ᵥ ratV ξ.1)‖ =
      ∑' p : kˣ × Projectivization k (ι → k),
        ‖F ((h : Matrix ι ι 𝔸[k]) *ᵥ ratV (lineEquiv p).1)‖ :=
    ((lineEquiv (k := k) (ι := ι)).tsum_eq
      fun ξ ↦ ‖F ((h : Matrix ι ι 𝔸[k]) *ᵥ ratV ξ.1)‖).symm
  rw [h1, hf.tsum_prod]
  refine Summable.tsum_le_tsum (fun d ↦ ?_) ?_ hf.prod
  · exact (hf.prod_factor d).sum_le_tsum S fun c _ ↦ norm_nonneg _
  · refine summable_sum fun c _ ↦ ?_
    exact hf.comp_injective (i := fun d : kˣ ↦ (d, c)) fun a b hab ↦ (Prod.mk.inj hab).1
end GlobalTheory.CompanionTheory.EpsteinUnfold.Hd
