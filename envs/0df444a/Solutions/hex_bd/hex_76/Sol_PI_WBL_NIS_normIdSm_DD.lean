-- Prove2me | solution 1 for PI.WBL.NIS.normIdSm_DD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T16:43:09.690856+00:00
-- url     : https://prove2.me/submissions/df82aa3a-7806-4674-a96c-70a184d54570

import Definitions.hex_2a.hex_32.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_SchurDecayBounds_NormIdSm
import Definitions.hex_3a.hex_4f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DoubleBoundAndExtensionOfSmooth
import Definitions.hex_7c.hex_a0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_BesselLine_ConvMeas
import Definitions.hex_6d.hex_d0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_BesselLine_ConvPi
import Definitions.hex_b8.hex_a6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_BesselLine_ConvGrp
import Definitions.hex_23.hex_8d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_BesselLine_ConvSig
import Definitions.hex_91.hex_b9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_BesselLine_ConvPsi
import Definitions.hex_34.hex_72.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_SchurDecayBounds_NormIdSet
import Theorems.hex_10.hex_67.Thm_PI_WBL_NIS_intG_of_lint
import Theorems.hex_aa.hex_8c.Thm_PI_WBL_NIS_intS_of_lint
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_fe.hex_47.Thm_PI_WBL_Cv_grpAll
import Theorems.hex_5d.hex_10.Thm_PI_WBL_Cv_measF_of
import Theorems.hex_f3.hex_7e.Thm_PI_WBL_Cv_piAll
import Theorems.hex_de.hex_3b.Thm_PI_WBL_Cv_piContAll
import Theorems.hex_aa.hex_20.Thm_PI_WBL_Cv_psiAll
import Theorems.hex_83.hex_4c.Thm_PI_WBL_Cv_sigAll
import Theorems.hex_34.hex_c5.Thm_PI_WBL_NIS_normId_smDD


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal
noncomputable section
open PI PI.WBL PI.WBL.NIS
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions PI.BesselLine PI.WBL PI.WBL.FSW Formalism.MainNotions.InverseNormDecayBounds Formalism.MainNotions.BridgeLemma₄
variable {k r : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
namespace PI.WBL.NIS
theorem _root_.solution (hHW : Cv.HaarWAll) (hHN : Cv.HaarNAll)
    {ε : Fin (2 * r + k + 1) → Bool} {lam : Fin (2 * r + k + 1) → ℝ} {σ : Mx k r → (H →L[ℂ] H)}
    (hlam : IsHCParam lam) (hds : IsDSHpk k r ε lam σ) {μG : Measure (Mt k r)} (hHaar : IsHaarOn (UH (Hpk k r)) μG)
    {z : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z) (hT : 0 < Tz k r z) {u0 : Fin k → ℝ}
    {π : Mx k r → (Wp →L[ℂ] Wp)} (hπ : IsHCTypeW k r z u0 π) {μW : Measure (Mt k r)}
    (hμW : IsHaarOn (UWset k r z) μW) (hW1 : μW Set.univ = 1) {κ : ℝ≥0∞} (hκ : 0 < κ) (hκt : κ ≠ ⊤)
    {νq : Measure (Mt k r)} (hq : IsQuotMeas μG (Formalism.MainNotions.OnePlaceEstimates.muSof μW (haarLie (Nset k r) κ)) νq) (c : ℂ)
    (hS : SchurOn μG σ) {w0 : H} (hw0 : IsLowUnitH k r ε lam σ w0) {a : ℝ} (ha : 1 ≤ a)
    (hD : DiagonalMatrixCoefficientPowerDecay σ w0 a) (hI : DecInfAt σ a)
    (hGg : ∫⁻ x : Mt k r, ENNReal.ofReal (Formalism.FourierDecayAlt.B.gN (Matrix.of x) ^ (-((a - 1) / 2))) ∂μG < ∞)
    (hSS : ∫⁻ p : Mt k r × Mt k r, ENNReal.ofReal (Formalism.FourierDecayAlt.B.gN (Matrix.of p.1 * Matrix.of p.2) ^ (-((a - 1) / 2)))
      ∂(μW.prod (haarLie (Nset k r) κ)) < ∞)
    {u v : H} (hu : u ∈ smoothVecs (k := k) (r := r) σ) (hu0 : u ≠ 0) (hv : v ∈ DDsp σ w0) (ξ : Wp) :
    haveI : CompleteSpace Wp := FiniteDimensional.complete ℂ Wp
    Integrable (fun x : Mt k r =>
      ‖(∫ p, Formalism.MainNotions.DoubleDerivativeSmoothness.FI z c π σ (σ (Matrix.of x) u) v p ∂(μW.prod (haarLie (Nset k r) κ))) ξ‖ ^ 2) νq ∧
    l2SG νq (fun g => (∫ p, Formalism.MainNotions.DoubleDerivativeSmoothness.FI z c π σ (σ g u) v p ∂(μW.prod (haarLie (Nset k r) κ))) ξ) =
      ENNReal.ofReal (‖u‖ ^ 2 *
        (⟪(∫ p, Formalism.MainNotions.DoubleDerivativeSmoothness.FI z c π σ v v p ∂(μW.prod (haarLie (Nset k r) κ))) ξ, ξ⟫_ℂ).re /
          fdegH μG σ u) := by
  have : CompleteSpace Wp := FiniteDimensional.complete ℂ Wp
  have : SigmaFinite μW := hμW.1
  have hG : GHyp z π μW (haarLie (Nset k r) κ) μG νq σ :=
    ⟨⟨ε, lam, hlam, hds⟩, hHaar, ⟨hz, hT⟩, ⟨u0, hπ⟩, ⟨hμW, hW1⟩, ⟨κ, hκ, hκt, rfl⟩, hq⟩
  have hWf := hHW _ _ z μW hz hT hμW hW1
  have hNf := hHN _ _ z κ hz hT
  have hM : Cv.MeasF z π μW (haarLie (Nset k r) κ) :=
    Cv.measF_of hWf.1 hWf.2 hμW.2.2.1 hNf.1 hNf.2.1 hNf.2.2 (Cv.piContAll _ _ z u0 Wp π hz hT hπ)
  obtain ⟨hint, -, hl⟩ := normId_smDD (c := c) hG (Cv.grpAll _ _ z) (Cv.sigAll _ _ _ _ H σ hds)
    (Cv.piAll _ _ z u0 Wp π hz hT hπ) (Cv.psiAll _ _ z c hz) hM hS hds hw0 ha hD hI
    (intG_of_lint hGg) (intS_of_lint hSS) hu hu0 hv ξ
  refine ⟨hint, ?_⟩
  unfold l2SG
  exact hl
end PI.WBL.NIS
