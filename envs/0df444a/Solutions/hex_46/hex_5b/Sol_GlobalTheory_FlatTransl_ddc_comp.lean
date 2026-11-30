-- Prove2me | solution 1 for GlobalTheory.FlatTransl.ddc_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:20:04.533177+00:00
-- url     : https://prove2.me/submissions/70b467f0-bcf2-4a15-aaa6-b9ab6dcd3fdb

import Mathlib
import Definitions.hex_f0.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslationPreservesFlatFormStatement
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_b6.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MetricTranslationPullbackFlat
import Theorems.hex_2b.hex_56.Thm_GlobalTheory_FlatTransl_fderiv_fderiv_I_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.FlatTransl
open Filter Topology
variable {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace GlobalTheory.FlatTransl
theorem _root_.solution {U : Set (Pt E g)} (hU : IsOpen U) {T : Pt E g → Pt E g}
    (hTd : DifferentiableOn ℂ T U) (hTs : ContDiffOn ℝ 2 T U) (hTU : Set.MapsTo T U U)
    {u : Pt E g → ℝ} (hu : ContDiffOn ℝ 2 u U) {P : Pt E g} (hP : P ∈ U) (v w : Pt E g) :
    ddc (u ∘ T) P v w = ddc u (T P) (fderiv ℝ T P v) (fderiv ℝ T P w) := by
  have hTP : T P ∈ U := hTU hP
  have hTat : ContDiffAt ℝ 2 T P := hTs.contDiffAt (hU.mem_nhds hP)
  have huat : ContDiffAt ℝ 2 u (T P) := hu.contDiffAt (hU.mem_nhds hTP)
  have hDT : DifferentiableAt ℝ (fderiv ℝ T) P :=
    (hTat.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hDU : DifferentiableAt ℝ (fderiv ℝ u) (T P) :=
    (huat.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hT1 : HasFDerivAt T (fderiv ℝ T P) P := (hTat.differentiableAt (by norm_num)).hasFDerivAt

  have hev : ∀ c, (fun Q => fderiv ℝ (u ∘ T) Q c) =ᶠ[𝓝 P]
      fun Q => fderiv ℝ u (T Q) (fderiv ℝ T Q c) := by
    intro c
    filter_upwards [hU.mem_nhds hP] with Q hQ
    have hTQ : DifferentiableAt ℝ T Q :=
      ((hTd Q hQ).differentiableAt (hU.mem_nhds hQ)).restrictScalars ℝ
    have huQ : DifferentiableAt ℝ u (T Q) :=
      (hu.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds (hTU hQ))
    rw [fderiv_comp Q huQ hTQ]
    rfl
  have hA : HasFDerivAt (fun Q => fderiv ℝ u (T Q))
      ((fderiv ℝ (fderiv ℝ u) (T P)).comp (fderiv ℝ T P)) P := hDU.hasFDerivAt.comp P hT1
  have hB : ∀ c, HasFDerivAt (fun Q => fderiv ℝ T Q c)
      ((fderiv ℝ (fderiv ℝ T) P).flip c) P := fun c => by
    simpa using hDT.hasFDerivAt.clm_apply (hasFDerivAt_const c P)
  have hphi : ∀ c x, fderiv ℝ (fun Q => fderiv ℝ (u ∘ T) Q c) P x =
      fderiv ℝ u (T P) (fderiv ℝ (fderiv ℝ T) P x c) +
        fderiv ℝ (fderiv ℝ u) (T P) (fderiv ℝ T P x) (fderiv ℝ T P c) := by
    intro c x
    rw [(hev c).fderiv_eq, (hA.clm_apply (hB c)).fderiv]
    simp
  have hpsi : ∀ c x, fderiv ℝ (fun Q => fderiv ℝ u Q c) (T P) x =
      fderiv ℝ (fderiv ℝ u) (T P) x c := by
    intro c x
    rw [(hDU.hasFDerivAt.clm_apply (hasFDerivAt_const c (T P))).fderiv]
    simp
  have hhol : ∀ c, fderiv ℝ T P (Complex.I • c) = Complex.I • fderiv ℝ T P c := by
    intro c
    rw [((hTd P hP).differentiableAt (hU.mem_nhds hP)).fderiv_restrictScalars ℝ]
    simp
  have hsym := hTat.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])
  have key : fderiv ℝ (fderiv ℝ T) P w (Complex.I • v) =
      fderiv ℝ (fderiv ℝ T) P v (Complex.I • w) := by
    rw [fderiv_fderiv_I_smul hU hTd hP hDT, fderiv_fderiv_I_smul hU hTd hP hDT, hsym w v]
  unfold ddc
  rw [hphi, hphi, hpsi, hpsi, key, ← hhol, ← hhol]
  ring
end GlobalTheory.FlatTransl
