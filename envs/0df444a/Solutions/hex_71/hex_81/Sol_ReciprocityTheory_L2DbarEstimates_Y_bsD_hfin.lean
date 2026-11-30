-- Prove2me | solution 1 for ReciprocityTheory.L2DbarEstimates.Y.bsD_hfin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T07:57:11.172049+00:00
-- url     : https://prove2.me/submissions/7fe5b525-d46f-4482-88d4-40867215c7b3

import Definitions.hex_18.hex_9e.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_BStepC
import Definitions.hex_27.hex_19.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_BStepD
import Theorems.hex_cf.hex_9d.Thm_ReciprocityTheory_L2DbarEstimates_Y_bsD_heq
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul
import Theorems.hex_9b.hex_5f.Thm_ReciprocityTheory_L2DbarEstimates_Y_bsA_nsq_cont
import Theorems.hex_62.hex_db.Thm_ReciprocityTheory_L2DbarEstimates_Y_bsA_sqn_cont
import Theorems.hex_af.hex_95.Thm_ReciprocityTheory_L2DbarEstimates_Y_lintegral_flat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.Y
open MeasureTheory Filter Topology WeightedAtlas
open scoped ContDiff ENNReal
noncomputable section
universe u
variable {n : ℕ} {Y : Type u} [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [MeasurableSpace Y] [BorelSpace Y] {ι : Type*} {La : Type*} [AddCommGroup La]
  (A : WeightedAtlas n Y ι La) {L : La} {N : ℕ} {w : Fin N → ι → Y → ℂ} {w0 : ι → Y → ℂ}
  {s : Fin n → ι → Y → ℂ} {De : MvPolynomial (Fin n) ℂ} {mu0 : La} {σ : ι → Y → ℂ}
namespace ReciprocityTheory.L2DbarEstimates.Y
theorem _root_.solution (hD : A.D0 L w w0 s) (hF : A.Flat w0 s De)
    (hσ : A.IsFrameOn mu0 (A.Mset w0 s De) σ) (hX : ∃ i0 : Fin n, MvPolynomial.X i0 ∣ De)
    (T' : ℕ) (f : ι → Y → ℂ) (hf : A.IsSec (mu0 + T' • L) f)
    (hint : ∫⁻ y, ENNReal.ofReal (A.nsq (mu0 + T' • L) f y * A.sqn L s y ^ (-((T' : ℝ) - 1 / 2)) *
      A.sqn L w y ^ (-(1 / 2 : ℝ))) ∂A.mu < ⊤) :
    ∫⁻ x, ENNReal.ofReal
      (‖f (A.pick (x : Y)) x / (σ (A.pick (x : Y)) x * w0 (A.pick (x : Y)) x ^ T')‖ ^ 2 *
        (∑ k, ‖s k (A.pick (x : Y)) x / w0 (A.pick (x : Y)) x‖ ^ 2) ^ (-((T' : ℝ) - 3 / 2 + 1)) *
        Real.exp (-bsPh0 A w w0 s mu0 σ x)) ∂vol n (flatStein A hD hF).z < ⊤ := by
  have hφm : Measurable fun y => ENNReal.ofReal (A.nsq (mu0 + T' • L) f y *
      A.sqn L s y ^ (-((T' : ℝ) - 1 / 2)) * A.sqn L w y ^ (-(1 / 2 : ℝ))) :=
    ENNReal.measurable_ofReal.comp (((bsA_nsq_cont A hf).measurable.mul
      ((bsA_sqn_cont A hD.sec_s).measurable.pow_const _)).mul
      ((bsA_sqn_cont A hD.sec_w).measurable.pow_const _))
  have hflat := lintegral_flat A hD hF _ hφm
  have hc := lintegral_congr (μ := vol n (flatStein A hD hF).z) (bsD_heq A hD hF hσ hX T' f)
  rw [← hc, ← hflat]
  exact lt_of_le_of_lt (setLIntegral_le_lintegral _ _) hint
end ReciprocityTheory.L2DbarEstimates.Y
