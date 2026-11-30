-- Prove2me | solution 1 for WlocSk.AQ.nu_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:23:10.927857+00:00
-- url     : https://prove2.me/submissions/daabd87a-9720-4c01-8a71-95c8b68c15ea

import Definitions.hex_1b.hex_c0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_StarOfInv
import Definitions.hex_56.hex_91.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_WavePacketL1L2OfHypotheses
import Theorems.hex_eb.hex_8c.Thm_WlocSk_AQ_facts
import Theorems.hex_24.hex_33.Thm_WlocSk_AQ_wcoef_meas
import Theorems.hex_3e.hex_a2.Thm_WlocSk_AQ_A_bound
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod
import Theorems.hex_15.hex_86.Thm_WlocSk_nu_conc_of
import Theorems.hex_2c.hex_dc.Thm_WlocSk_unfold_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.MainNotions.S Formalism.MainNotions.CayleySignature Formalism.L2.SG.SplitPrimeNormLemmas Formalism.L2.SG.WuDecay
open scoped InnerProductSpace ENNReal Classical
open WlocSk
open WlocSk.AQ
variable {k r : ℕ}
attribute [local instance] WlocSk.AQ.instAlgCLM
attribute [local instance] WlocSk.AQ.instModCLM
variable {z : Fin (2 * r + k + 1) → ℂ} {c : Fin r → ℂ} {u : Fin k → ℝ} {v : Fin (k - 1) → ℝ}
  {b : Fin (2 * r + 2) → ℝ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {σ : Mat k r → (H →L[ℂ] H)} {Vp : Type} [NormedAddCommGroup Vp] [InnerProductSpace ℂ Vp]
  [FiniteDimensional ℂ Vp] {π : Mat k r → (Vp →L[ℂ] Vp)} {w : H}
  {μG μS ν μW μN : Measure (Formalism.QuantumDeterminants.Mt k r)}
namespace WlocSk.AQ
theorem _root_.solution (hSG : SGrp) (hPU : PiUnit) (hSig : SigmaG) (hSP : SProd)
    (hyp : Hyp k r z c u v b σ π w μG μS ν μW μN) (x₀ : Mat k r) (ξ : Vp) (e : ℝ) (he : 0 ≤ e)
    (hfin : ∫⁻ y, wcoef σ (σ x₀ w) w e y ∂μG < ⊤) (q : Formalism.QuantumDeterminants.Mt k r → ℝ)
    (hqle : ∀ x, Matrix.of x ∈ Gr k r → ∀ s ∈ Formalism.QuantumDeterminants.Sset k r z, q x ≤ opn (s * Matrix.of x) ^ e) :
    ∫⁻ x, ‖Af z c σ π μW μN w x₀ ξ (Matrix.of x)‖ₑ * ENNReal.ofReal (q x) ∂ν < ⊤ := by
  obtain ⟨cS, -, hcS, hU⟩ := unfold_of hSP hyp
  have hnu := nu_conc_of hSG hyp
  have hσ := (facts hSG hPU hSig hyp).1
  have hae : ∀ᵐ x ∂ν, Matrix.of x ∈ Gr k r := ae_iff.mpr hnu
  calc ∫⁻ x, ‖Af z c σ π μW μN w x₀ ξ (Matrix.of x)‖ₑ * ENNReal.ofReal (q x) ∂ν
      ≤ ∫⁻ x, ‖ξ‖ₑ * ∫⁻ p, wcoef σ (σ x₀ w) w e (fun i j => (Matrix.of (mulP p) * Matrix.of x) i j)
        ∂(μW.prod μN) ∂ν := by
        apply lintegral_mono_ae
        filter_upwards [hae] with x hx
        exact A_bound hSG hPU hSig hyp x₀ ξ x hx e (q x) (hqle x hx)
    _ = ‖ξ‖ₑ * (cS * ∫⁻ y, wcoef σ (σ x₀ w) w e y ∂μG) := by
        rw [lintegral_const_mul' _ _ enorm_ne_top, hU _ (wcoef_meas hσ _ _ he)]
    _ < ⊤ := ENNReal.mul_lt_top enorm_lt_top (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hcS) hfin)
end WlocSk.AQ
