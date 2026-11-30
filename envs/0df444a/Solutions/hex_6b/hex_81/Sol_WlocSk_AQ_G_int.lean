-- Prove2me | solution 1 for WlocSk.AQ.G_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:41:36.126393+00:00
-- url     : https://prove2.me/submissions/243897f4-2941-49f6-b5d0-4c3cf5223e55

import Definitions.hex_1b.hex_c0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_StarOfInv
import Definitions.hex_56.hex_91.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_WavePacketL1L2OfHypotheses
import Theorems.hex_9d.hex_d4.Thm_WlocSk_AQ_opn_nonneg
import Theorems.hex_bc.hex_90.Thm_WlocSk_AQ_nilradical_half_sum_nonneg
import Theorems.hex_d9.hex_30.Thm_WlocSk_AQ_opn_rpow_mul
import Theorems.hex_ec.hex_32.Thm_WlocSk_AQ_inner_iso
import Theorems.hex_24.hex_33.Thm_WlocSk_AQ_wcoef_meas
import Theorems.hex_91.hex_0f.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_continuous_of
import Theorems.hex_8b.hex_76.Thm_WlocSk_Grp_continuous_of
import Theorems.hex_ef.hex_df.Thm_WlocSk_Grp_mul_mem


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
theorem _root_.solution (hDec : Decay) (hCW : CoefWeightedLoc) (hσ : IsURepOn (Gr k r) σ)
    (hyp : Hyp k r z c u v b σ π w μG μS ν μW μN) {x₀ : Mat k r} (hx₀ : x₀ ∈ Gr k r) :
    ∫⁻ y, wcoef σ (σ x₀ w) w (N1H k r) y ∂μG < ⊤ := by
  have hDecI := hDec hCW k r z c u v b H σ Vp π w μG μS ν μW μN hyp
  obtain ⟨-, -, -, -, hG, -⟩ := hyp
  have hGinv := hG.2.2.2 x₀ hx₀
  have hlm : Measurable (Formalism.QuantumDeterminants.lmulM (k := k) (r := r) x₀) := by
    have : Continuous (Formalism.QuantumDeterminants.lmulM (k := k) (r := r) x₀) :=
      continuous_const.matrix_mul Grp.continuous_of
    exact this.measurable
  have hmeas := wcoef_meas hσ (σ x₀ w) w (nilradical_half_sum_nonneg (k := k) (r := r))
  rw [← hGinv, lintegral_map hmeas hlm]
  have hae : ∀ᵐ y ∂μG, Matrix.of y ∈ Gr k r := ae_iff.mpr hG.2.2.1
  have hbound : ∀ᵐ y ∂μG, wcoef σ (σ x₀ w) w (N1H k r) (Formalism.QuantumDeterminants.lmulM x₀ y) ≤
      ENNReal.ofReal (opn x₀ ^ N1H k r) *
        (‖⟪w, σ (Matrix.of y) w⟫_ℂ‖ₑ * ENNReal.ofReal (opn (Matrix.of y) ^ N1H k r)) := by
    filter_upwards [hae] with y hy
    have hxy : Matrix.of (Formalism.QuantumDeterminants.lmulM x₀ y) ∈ Gr k r := Grp.mul_mem hx₀ hy
    unfold wcoef
    rw [Set.indicator_of_mem (show Formalism.QuantumDeterminants.lmulM x₀ y ∈ {y : Formalism.QuantumDeterminants.Mt k r | Matrix.of y ∈ Gr k r} from hxy)]
    show ENNReal.ofReal (‖⟪σ x₀ w, σ (x₀ * Matrix.of y) w⟫_ℂ‖ * opn (x₀ * Matrix.of y) ^ N1H k r) ≤ _
    have hm : σ (x₀ * Matrix.of y) w = σ x₀ (σ (Matrix.of y) w) := by
      rw [hσ.1.2 x₀ hx₀ _ hy]; rfl
    rw [hm, inner_iso (hσ.2.1 x₀ hx₀), ← ofReal_norm,
      ← ENNReal.ofReal_mul (norm_nonneg _),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (opn_nonneg _) _)]
    apply ENNReal.ofReal_le_ofReal
    have := opn_rpow_mul x₀ (Matrix.of y)
    calc ‖⟪w, σ (Matrix.of y) w⟫_ℂ‖ * opn (x₀ * Matrix.of y) ^ N1H k r
        ≤ ‖⟪w, σ (Matrix.of y) w⟫_ℂ‖ * (opn x₀ ^ N1H k r * opn (Matrix.of y) ^ N1H k r) :=
          mul_le_mul_of_nonneg_left this (norm_nonneg _)
      _ = _ := by ring
  calc ∫⁻ y, wcoef σ (σ x₀ w) w (N1H k r) (Formalism.QuantumDeterminants.lmulM x₀ y) ∂μG
      ≤ ∫⁻ y, ENNReal.ofReal (opn x₀ ^ N1H k r) *
        (‖⟪w, σ (Matrix.of y) w⟫_ℂ‖ₑ * ENNReal.ofReal (opn (Matrix.of y) ^ N1H k r)) ∂μG :=
        lintegral_mono_ae hbound
    _ = ENNReal.ofReal (opn x₀ ^ N1H k r) * ∫⁻ y, ‖⟪w, σ (Matrix.of y) w⟫_ℂ‖ₑ *
        ENNReal.ofReal (opn (Matrix.of y) ^ N1H k r) ∂μG :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hDecI
end WlocSk.AQ
