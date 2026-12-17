-- Prove2me | solution 1 for ProcessingNetworks.CTMCFoster.uniformized_stationary_iff
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-06T05:32:29.943727+00:00
-- url     : https://prove2.me/submissions/73fa802c-6658-4c4d-aea3-260c623c2f16

import Mathlib
import Definitions.hex_2f.hex_83.Def_MatrixAnalytic_ProductForm_Chain
import Definitions.hex_f9.hex_f4.Def_ProcessingNetworks_Stability_StabilityConditions
import Definitions.hex_e0.hex_6a.Def_ProcessingNetworks_CTMCFoster_jumpPMF
import Definitions.hex_e7.hex_34.Def_ProcessingNetworks_CTMCFoster_uniformizedPMF
import Definitions.hex_0f.hex_6d.Def_ProcessingNetworks_CTMCFoster_IsStationaryChain

open scoped ENNReal

namespace UniformizedStationaryAux

open ProcessingNetworks.CTMCFoster MatrixAnalytic.ProductForm

variable {S : Type*} [Countable S] [DecidableEq S] {Λ : S → S → ℝ}

/-- The off-diagonal inflow `∑_{i ≠ j} π(i) Λ(i, j)`. -/
noncomputable def inflow (Λ : S → S → ℝ) (π : PMF S) (j : S) : ℝ≥0∞ :=
  ∑' i, if i = j then 0 else π i * ENNReal.ofReal (Λ i j)

theorem lhs_eq (hΛ : IsGeneratorC Λ) {η : ℝ} (hle : ∀ i, holdRate Λ i ≤ η) (π : PMF S)
    (j : S) (hη : 0 < η) :
    ∑' i, π i * uniformizedPMF hΛ hle i j =
      π j * ENNReal.ofReal (1 - holdRate Λ j / η) + inflow Λ π j / ENNReal.ofReal η := by
  rw [ENNReal.tsum_eq_add_tsum_ite j]
  congr 1
  · show π j * ENNReal.ofReal (if j = j then 1 - holdRate Λ j / η else Λ j j / η) = _
    rw [if_pos rfl]
  · unfold inflow
    rw [div_eq_mul_inv, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun i => ?_
    split_ifs with h1
    · simp
    · show π i * ENNReal.ofReal (if j = i then 1 - holdRate Λ i / η else Λ i j / η) = _
      rw [if_neg (Ne.symm h1), ENNReal.ofReal_div_of_pos hη, div_eq_mul_inv, mul_assoc]

theorem rhs_eq (hΛ : IsGeneratorC Λ) (π : PMF S) (y : S) :
    ∑' x, π x * ENNReal.ofReal (holdRate Λ x) * jumpPMF hΛ x y = inflow Λ π y := by
  unfold inflow
  refine tsum_congr fun x => ?_
  have hq : 0 < holdRate Λ x := neg_pos.mpr (hΛ.2.1 x)
  show π x * ENNReal.ofReal (holdRate Λ x) * ENNReal.ofReal (jumpP Λ x y) = _
  by_cases h : x = y
  · subst h
    simp [jumpP]
  · rw [if_neg h, jumpP, if_neg (Ne.symm h), mul_assoc, ← ENNReal.ofReal_mul hq.le,
      mul_div_cancel₀ _ hq.ne']

end UniformizedStationaryAux

open UniformizedStationaryAux ProcessingNetworks.CTMCFoster MatrixAnalytic.ProductForm in
theorem solution {S : Type*} [Countable S] [DecidableEq S] {Λ : S → S → ℝ}
    (hΛ : IsGeneratorC Λ) {η : ℝ} (hle : ∀ i, holdRate Λ i ≤ η) (π : PMF S) :
    IsStationaryChain (uniformizedPMF hΛ hle) π ↔
      ProcessingNetworks.Stability.IsStationaryDistribution (jumpPMF hΛ) (holdRate Λ) π := by
  unfold IsStationaryChain ProcessingNetworks.Stability.IsStationaryDistribution
  refine forall_congr' fun j => ?_
  have hq : 0 < holdRate Λ j := neg_pos.mpr (hΛ.2.1 j)
  have hη : 0 < η := hq.trans_le (hle j)
  have hη0 : ENNReal.ofReal η ≠ 0 := by simpa using hη
  have hηt : ENNReal.ofReal η ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [lhs_eq hΛ hle π j hη, rhs_eq hΛ π j]
  set c : ℝ≥0∞ := ENNReal.ofReal (holdRate Λ j / η) with hc
  have hc1 : c ≤ 1 := ENNReal.ofReal_le_one.mpr ((div_le_one hη).mpr (hle j))
  have h1c : ENNReal.ofReal (1 - holdRate Λ j / η) = 1 - c := by
    rw [ENNReal.ofReal_sub 1 (div_nonneg hq.le hη.le), ENNReal.ofReal_one]
  have hπt : π j ≠ ⊤ := PMF.apply_ne_top π j
  have hD : π j * c ≤ π j := mul_le_of_le_one_right' hc1
  have hcdiv : c = ENNReal.ofReal (holdRate Λ j) / ENNReal.ofReal η := by
    rw [hc, ENNReal.ofReal_div_of_pos hη]
  rw [h1c, ENNReal.mul_sub (fun _ _ => hπt), mul_one]
  have hsub : π j - π j * c ≠ ⊤ := ne_top_of_le_ne_top hπt tsub_le_self
  constructor
  · intro h
    have h2 : inflow Λ π j / ENNReal.ofReal η = π j * c := by
      have : (π j - π j * c) + inflow Λ π j / ENNReal.ofReal η = (π j - π j * c) + π j * c := by
        rw [h, tsub_add_cancel_of_le hD]
      exact (ENNReal.add_right_inj hsub).mp this
    rw [hcdiv, ← mul_div_assoc] at h2
    calc inflow Λ π j = inflow Λ π j / ENNReal.ofReal η * ENNReal.ofReal η :=
          (ENNReal.div_mul_cancel hη0 hηt).symm
      _ = π j * ENNReal.ofReal (holdRate Λ j) / ENNReal.ofReal η * ENNReal.ofReal η := by rw [h2]
      _ = π j * ENNReal.ofReal (holdRate Λ j) := ENNReal.div_mul_cancel hη0 hηt
  · intro h
    rw [h, hcdiv, mul_div_assoc, tsub_add_cancel_of_le]
    rw [← hcdiv]
    exact hD
