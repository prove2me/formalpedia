-- Prove2me | solution 1 for UnitaryProducts.Paper.jrs_coefficient_tracked_exactGap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T20:42:23.638951+00:00
-- url     : https://prove2.me/submissions/e010e09c-c71c-4b24-b1ac-f6f5791e6997

module
public import Definitions.hex_42.hex_c6.Def_UnitaryProducts_Spectral_CircularBands
public import Definitions.hex_76.hex_21.Def_UnitaryProducts_Spectral_TrackedBandGap
public import Theorems.hex_e4.hex_22.Thm_UnitaryProducts_Paper_exactGap_le_gb
public import Theorems.hex_e9.hex_b7.Thm_UnitaryProducts_Paper_exactGap_pos_gb
public import Theorems.hex_38.hex_14.Thm_UnitaryProducts_Paper_jrs_coefficient_tracked_band


set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
open Complex Set Real
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Paper
theorem _root_.solution (F : ℝ → 𝕄)
    (hF : ∀ s ∈ Icc (0 : ℝ) 1, (F s).IsHermitian) (m : ℕ) (B : ℝ → Set ℝ)
    (hC : ContDiffOn ℝ 2 F (Icc 0 1)) (hband : (band F hF m B).1)
    (hout : ∀ s (hs : s ∈ Icc (0 : ℝ) 1), ∃ i, (hF s hs).eigenvalues i ∉ B s)
    (hcont : ContinuousOn (exactGap F hF B) (Icc 0 1)) :
    (jrsCoefficientTracked F hF m (exactGap F hF B) B).1 :=
  (jrs_coefficient_tracked_band F hF m _ B).1.2
    ⟨hC, hcont, fun s hs ↦ ⟨exactGap_pos_gb F hF m B hband hout s hs,
      fun _ _ hi hj ↦ exactGap_le_gb F hF B hs hi hj⟩, hband⟩
end UnitaryProducts.Paper
