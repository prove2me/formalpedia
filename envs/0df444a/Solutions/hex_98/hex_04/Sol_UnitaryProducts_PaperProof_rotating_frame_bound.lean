-- Prove2me | solution 1 for UnitaryProducts.PaperProof.rotating_frame_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:15:48.939251+00:00
-- url     : https://prove2.me/submissions/d2ee0acf-8ab1-4e9d-949b-c52cb564b6df

module
public import Definitions.hex_80.hex_b4.Def_UnitaryProducts_PaperProof_ThmComparison
public import Definitions.hex_a6.hex_09.Def_UnitaryProducts_PaperProof_RotatingFrame
public import Theorems.hex_68.hex_82.Thm_UnitaryProducts_PaperProof_frame_bound_representative
public import Theorems.hex_2c.hex_9e.Thm_UnitaryProducts_PaperProof_frameIntegral_deriv_ae

set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution {a b : ℝ} (hab : a ≤ b) {K G U V : ℝ → 𝕄}
    (hKr : IsRegulated K a b) (hGr : IsRegulated G a b)
    (hU : IsEvolution K U a b) (hV : IsEvolution G V a b) :
    |‖V b - U b‖ - ‖frameIntegral K G V a b‖| ≤
      ‖∫ t in a..b, star (U t) * V t * deriv (frameIntegral K G V a) t * frameIntegral K G V a t‖ ∧
    ‖∫ t in a..b, star (U t) * V t * deriv (frameIntegral K G V a) t * frameIntegral K G V a t‖ ≤
      ∫ t in a..b, ‖deriv (frameIntegral K G V a) t * frameIntegral K G V a t‖ := by
  have hae := frameIntegral_deriv_ae hab hKr hGr hV.1
  have hleft : (∫ t in a..b, star (U t) * V t * deriv (frameIntegral K G V a) t *
      frameIntegral K G V a t) =
      ∫ t in a..b, star (U t) * V t * frameIntegrand K G V t * frameIntegral K G V a t := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hae] with t ht hti
    rw [ht hti]
  have hright : (∫ t in a..b, ‖deriv (frameIntegral K G V a) t * frameIntegral K G V a t‖) =
      ∫ t in a..b, ‖frameIntegrand K G V t * frameIntegral K G V a t‖ := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hae] with t ht hti
    rw [ht hti]
  rw [hleft, hright]
  exact frame_bound_representative hab hKr hGr hU hV
end UnitaryProducts.PaperProof
