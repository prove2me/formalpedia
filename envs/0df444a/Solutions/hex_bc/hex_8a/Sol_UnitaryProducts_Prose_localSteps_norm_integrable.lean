-- Prove2me | solution 1 for UnitaryProducts.Prose.localSteps_norm_integrable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:24:19.195399+00:00
-- url     : https://prove2.me/submissions/500929ae-057c-470a-98dd-fe8c28d255fc

module
public import Definitions.hex_d4.hex_e6.Def_UnitaryProducts_Spectral_BandTransfer
public import Definitions.hex_bc.hex_e4.Def_UnitaryProducts_Approximation_MidpointError
public import Theorems.hex_f0.hex_1a.Thm_UnitaryProducts_Regulated_intervalIntegrable_on


set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology ENNReal
open Complex Set MeasureTheory Filter
noncomputable section
open UnitaryProducts UnitaryProducts.Prose
open UnitaryProducts.Paper
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Prose
theorem _root_.solution {H : ℝ → 𝕄} {T : ℝ} (hT : 0 < T)
    (hreg : IsRegulated H 0 T) {n : ℕ} {t : ℕ → ℝ}
    (ht : (variationCheckpoints H T n).2.1 t) {j : ℕ} (hj : j < n) (c : 𝕄) :
    IntervalIntegrable (fun x ↦ ‖H x - c‖) volume (t j) (t (j + 1)) :=
  (((hreg.intervalIntegrable_on hT.le).mono_set (by
    rw [uIcc_of_le (ht.1 (Nat.le_succ j)), uIcc_of_le hT.le]
    exact Icc_subset_Icc (ht.2.1 ▸ ht.1 (Nat.zero_le j)) (ht.2.2 ▸ ht.1 hj))).sub
    (intervalIntegrable_const (c := c))).norm
end UnitaryProducts.Prose
