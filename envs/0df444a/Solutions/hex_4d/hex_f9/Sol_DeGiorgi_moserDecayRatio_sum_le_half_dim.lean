-- Prove2me | solution 1 for DeGiorgi.moserDecayRatio_sum_le_half_dim
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:53:39.211881+00:00
-- url     : https://prove2.me/submissions/cf7bdebc-08c8-4a61-a049-e72276c66bf9

import Definitions.hex_52.hex_de.Def_DeGiorgi_MoserIteration_CutoffPrep_PreEstimate
import Mathlib.Topology.MetricSpace.Thickening
import Definitions.hex_ff.hex_8c.Def_DeGiorgi_MoserIteration_Iteration
import Theorems.hex_15.hex_41.Thm_DeGiorgi_moserDecayRatio_lt_one
import Theorems.hex_db.hex_5f.Thm_DeGiorgi_moserDecayRatio_nonneg


set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
namespace DeGiorgi
theorem _root_.solution
    (hd : 2 < (d : ℝ)) (n : ℕ) :
    Finset.sum (Finset.range n) (fun i => moserDecayRatio d ^ i) ≤ (d : ℝ) / 2 := by
  have hq_nonneg : 0 ≤ moserDecayRatio d :=
    moserDecayRatio_nonneg (d := d) hd
  have hq_lt_one : moserDecayRatio d < 1 :=
    moserDecayRatio_lt_one (d := d) hd
  have hsumm : Summable (fun i : ℕ => moserDecayRatio d ^ i) :=
    summable_geometric_of_lt_one hq_nonneg hq_lt_one
  have hsum_le :
      Finset.sum (Finset.range n) (fun i => moserDecayRatio d ^ i) ≤
        ∑' i : ℕ, moserDecayRatio d ^ i := by
    exact hsumm.sum_le_tsum (s := Finset.range n) (by
      intro i hi
      exact pow_nonneg hq_nonneg i)
  refine hsum_le.trans_eq ?_
  rw [tsum_geometric_of_lt_one hq_nonneg hq_lt_one, moserDecayRatio]
  have hd_ne : (d : ℝ) ≠ 0 := by
    exact_mod_cast (NeZero.ne d)
  field_simp [hd_ne]
  ring
end DeGiorgi
