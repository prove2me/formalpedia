-- Prove2me | solution 1 for DeGiorgi.moserExactRegPow_tendsto_rpow_of_nonneg_lt_N
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:45:03.428899+00:00
-- url     : https://prove2.me/submissions/0250e7d0-8c1d-4c2b-aa7a-fffe15ebae8c

import Definitions.hex_f5.hex_55.Def_DeGiorgi_MoserIteration_CutoffPrep_Profiles
import Definitions.hex_29.hex_d5.Def_DeGiorgi_MoserIteration_CutoffPrep_ExactRegularization
import Theorems.hex_4c.hex_ec.Thm_DeGiorgi_moserEpsSeq_pos
import Theorems.hex_99.hex_ff.Thm_DeGiorgi_tendsto_moserEpsSeq
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_94.hex_eb.Thm_DeGiorgi_MemW01p_add
import Theorems.hex_b6.hex_9b.Thm_DeGiorgi_MemW01p_sub
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
import Theorems.hex_a6.hex_a1.Thm_DeGiorgi_moserExactRegPow_eq_shifted_of_nonneg_le_N
import Theorems.hex_75.hex_16.Thm_P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827
attribute [local simp] DeGiorgi.EllipticCoeff.ellipticityRatio_def
attribute [local simp] DeGiorgi.NormalizedEllipticCoeff.lam_eq_one
attribute [local simp] DeGiorgi.matMulE_apply
attribute [local simp] DeGiorgi.matMulE_ofLp
attribute [local simp] P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827



set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
namespace DeGiorgi
theorem _root_.solution
    {N p t : ℝ}
    (ht0 : 0 ≤ t) (htN : t < N) (hp : 1 < p) :
    Tendsto (fun n : ℕ => moserExactRegPow (moserEpsSeq n) N p t)
      atTop (nhds (t ^ (p / 2))) := by
  have hp_half_nonneg : 0 ≤ p / 2 := by linarith
  have hp_half_pos : 0 < p / 2 := by linarith
  have hsum :
      Tendsto (fun n : ℕ => moserEpsSeq n + t) atTop (nhds (0 + t)) :=
    tendsto_moserEpsSeq.add tendsto_const_nhds
  have hpow :
      Tendsto (fun n : ℕ => (moserEpsSeq n + t) ^ (p / 2)) atTop (nhds ((0 + t) ^ (p / 2))) :=
    hsum.rpow_const (Or.inr hp_half_nonneg)
  have hpow0 :
      Tendsto (fun n : ℕ => moserEpsSeq n ^ (p / 2)) atTop (nhds (0 ^ (p / 2))) :=
    tendsto_moserEpsSeq.rpow_const (Or.inr hp_half_nonneg)
  have hsub :
      Tendsto (fun n : ℕ => (moserEpsSeq n + t) ^ (p / 2) - moserEpsSeq n ^ (p / 2))
        atTop (nhds ((0 + t) ^ (p / 2) - 0 ^ (p / 2))) := by
    exact hpow.sub hpow0
  have heq :
      (fun n : ℕ => moserExactRegPow (moserEpsSeq n) N p t) =ᶠ[atTop]
        (fun n : ℕ => (moserEpsSeq n + t) ^ (p / 2) - moserEpsSeq n ^ (p / 2)) := by
    exact Filter.Eventually.of_forall fun n => by
      simpa using
        (moserExactRegPow_eq_shifted_of_nonneg_le_N
          (ε := moserEpsSeq n) (N := N) (p := p) (hε := moserEpsSeq_pos n) ht0 htN.le)
  simpa [zero_add, Real.zero_rpow hp_half_pos.ne'] using Tendsto.congr' heq.symm hsub
end DeGiorgi
