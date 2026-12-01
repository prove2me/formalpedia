-- Prove2me | solution 1 for GreedyUniformity.abs_mixedSpiderNoncenterFormula_tuned_sub_uniform
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T19:09:33.470048+00:00
-- url     : https://prove2.me/submissions/253e3001-f2ef-46bb-aaae-78cca5a3b426

module
public import Definitions.hex_f9.hex_d4.Def_GreedyUniformity_MixedSpiderCertificate
public import Definitions.hex_dd.hex_bc.Def_GreedyUniformity_MixedSpiderBiasFormula
public import Theorems.hex_5c.hex_73.Thm_GreedyUniformity_mixedSpiderUniformMass_eq
public import Theorems.hex_7d.hex_d9.Thm_GreedyUniformity_mixedSpider_tuned_A_add_W_pos
public import Theorems.hex_cd.hex_43.Thm_GreedyUniformity_mixedSpiderNoncenterFormula_tuned_sub_uniform


set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open GreedyUniformity
namespace GreedyUniformity
theorem _root_.solution
    {k j : ℕ} (hk : 0 < k) (hj : j ≤ k) :
    |mixedSpiderNoncenterFormula k (mixedSpiderTunedL k) j -
        mixedSpiderUniformMass k| =
      (1 / (2 ^ k : ℚ)) *
        (|mixedSpiderW k j| /
          (mixedSpiderA k *
            (mixedSpiderA k + mixedSpiderW k j))) := by
  rw [mixedSpiderUniformMass_eq,
    mixedSpiderNoncenterFormula_tuned_sub_uniform hk hj]
  have hN : 0 < (2 ^ k : ℚ) := by positivity
  have hA : 0 < mixedSpiderA k := by
    unfold mixedSpiderA
    positivity
  have hAW : 0 < mixedSpiderA k + mixedSpiderW k j :=
    mixedSpider_tuned_A_add_W_pos hj
  rw [abs_div, abs_mul, abs_mul, abs_of_pos hN,
    abs_of_pos hA, abs_of_pos hAW]
  field_simp
end GreedyUniformity
