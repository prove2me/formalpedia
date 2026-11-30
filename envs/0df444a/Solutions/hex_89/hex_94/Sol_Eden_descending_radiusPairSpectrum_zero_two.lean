-- Prove2me | solution 1 for Eden.descending_radiusPairSpectrum_zero_two
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T14:05:38.749298+00:00
-- url     : https://prove2.me/submissions/0cc9ad7c-558a-4594-98f3-2760d7bbd104

import Definitions.hex_32.hex_3a.Def_Eden_KaplanYorke
import Definitions.hex_3a.hex_bc.Def_Eden_SpectrumTable
import Theorems.hex_43.hex_df.Thm_Eden_amplitudeSq_at_zero
import Theorems.hex_38.hex_66.Thm_Eden_amplitudeSq_zero_time
import Theorems.hex_8e.hex_85.Thm_Eden_antitone_eq_of_multiset_eq
import Theorems.hex_04.hex_e7.Thm_Eden_blockRotation_apply
import Theorems.hex_bc.hex_22.Thm_Eden_descending_antitone
import Theorems.hex_ce.hex_a1.Thm_Eden_diagonalLinear_apply
import Theorems.hex_91.hex_f6.Thm_Eden_evolution_zero_time
import Theorems.hex_8a.hex_63.Thm_Eden_multiset_descending
import Theorems.hex_35.hex_2d.Thm_Eden_planarAmplitude_zero_time
import Theorems.hex_43.hex_fa.Thm_Eden_planarX_origin
import Theorems.hex_30.hex_89.Thm_Eden_planarX_zero_time
import Theorems.hex_67.hex_15.Thm_Eden_planarY_origin
import Theorems.hex_b6.hex_92.Thm_Eden_planarY_zero_time
import Theorems.hex_2c.hex_0d.Thm_Eden_radialAmplitude_zero_time
import Theorems.hex_16.hex_48.Thm_Eden_radialDiscriminant_at_two
import Theorems.hex_d7.hex_12.Thm_Eden_radialDiscriminant_at_zero
import Theorems.hex_2c.hex_e1.Thm_Eden_radialDiscriminant_zero_time
import Theorems.hex_4f.hex_a4.Thm_Eden_squaredRadiusEvolution_at_one
import Theorems.hex_3f.hex_44.Thm_Eden_squaredRadiusEvolution_at_two
import Theorems.hex_0a.hex_3b.Thm_Eden_squaredRadiusEvolution_at_zero
import Theorems.hex_d0.hex_b4.Thm_Eden_squaredRadiusEvolution_zero_time
attribute [local simp] Eden.amplitudeSq_at_zero
attribute [local simp] Eden.amplitudeSq_zero_time
attribute [local simp] Eden.blockRotation_apply
attribute [local simp] Eden.diagonalLinear_apply
attribute [local simp] Eden.evolution_zero_time
attribute [local simp] Eden.planarAmplitude_zero_time
attribute [local simp] Eden.planarX_origin
attribute [local simp] Eden.planarX_zero_time
attribute [local simp] Eden.planarY_origin
attribute [local simp] Eden.planarY_zero_time
attribute [local simp] Eden.radialAmplitude_zero_time
attribute [local simp] Eden.radialDiscriminant_at_two
attribute [local simp] Eden.radialDiscriminant_at_zero
attribute [local simp] Eden.radialDiscriminant_zero_time
attribute [local simp] Eden.squaredRadiusEvolution_at_one
attribute [local simp] Eden.squaredRadiusEvolution_at_two
attribute [local simp] Eden.squaredRadiusEvolution_at_zero
attribute [local simp] Eden.squaredRadiusEvolution_zero_time


section
noncomputable section
namespace Eden
private theorem descending_eq_of_antitone_and_multiset {f g : Fin 5 → ℝ}
    (hg : Antitone g) (hm : Finset.univ.val.map f = Finset.univ.val.map g) :
    descending f = g :=
  antitone_eq_of_multiset_eq (descending_antitone _) hg ((multiset_descending _).trans hm)
end Eden
end
end

set_option autoImplicit true
noncomputable section
open Eden
namespace Eden
theorem _root_.solution {c : ℝ} (hc : 4 < c) :
    descending (radiusPairSpectrum c 0 2) = ![0, -2, -2, -4, -c] := by
  apply descending_eq_of_antitone_and_multiset
  · rw [Fin.antitone_iff_succ_le]
    intro i
    fin_cases i <;> simp
    all_goals linarith
  · norm_num [radiusPairSpectrum, radialRate, tangentialRate, Fin.univ_val_map,
      List.ofFn_succ, List.ofFn_zero, ← Multiset.cons_coe, ← Multiset.singleton_add]
    ac_rfl
end Eden
