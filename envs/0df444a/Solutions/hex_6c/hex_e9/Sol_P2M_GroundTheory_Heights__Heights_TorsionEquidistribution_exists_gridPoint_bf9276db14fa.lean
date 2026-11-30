-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_TorsionEquidistribution_exists_gridPoint_bf9276db14fa
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:15:23.480141+00:00
-- url     : https://prove2.me/submissions/f0f52813-7307-42bd-8e03-837d7a60c6ed

import Mathlib
import Definitions.hex_17.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_FactorialBounds_Statements
import Definitions.hex_e4.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_FactorialBounds_PTorsionEquidistribution
import Theorems.hex_8d.hex_14.Thm_P2M_GroundTheory_Heights__Heights_TorsionEquidistribution_coe_intCast_eq_zero_401af4ab2d0e
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MeasureTheory Filter Metric Set Topology
noncomputable section
open GroundTheory.Heights₂.Heights.TorsionEquidistribution
namespace GroundTheory.Heights₂.Heights.TorsionEquidistribution
theorem _root_.solution {n m : ℕ} (hm : 0 < m) {x : Fin n → AddCircle (1 : ℝ)}
    (hx : x ∈ torusTorsion n m) :
    ∃ j ∈ Fintype.piFinset (fun _ : Fin n => Finset.Ico (0 : ℤ) m), gridPoint n m j = x := by
  have hx' : m • x = 0 := hx
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have key : ∀ i, ∃ k : ℤ, 0 ≤ k ∧ k < m ∧
      ((((k : ℝ) / m : ℝ)) : AddCircle (1 : ℝ)) = x i := by
    intro i
    obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (x i)
    have h1 : m • x i = 0 := by simpa using congrFun hx' i
    rw [← ht] at h1
    change m • ((t : ℝ) : AddCircle (1 : ℝ)) = 0 at h1
    rw [← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff] at h1
    obtain ⟨q, hq⟩ := h1
    have hq' : (q : ℝ) = m * t := by simpa using hq
    refine ⟨q % m, Int.emod_nonneg _ (by exact_mod_cast hm.ne'),
      Int.emod_lt_of_pos _ (by exact_mod_cast hm), ?_⟩
    have hd := Int.emod_add_ediv_mul q m
    have hdiv : ((q % (m : ℤ) : ℤ) : ℝ) / m = t - ((q / (m : ℤ) : ℤ) : ℝ) := by
      have hd' : ((q % (m : ℤ) : ℤ) : ℝ) + ((q / (m : ℤ) : ℤ) : ℝ) * (m : ℝ) = q := by
        exact_mod_cast hd
      rw [div_eq_iff hm'.ne']
      linear_combination hd' + hq'
    rw [hdiv, AddCircle.coe_sub, coe_intCast_eq_zero, sub_zero, ← ht]
  choose k hk0 hkm hk using key
  exact ⟨k, Fintype.mem_piFinset.2 fun i => Finset.mem_Ico.2 ⟨hk0 i, hkm i⟩, funext hk⟩
end GroundTheory.Heights₂.Heights.TorsionEquidistribution
