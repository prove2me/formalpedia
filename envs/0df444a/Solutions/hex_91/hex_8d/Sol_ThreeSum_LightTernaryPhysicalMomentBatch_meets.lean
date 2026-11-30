-- Prove2me | solution 1 for ThreeSum.LightTernaryPhysicalMomentBatch.meets
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T11:12:49.586433+00:00
-- url     : https://prove2.me/submissions/9cda7cf4-25e7-47d3-90fc-965976196221

import Definitions.hex_8d.hex_83.Def_Submission_ThreeSum_LightTernaryMomentBatch
import Definitions.hex_f2.hex_7a.Def_Submission_ThreeSum_TernaryPhysicalMomentSupport
import Definitions.hex_4d.hex_0b.Def_Submission_ThreeSum_LightTernaryPhysicalMomentBatch
import Theorems.hex_12.hex_8f.Thm_Light_getElem_powList
import Theorems.hex_1a.hex_92.Thm_Light_length_powList
import Theorems.hex_6a.hex_65.Thm_Light_sameFrame_cons_cons
import Theorems.hex_28.hex_2d.Thm_Light_sameFrame_cons_nil
import Theorems.hex_23.hex_a8.Thm_Light_sameFrame_nil
import Theorems.hex_fb.hex_aa.Thm_Light_sameFrame_nil_cons
import Theorems.hex_db.hex_15.Thm_Light_toNat_natCast_add_natCast
import Theorems.hex_1e.hex_4d.Thm_ThreeSum_LightFiniteTable_meets
import Theorems.hex_6e.hex_38.Thm_ThreeSum_LightMomentDeterminant_eval_prodCircuits
import Theorems.hex_93.hex_d5.Thm_ThreeSum_LightMomentDeterminant_eval_sumCircuits
import Theorems.hex_86.hex_2e.Thm_ThreeSum_LightMomentZeroDetector_atoms_target
import Theorems.hex_25.hex_ca.Thm_ThreeSum_LightMomentZeroDetector_meets
import Theorems.hex_0a.hex_05.Thm_ThreeSum_LightSignedFiniteTable_meets
import Theorems.hex_2a.hex_48.Thm_ThreeSum_LightTernaryMomentBatch_Procs_meets
import Theorems.hex_29.hex_d7.Thm_ThreeSum_LightTernaryMomentBatch_flag_zero
import Theorems.hex_3a.hex_57.Thm_ThreeSum_LightTernaryMomentGather_meets
import Theorems.hex_bd.hex_8c.Thm_ThreeSum_LightTernaryMomentRow_Procs_meets
import Theorems.hex_7b.hex_92.Thm_ThreeSum_SubsetAddress_isMask_zero
import Theorems.hex_3b.hex_95.Thm_ThreeSum_SubsetAddress_layerOffset_zero
import Theorems.hex_75.hex_0d.Thm_ThreeSum_SubsetAddress_natPositions_card
import Theorems.hex_28.hex_92.Thm_ThreeSum_SubsetAddress_weight_zero
import Theorems.hex_1c.hex_54.Thm_ThreeSum_TernaryPhysicalMomentSupport_grouped_moment
import Theorems.hex_f3.hex_8a.Thm_ThreeSum_TernaryPhysicalMomentSupport_target_iff
import Theorems.hex_b1.hex_c6.Thm_ThreeSum_TernaryPhysicalMomentSupport_values_injective
import Theorems.hex_16.hex_2c.Thm_ThreeSum_TernaryPhysicalMomentSupport_weights_positive
attribute [local simp] Light.getElem_powList
attribute [local simp] Light.length_powList
attribute [local simp] Light.sameFrame_cons_cons
attribute [local simp] Light.sameFrame_cons_nil
attribute [local simp] Light.sameFrame_nil
attribute [local simp] Light.sameFrame_nil_cons
attribute [local simp] Light.toNat_natCast_add_natCast
attribute [local simp] ThreeSum.LightMomentDeterminant.eval_prodCircuits
attribute [local simp] ThreeSum.LightMomentDeterminant.eval_sumCircuits
attribute [local simp] ThreeSum.LightMomentZeroDetector.atoms_target
attribute [local simp] ThreeSum.LightTernaryMomentBatch.flag_zero
attribute [local simp] ThreeSum.SubsetAddress.isMask_zero
attribute [local simp] ThreeSum.SubsetAddress.layerOffset_zero
attribute [local simp] ThreeSum.SubsetAddress.natPositions_card
attribute [local simp] ThreeSum.SubsetAddress.weight_zero



set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.LightTernaryPhysicalMomentBatch
open Light TernaryPhysicalMomentSupport FiniteMomentZeroDetector
open scoped BigOperators
variable {lim : Limits} {P : Program} {d : ℕ}
namespace ThreeSum.LightTernaryPhysicalMomentBatch
theorem _root_.solution {H pMain records count originalA originalCount matrix scratch U : ℕ}
    (S : LightTernaryMomentBatch.Procs H P pMain)
    (Pair : ℕ→Type*) [∀ i, Fintype (Pair i)]
    (mode mass : ∀ i, Pair i→ℤ) (position : ℕ→ℕ) (A : ℕ→ℤ) (μ : ℕ→ℤ)
    (hw : (lim.space : ℤ)≤lim.word) (hd : d+1<lim.depth)
    (hrecords : records+3*count≤scratch) (hAarray : originalA+originalCount≤scratch)
    (hmatrix : matrix+(2*H+1)*count≤scratch) (hspace : scratch+(2*H+1)≤lim.space)
    (hpositions : ∀ i<count, position i<originalCount)
    (hpositionRead : ∀ i<count, μ (records+3*i)=(position i : ℤ))
    (hAread : ∀ j<originalCount, μ (originalA+j)=A j)
    (hA : ∀ j<originalCount, |A j|≤(U : ℤ))
    (hword : max (U : ℤ) (LightMomentDeterminant.wordBound U H)≤lim.word)
    (hpositive : ∀ i<count, ∀ a, 0<mass i a)
    (hsupport : ∀ i<count, (support (mode i)).card≤H)
    (hmabs : ∀ i<count, ∀ k≤2*H, |∑ a, mass i a*mode i a^k|≤(U : ℤ))
    (hm : ∀ i<count, ∀ k≤2*H, μ (matrix+k*count+i)=∑ a, mass i a*mode i a^k) :
    Meets lim P pMain d [records,count,originalA,originalCount,matrix,scratch] μ
      (LightTernaryMomentBatch.time H count)
      (fun r ν => r=(if ∃ i<count, ∃ a, mode i a=A (position i) then 1 else 0 : ℤ) ∧
        Kept μ ν scratch) := by
  classical
  let t : ℕ→ℕ := fun i => (support (mode i)).card
  let v : ∀ i, Fin (t i)→ℤ := fun i => values (mode i)
  let w : ∀ i, Fin (t i)→ℤ := fun i => weights (mode i) (mass i)
  have hv : ∀ i<count, Function.Injective (v i) := fun i hi => values_injective (mode i)
  have hwgt : ∀ i<count, ∀ a, w i a≠0 := by
    intro i hi a
    exact ne_of_gt (weights_positive (mode i) (mass i) (hpositive i hi) a)
  have hmabs' : ∀ i<count, ∀ k≤2*H, |moment (v i) (w i) k|≤(U : ℤ) := by
    intro i hi k hk
    change |moment (values (mode i)) (weights (mode i) (mass i)) k|≤(U : ℤ)
    rw [grouped_moment]
    exact hmabs i hi k hk
  have hm' : ∀ i<count, ∀ k≤2*H,
      μ (matrix+k*count+i)=moment (v i) (w i) k := by
    intro i hi k hk
    change μ (matrix+k*count+i)=moment (values (mode i)) (weights (mode i) (mass i)) k
    rw [grouped_moment]
    exact hm i hi k hk
  have hh := S.meets (μ := μ) position t A v w hw hd hrecords hAarray hmatrix hspace
    hpositions hpositionRead hAread hA hword hv hwgt hsupport hmabs' hm'
  have he : (∃ i<count, ∃ a, v i a=A (position i)) ↔
      ∃ i<count, ∃ a, mode i a=A (position i) := by
    constructor
    · rintro ⟨i,hi,ha⟩
      exact ⟨i,hi,(target_iff (mode i) (A (position i))).mp ha⟩
    · rintro ⟨i,hi,ha⟩
      exact ⟨i,hi,(target_iff (mode i) (A (position i))).mpr ha⟩
  simpa only [he] using hh
end ThreeSum.LightTernaryPhysicalMomentBatch
