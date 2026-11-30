-- Prove2me | solution 1 for GlobalTheory.LoopV.ExpGroup.exp_group
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T03:24:10.515965+00:00
-- url     : https://prove2.me/submissions/bb0c276f-c127-474e-8abf-43a338ba0b8e

import Mathlib
import Definitions.hex_cb.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OfRoots
import Definitions.hex_e0.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExponentialUnipotentStabilizer
import Theorems.hex_b5.hex_39.Thm_GlobalTheory_LoopV_ExpGroup_strUp_iff
import Theorems.hex_a3.hex_23.Thm_GlobalTheory_LoopV_ExpGroup_expT_mul_neg
import Theorems.hex_6c.hex_9e.Thm_GlobalTheory_LoopV_ExpGroup_lie_mul
import Theorems.hex_cc.hex_1c.Thm_GlobalTheory_LoopV_ExpGroup_lie_expT
import Theorems.hex_a0.hex_ce.Thm_GlobalTheory_LoopV_ExpGroup_ent_mul
import Theorems.hex_32.hex_37.Thm_GlobalTheory_LoopV_ExpGroup_ent_expT
import Theorems.hex_b1.hex_db.Thm_GlobalTheory_LoopV_ExpGroup_exists_expT
import Theorems.hex_a5.hex_39.Thm_GlobalTheory_LoopV_ExpGroup_one_add_mem_stabU

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Matrix Formalism.MainNotions.S GlobalTheory.LoopV
open scoped ENNReal Classical
open GlobalTheory GlobalTheory.LoopV GlobalTheory.LoopV.ExpGroup
variable {K : Type} [Field K] {N : ℕ}
variable [NumberField K]
namespace GlobalTheory.LoopV.ExpGroup
theorem _root_.solution : ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (Z : Matrix (Fin N) (Fin N) K) (I : Ideal (𝓞 K)), Z.det ≠ 0 → (∀ x ∈ lieU Z, EntIn (Ideal.span {(N.factorial : 𝓞 K)} * I) x → expT x ∈ stabU Z ∧ EntIn I (expT x - 1) ∧ expT x * expT (-x) = 1) ∧ ∀ x ∈ lieU Z, ∀ y ∈ lieU Z, EntIn (Ideal.span {(N.factorial : 𝓞 K)} * I) x → EntIn (Ideal.span {(N.factorial : 𝓞 K)} * I) y → ∃ z ∈ lieU Z, EntIn (Ideal.span {(N.factorial : 𝓞 K)} * I) z ∧ expT x * expT y = expT z := by
  intro K _ _ N Z I hZ
  refine ⟨fun x hx hxe => ?_, fun x hx y hy hxe hye => ?_⟩
  · have hxl : x ∈ lieSub Z := hx
    have hx' : StrUp x ∧ StrLo (Z * x * Z.adjugate) := hx
    have hxe' : x ∈ ent K N (Ideal.span {(N.factorial : 𝓞 K)} * I) := hxe
    have hx1 : x ∈ fil K N 1 := strUp_iff.mp hx'.1
    refine ⟨?_, ?_, expT_mul_neg hx1⟩
    · have h := one_add_mem_stabU hZ (lie_expT hZ hxl)
      rwa [show 1 + (expT x - 1) = expT x by abel] at h
    · have h : ∀ i j, ∃ o ∈ Ideal.span {(N.factorial : 𝓞 K)} * I,
          ((o : 𝓞 K) : K) = (expT x - 1) i j := ent_expT hx1 hxe'
      intro i j
      obtain ⟨o, ho, e⟩ := h i j
      have hle : Ideal.span {(N.factorial : 𝓞 K)} * I ≤ I := Ideal.mul_le_right
      exact ⟨o, hle ho, e⟩
  · have hxl : x ∈ lieSub Z := hx
    have hyl : y ∈ lieSub Z := hy
    have hx' : StrUp x ∧ StrLo (Z * x * Z.adjugate) := hx
    have hy' : StrUp y ∧ StrLo (Z * y * Z.adjugate) := hy
    have hxe' : x ∈ ent K N (Ideal.span {(N.factorial : 𝓞 K)} * I) := hxe
    have hye' : y ∈ ent K N (Ideal.span {(N.factorial : 𝓞 K)} * I) := hye
    have hx1 : x ∈ fil K N 1 := strUp_iff.mp hx'.1
    have hy1 : y ∈ fil K N 1 := strUp_iff.mp hy'.1
    have ex := lie_expT hZ hxl
    have ey := lie_expT hZ hyl
    have fx := ent_expT hx1 hxe'
    have fy := ent_expT hy1 hye'
    have e : expT x * expT y
        = 1 + ((expT x - 1) + (expT y - 1) + (expT x - 1) * (expT y - 1)) := by noncomm_ring
    obtain ⟨z, hzl, hze, hz⟩ := exists_expT hZ (add_mem (add_mem ex ey) (lie_mul hZ ex ey))
      (add_mem (add_mem fx fy) (ent_mul fx fy))
    exact ⟨z, hzl, hze, e.trans hz⟩
end GlobalTheory.LoopV.ExpGroup
