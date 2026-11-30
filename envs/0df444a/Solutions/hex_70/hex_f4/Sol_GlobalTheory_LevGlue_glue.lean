-- Prove2me | solution 1 for GlobalTheory.LevGlue.glue
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:27:09.984957+00:00
-- url     : https://prove2.me/submissions/710c0c97-1d85-41d5-b59d-cc9eaa34733a

import Mathlib
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_95.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerTowerQqPowLevelEqQ
import Definitions.hex_20.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDlogDerivationsGluedTowerLevels
import Theorems.hex_fa.hex_d9.Thm_GlobalTheory_LevGlue_compat_gen
import Theorems.hex_fd.hex_b6.Thm_GlobalTheory_LevGlue_vals_down
import Theorems.hex_28.hex_f9.Thm_GlobalTheory_LevGlue_glue_fam
import Theorems.hex_7d.hex_22.Thm_GlobalTheory_K5_Basic_charZero_of_isClo
import Theorems.hex_8c.hex_e8.Thm_GlobalTheory_KumDlog_int_add
import Theorems.hex_cb.hex_84.Thm_GlobalTheory_KumDlog_int_congr
import Theorems.hex_95.hex_b3.Thm_GlobalTheory_KumDlog_int_sub
import Theorems.hex_05.hex_09.Thm_GlobalTheory_KumDlog_qq_mem_Lev
import Theorems.hex_9a.hex_2a.Thm_GlobalTheory_KumDlog_zeta_mem_Lev


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LevGlue
open GlobalTheory.K5 GlobalTheory.KumDlog
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (O0 p) Ω]
namespace GlobalTheory.LevGlue
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [Algebra (O0 p) Ω], IsClo p Ω →
    ∀ (T : Tower p Ω) (B : Subalgebra (O0 p) Ω), (∀ x ∈ B, ∃ m : ℕ, x ∈ Lev T m) →
    (∀ m : ℕ, 1 ≤ m → ∃ dz dq : Ω → Ω, IsDer (Lev T m) dz ∧ IsDer (Lev T m) dq ∧ Vals T m dz dq) →
    ∃ dz dq : Ω → Ω, IsDer B dz ∧ IsDer B dq ∧ ∀ m : ℕ, 1 ≤ m → Vals T m dz dq := by
  intro p _ Ω _ _ hclo T B hB hlev
  haveI : CharZero Ω := GlobalTheory.K5.Basic.charZero_of_isClo hclo
  have hp : (p : Ω) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have h' : ∀ m : ℕ, ∃ dz dq : Ω → Ω, IsDer (Lev T (m + 1)) dz ∧ IsDer (Lev T (m + 1)) dq ∧
      Vals T (m + 1) dz dq := fun m => hlev (m + 1) (by omega)
  choose Z Q hZ hQ hV using h'
  have cZ : ∀ m n, m ≤ n → ∀ x ∈ Lev T (m + 1), IsInt p (Z n x - Z m x) := by
    intro m n hmn
    have v := vals_down T hp (by omega : m + 1 ≤ n + 1) (hZ n) (hQ n) (hV n)
    exact compat_gen T (by omega : m + 1 ≤ n + 1) (hZ n) (hZ m)
      (int_congr (int_sub v.1 (hV m).1) (by ring)) (int_congr (int_sub v.2.1 (hV m).2.1) (by ring))
  have cQ : ∀ m n, m ≤ n → ∀ x ∈ Lev T (m + 1), IsInt p (Q n x - Q m x) := by
    intro m n hmn
    have v := vals_down T hp (by omega : m + 1 ≤ n + 1) (hZ n) (hQ n) (hV n)
    exact compat_gen T (by omega : m + 1 ≤ n + 1) (hQ n) (hQ m)
      (int_congr (int_sub v.2.2.1 (hV m).2.2.1) (by ring))
      (int_congr (int_sub v.2.2.2 (hV m).2.2.2) (by ring))
  obtain ⟨dz, hdz, hdzB⟩ := glue_fam T Z hZ cZ
  obtain ⟨dq, hdq, hdqB⟩ := glue_fam T Q hQ cQ
  refine ⟨dz, dq, hdzB B hB, hdqB B hB, fun m hm => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have v := hV k
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact int_congr (int_add (hdz k _ (zeta_mem_Lev T _)) v.1) (by ring)
  · exact int_congr (int_add (hdz k _ (qq_mem_Lev T _)) v.2.1) (by ring)
  · exact int_congr (int_add (hdq k _ (zeta_mem_Lev T _)) v.2.2.1) (by ring)
  · exact int_congr (int_add (hdq k _ (qq_mem_Lev T _)) v.2.2.2) (by ring)
end GlobalTheory.LevGlue
