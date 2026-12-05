-- Prove2me | solution 1 for CookPvsNP.mem_NP_of_polyReducible
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-05T07:40:10.870464+00:00
-- url     : https://prove2.me/submissions/1b239048-677c-43d6-928b-fa4a1eab4bf5
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_7c.hex_6b.Def_CookPvsNP_defs
import Theorems.hex_8b.hex_23.Thm_CookPvsNP_tm_output_length_le
import Theorems.hex_63.hex_b8.Thm_CookPvsNP_NP_honest_checker
import Theorems.hex_ba.hex_0f.Thm_CookPvsNP_checkLang_comp_mem_P
import Theorems.hex_9e.hex_a2.Thm_CookPvsNP_checkLang_short_modify

namespace CookPvsNP

theorem mnp_pow_bound (n a : ℕ) (hn : 2 ≤ n) : n ^ a + a + n + 1 ≤ n ^ (a + 3) := by
  have h1 : 1 ≤ n ^ (a + 1) := Nat.one_le_pow _ _ (by omega)
  have h2 : n ^ a ≤ n ^ (a + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : a ≤ n ^ a := by
    have : a < 2 ^ a := Nat.lt_two_pow_self
    have : 2 ^ a ≤ n ^ a := Nat.pow_le_pow_left hn a
    omega
  have h4 : n ≤ n ^ (a + 1) := by
    calc n = n ^ 1 := (pow_one n).symm
      _ ≤ n ^ (a + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h5 : 4 ≤ n ^ 2 := by nlinarith
  calc n ^ a + a + n + 1 ≤ 4 * n ^ (a + 1) := by omega
    _ ≤ n ^ 2 * n ^ (a + 1) := Nat.mul_le_mul_right _ h5
    _ = n ^ (a + 3) := by rw [← pow_add]; ring_nf

theorem mnp_length_bound {Sym₁ Sym₂ : Type} (f : List Sym₁ → List Sym₂)
    (hf : PolyTimeComputable f) : ∃ a : ℕ, ∀ w : List Sym₁,
      (f w).length ≤ w.length ^ a + a + w.length + 1 := by
  obtain ⟨Γ, _, ι₁, ι₂, M, a, hM⟩ := hf
  refine ⟨a, fun w => ?_⟩
  have h := tm_output_length_le M (w.length ^ a + a) (w.map ι₁)
  rw [(hM w).2, List.length_map, List.length_map] at h
  omega

theorem mnp_cert_bound {Sym₁ Sym₂ : Type} (f : List Sym₁ → List Sym₂)
    (hf : PolyTimeComputable f) (k : ℕ) : ∃ k₁ : ℕ, ∀ w : List Sym₁, 2 ≤ w.length →
      (f w).length ^ k ≤ w.length ^ k₁ := by
  obtain ⟨a, ha⟩ := mnp_length_bound f hf
  refine ⟨(a + 3) * k, fun w hw => ?_⟩
  calc (f w).length ^ k ≤ (w.length ^ (a + 3)) ^ k :=
        Nat.pow_le_pow_left ((ha w).trans (mnp_pow_bound _ a hw)) k
    _ = w.length ^ ((a + 3) * k) := by rw [← pow_mul]



theorem mnp_main {Sym₁ Sym₂ : Type} [Fintype Sym₁] [Fintype Sym₂]
    (L₁ : Lang Sym₁) (L₂ : Lang Sym₂) (hred : PolyReducible L₁ L₂) (h₂ : L₂ ∈ NP Sym₂) :
    L₁ ∈ NP Sym₁ := by
  classical
  obtain ⟨f, hf, hfL⟩ := hred
  obtain ⟨S, hS, hSne, R, k, hP, hlen, hiff⟩ := NP_honest_checker L₂ h₂
  obtain ⟨k₁, hk₁⟩ := mnp_cert_bound f hf k
  let R' : List Sym₁ → List S → Prop := fun w y =>
    if 2 ≤ w.length then R (f w) y else (y = [] ∧ w ∈ L₁)
  have hP' : checkLang R' ∈ P (Option (Sym₁ ⊕ S)) := by
    refine checkLang_short_modify (fun w y => R (f w) y) R' 2
      (checkLang_comp_mem_P f hf R hP) (fun w y hw => ?_) (fun w y hw hR' => ?_)
    · simp only [R', if_pos hw]
    · simp only [R', if_neg (by omega : ¬ 2 ≤ w.length)] at hR'
      simp [hR'.1]
  refine ⟨S, hS, hSne, R', k₁, hP', fun w => ?_⟩
  by_cases hw : 2 ≤ w.length
  · simp only [R', if_pos hw]
    rw [hfL, hiff]
    constructor
    · rintro ⟨y, hy, hRy⟩
      exact ⟨y, hy.trans (hk₁ w hw), hRy⟩
    · rintro ⟨y, -, hRy⟩
      exact ⟨y, hlen _ _ hRy, hRy⟩
  · simp only [R', if_neg hw]
    constructor
    · intro h
      exact ⟨[], by simp, rfl, h⟩
    · rintro ⟨y, -, -, h⟩
      exact h

end CookPvsNP

open CookPvsNP

/-- Cook, Proposition 1(b): NP is closed under polynomial-time many-one reductions.
Reduced to three child theorems (Open) and the Proved lemma `tm_output_length_le`. -/
theorem solution {Sym₁ Sym₂ : Type} [Fintype Sym₁] [Fintype Sym₂]
    (L₁ : Lang Sym₁) (L₂ : Lang Sym₂) (hred : PolyReducible L₁ L₂) (h₂ : L₂ ∈ NP Sym₂) :
    L₁ ∈ NP Sym₁ :=
  CookPvsNP.mnp_main L₁ L₂ hred h₂
