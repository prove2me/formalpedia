-- Prove2me | solution 1 for CityOLDC.bipw_secure
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-05T02:38:14.192979+00:00
-- url     : https://prove2.me/submissions/75887a24-a355-4a27-b1d6-3267340a3349

import Mathlib
import Definitions.hex_4b.hex_4d.Def_CityOLDC

-- ===== Bipw =====
namespace CityOLDC

open Finset

set_option linter.unusedSectionVars false

section Run

variable {Q R α β : Type}

@[simp] lemma run_ret {S : Type} (O : S → Q → R × S) (a : α) (s : S) :
    (OComp.ret a : OComp Q R α).run O s = (a, s) := rfl

@[simp] lemma run_query {S : Type} (O : S → Q → R × S) (q : Q) (k : R → OComp Q R α) (s : S) :
    (OComp.query q k).run O s = (k (O s q).1).run O (O s q).2 := rfl

lemma run_bind {S : Type} (O : S → Q → R × S) (X : OComp Q R α) (f : α → OComp Q R β) (s : S) :
    (X.bind f).run O s = (f (X.run O s).1).run O (X.run O s).2 := by
  induction X generalizing s with
  | ret a => rfl
  | query q k ih => exact ih _ _

/-- Running against `capOracle B` from a state `≤ B` ends in a state `≤ B`. -/
lemma run_cap_le {ρ : Type} {B N : ℕ} (ans : Q → ρ → R) (r : Fin N → ρ)
    (X : OComp Q (Option R) α) (n : ℕ) (hn : n ≤ B) :
    (X.run (capOracle B ans r) n).2 ≤ B := by
  induction X generalizing n with
  | ret a => exact hn
  | query q k ih =>
    simp only [run_query, capOracle]
    split_ifs with h
    · exact ih _ _ h.1
    · exact ih _ _ hn

/-- `capT B` run against a larger budget mirrors a direct run against budget `B`. -/
lemma run_capT {ρ : Type} {B : ℕ} (ans : Q → ρ → R) (r : Fin (B + 1) → ρ)
    (X : OComp Q (Option R) α) (n : ℕ) :
    (capT B n X).run (capOracle (B + 1) ans r) n =
      (((X.run (capOracle B ans r) n).1, (X.run (capOracle B ans r) n).2),
        (X.run (capOracle B ans r) n).2) := by
  induction X generalizing n with
  | ret a => rfl
  | query q k ih =>
    by_cases h : n < B
    · have h1 : n < B + 1 ∧ n < B + 1 := ⟨by omega, by omega⟩
      have h2 : n < B ∧ n < B + 1 := ⟨h, by omega⟩
      simp only [capT, if_pos h, run_query, capOracle, dif_pos h1, dif_pos h2]
      exact ih _ _
    · have h2 : ¬ (n < B ∧ n < B + 1) := fun h' => h h'.1
      simp only [capT, if_neg h, run_query, capOracle, dif_neg h2]
      exact ih _ _

end Run

variable (F : Type) [Field F] [Fintype F] [DecidableEq F]

lemma red_generic {I P ρ : Type} {q B : ℕ} (ans : I → ρ → Fin q → P)
    (X : OComp I (Option (Fin q → P)) (I × I × ((Fin q → P) → OComp I (Option (Fin q → P)) Bool)))
    (r : Fin (B + 1) → ρ) (c : Bool)
    (g : (I × I × ((Fin q → P) → OComp I (Option (Fin q → P)) Bool)) × ℕ →
      Option (Fin q → P) → OComp I (Option (Fin q → P)) Bool)
    (hg : ∀ p y, g p (some y) = p.1.2.2 y) :
    (((capT B 0 X).bind fun p =>
        OComp.query (if c then p.1.2.1 else p.1.1) (g p)).run (capOracle (B + 1) ans r) 0).1 =
      ((X.run (capOracle B ans r) 0).1.2.2
        (ans (if c then (X.run (capOracle B ans r) 0).1.2.1 else (X.run (capOracle B ans r) 0).1.1)
          (r ⟨min (X.run (capOracle B ans r) 0).2 B, Nat.lt_succ_of_le (min_le_right _ _)⟩))
        |>.run (capOracle (B + 1) ans r) (min (X.run (capOracle B ans r) 0).2 B + 1)).1 := by
  have hle := run_cap_le (B := B) ans r X 0 (Nat.zero_le _)
  rw [run_bind, run_capT]
  revert hle
  generalize X.run (capOracle B ans r) 0 = p
  obtain ⟨⟨i0, i1, cont⟩, n⟩ := p
  intro hle
  simp only at hle
  have h1 : n < B + 1 ∧ n < B + 1 := ⟨by omega, by omega⟩
  simp only [run_query, capOracle, dif_pos h1, hg]
  simp only [min_eq_left hle]

lemma conj_real_eq (m d e D B : ℕ) (c : Bool) (A : OLDCAdv (Fin m → F) (Fin m → F) (D + 1))
    (w : A.Ω × Equiv.Perm (Fin m → F) × (Fin (B + 1) → RMCoins F m e D)) :
    (((conjRed F m D B c A).comp w.1).run (capOracle (B + 1) (samp0 F w.2.1) w.2.2) 0).1 =
      oldcGame (rmOLDC F m d e D) B A c w :=
  red_generic (samp0 F w.2.1) (A.run w.1) w.2.2 c _ (fun _ _ => rfl)

lemma conj_rand_eq (m D B : ℕ) (A : OLDCAdv (Fin m → F) (Fin m → F) (D + 1))
    (w : A.Ω × (Fin (B + 1) → Fin (D + 1) → Fin m → F)) :
    ((conjRed F m D B false A).comp w.1).run
        (capOracle (B + 1) (fun (_ : Fin m → F) (u : Fin (D + 1) → Fin m → F) => u) w.2) 0 =
      ((conjRed F m D B true A).comp w.1).run
        (capOracle (B + 1) (fun (_ : Fin m → F) (u : Fin (D + 1) → Fin m → F) => u) w.2) 0 := by
  simp only [conjRed]
  rw [run_bind, run_bind]
  simp only [run_query, capOracle]

theorem bipw_secure' (m d e D B : ℕ)
    (A : OLDCAdv (Fin m → F) (Fin m → F) (D + 1)) :
    advOLDC (rmOLDC F m d e D) B A ≤
      advConj F m e D (B + 1) (conjRed F m D B false A) +
        advConj F m e D (B + 1) (conjRed F m D B true A) := by
  have e0 : ∀ c : Bool,
      prob (fun w : A.Ω × Equiv.Perm (Fin m → F) × (Fin (B + 1) → RMCoins F m e D) =>
        (((conjRed F m D B c A).comp w.1).run
          (capOracle (B + 1) (samp0 F w.2.1) w.2.2) 0).1 = true) =
      prob (fun w : A.Ω × (rmOLDC F m d e D).K × (Fin (B + 1) → (rmOLDC F m d e D).ρ) =>
        oldcGame (rmOLDC F m d e D) B A c w = true) := by
    intro c
    congr 1
    funext w
    rw [conj_real_eq F m d e D B c A w]
  have e1 :
      prob (fun w : (conjRed F m D B false A).Ω × (Fin (B + 1) → Fin (D + 1) → Fin m → F) =>
        (((conjRed F m D B false A).comp w.1).run
          (capOracle (B + 1) (fun (_ : Fin m → F) (u : Fin (D + 1) → Fin m → F) => u) w.2)
            0).1 = true) =
      prob (fun w : (conjRed F m D B true A).Ω × (Fin (B + 1) → Fin (D + 1) → Fin m → F) =>
        (((conjRed F m D B true A).comp w.1).run
          (capOracle (B + 1) (fun (_ : Fin m → F) (u : Fin (D + 1) → Fin m → F) => u) w.2)
            0).1 = true) := by
    congr 1
    funext w
    rw [conj_rand_eq F m D B A w]
  unfold advOLDC advConj
  rw [← e0 false, ← e0 true]
  rw [e1]
  set a := prob (fun w : A.Ω × Equiv.Perm (Fin m → F) × (Fin (B + 1) → RMCoins F m e D) =>
        (((conjRed F m D B false A).comp w.1).run
          (capOracle (B + 1) (samp0 F w.2.1) w.2.2) 0).1 = true)
  set b := prob (fun w : A.Ω × Equiv.Perm (Fin m → F) × (Fin (B + 1) → RMCoins F m e D) =>
        (((conjRed F m D B true A).comp w.1).run
          (capOracle (B + 1) (samp0 F w.2.1) w.2.2) 0).1 = true)
  set u := prob (fun w : (conjRed F m D B true A).Ω × (Fin (B + 1) → Fin (D + 1) → Fin m → F) =>
        (((conjRed F m D B true A).comp w.1).run
          (capOracle (B + 1) (fun (_ : Fin m → F) (u : Fin (D + 1) → Fin m → F) => u) w.2)
            0).1 = true)
  calc |a - b| = |(a - u) - (b - u)| := by ring_nf
    _ ≤ |a - u| + |b - u| := abs_sub _ _

end CityOLDC

open CityOLDC in
theorem solution (F : Type) [Field F] [Fintype F] [DecidableEq F] (m d e D B : ℕ)
    (A : OLDCAdv (Fin m → F) (Fin m → F) (D + 1)) :
    advOLDC (rmOLDC F m d e D) B A ≤
      advConj F m e D (B + 1) (conjRed F m D B false A) +
        advConj F m e D (B + 1) (conjRed F m D B true A) :=
  CityOLDC.bipw_secure' F m d e D B A
