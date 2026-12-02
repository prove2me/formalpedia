-- Prove2me | solution 1 for OneOfManyCC.Supplement.theorem_1_1
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T03:13:04.405169+00:00
-- url     : https://prove2.me/submissions/12aec9c6-ed33-4cc9-8eb2-ed14e95e874c

import Mathlib
import Definitions.hex_ab.hex_2b.Def_OneOfManyCC_CC
import Definitions.hex_35.hex_f0.Def_OneOfManyCC_OneOut
import Definitions.hex_6b.hex_cf.Def_OneOfManyCC_Formula
import Theorems.hex_22.hex_04.Thm_OneOfManyCC_theorem_1_2

section
namespace OneOfManyCC
namespace Dev.Prot

open Protocol

/-- Relabel a protocol: precompose inputs, postcompose outputs. -/
def pmap {A B O A' B' O' : Type} (e : A → A') (e' : B → B') (h : O' → O) :
    Protocol A' B' O' → Protocol A B O
  | Protocol.leaf o => Protocol.leaf (h o)
  | Protocol.alice f p₀ p₁ => Protocol.alice (f ∘ e) (pmap e e' h p₀) (pmap e e' h p₁)
  | Protocol.bob g p₀ p₁ => Protocol.bob (g ∘ e') (pmap e e' h p₀) (pmap e e' h p₁)

theorem pmap_eval {A B O A' B' O' : Type} (e : A → A') (e' : B → B') (h : O' → O)
    (P : Protocol A' B' O') (x : A) (y : B) :
    (pmap e e' h P).eval x y = h (P.eval (e x) (e' y)) := by
  induction P with
  | leaf o => rfl
  | alice f p₀ p₁ ih₀ ih₁ =>
    simp only [pmap, Protocol.eval, Function.comp]
    split_ifs <;> simp_all
  | bob g p₀ p₁ ih₀ ih₁ =>
    simp only [pmap, Protocol.eval, Function.comp]
    split_ifs <;> simp_all

theorem pmap_depth {A B O A' B' O' : Type} (e : A → A') (e' : B → B') (h : O' → O)
    (P : Protocol A' B' O') : (pmap e e' h P).depth = P.depth := by
  induction P with
  | leaf o => rfl
  | alice f p₀ p₁ ih₀ ih₁ => simp [pmap, Protocol.depth, ih₀, ih₁]
  | bob g p₀ p₁ ih₀ ih₁ => simp [pmap, Protocol.depth, ih₀, ih₁]

def chainB {A B O : Type} [DecidableEq B] (o₀ : O) (oB : B → O) : List B → Protocol A B O
  | [] => Protocol.leaf o₀
  | b :: l => Protocol.bob (fun y => decide (y = b)) (chainB o₀ oB l) (Protocol.leaf (oB b))

theorem chainB_eval {A B O : Type} [DecidableEq B] (o₀ : O) (oB : B → O) (x : A) :
    ∀ (l : List B) (y : B), y ∈ l → (chainB (A := A) o₀ oB l).eval x y = oB y := by
  intro l
  induction l with
  | nil => intro y hy; simp at hy
  | cons b l ih =>
    intro y hy
    by_cases h : y = b
    · subst h; simp [chainB, Protocol.eval]
    · have : y ∈ l := by simpa [h] using hy
      simp [chainB, Protocol.eval, h, ih y this]

def chainA {A B O : Type} [DecidableEq A] (o₀ : O) (sub : A → Protocol A B O) : List A →
    Protocol A B O
  | [] => Protocol.leaf o₀
  | a :: l => Protocol.alice (fun x => decide (x = a)) (chainA o₀ sub l) (sub a)

theorem chainA_eval {A B O : Type} [DecidableEq A] (o₀ : O) (sub : A → Protocol A B O) (y : B) :
    ∀ (l : List A) (x : A), x ∈ l → (chainA o₀ sub l).eval x y = (sub x).eval x y := by
  intro l
  induction l with
  | nil => intro y hy; simp at hy
  | cons b l ih =>
    intro x hx
    by_cases h : x = b
    · subst h; simp [chainA, Protocol.eval]
    · have : x ∈ l := by simpa [h] using hx
      simp [chainA, Protocol.eval, h, ih x this]

theorem exists_protocol {A B O : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (R : A → B → O → Prop) (hR : IsTotal R) :
    ∃ P : Protocol A B O, P.SolvesOn R Set.univ Set.univ := by
  classical
  obtain ⟨a₀⟩ := (inferInstance : Nonempty A)
  obtain ⟨b₀⟩ := (inferInstance : Nonempty B)
  obtain ⟨o₀, -⟩ := hR a₀ b₀
  refine ⟨chainA o₀ (fun a => chainB o₀ (fun b => Classical.choose (hR a b))
    (Finset.univ : Finset B).toList) (Finset.univ : Finset A).toList, ?_⟩
  intro x _ y _
  rw [chainA_eval _ _ _ _ x (by simp), chainB_eval _ _ _ _ y (by simp)]
  exact Classical.choose_spec (hR x y)

theorem exists_opt {A B O : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (R : A → B → O → Prop) (hR : IsTotal R) :
    ∃ P : Protocol A B O, P.SolvesOn R Set.univ Set.univ ∧ P.depth = CC R := by
  obtain ⟨P, hP⟩ := exists_protocol R hR
  have hne : {d | ∃ P : Protocol A B O, P.SolvesOn R Set.univ Set.univ ∧ P.depth = d}.Nonempty :=
    ⟨P.depth, P, hP, rfl⟩
  exact Nat.sInf_mem hne

theorem cc_le {A B O : Type} (R : A → B → O → Prop) (P : Protocol A B O)
    (hP : P.SolvesOn R Set.univ Set.univ) : CC R ≤ P.depth := Nat.sInf_le ⟨P, hP, rfl⟩

/-- Totality of `OneOut k R` for `1 ≤ k`. -/
theorem oneOut_total {A B O : Type} (R : A → B → O → Prop) (hR : IsTotal R) (k : ℕ) (hk : 1 ≤ k) :
    IsTotal (OneOut k R) := by
  intro X Y
  obtain ⟨o, ho⟩ := hR (X ⟨0, hk⟩) (Y ⟨0, hk⟩)
  exact ⟨(⟨0, hk⟩, o), ho⟩

end Dev.Prot

namespace Dev.Prot

end Dev.Prot
end OneOfManyCC
end

section
namespace OneOfManyCC
namespace Dev.T11

theorem cc_le_oneOut_one {A B O : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (R : A → B → O → Prop) (hR : IsTotal R) : CC R ≤ CC (OneOut 1 R) := by
  obtain ⟨a₀⟩ := (inferInstance : Nonempty A)
  obtain ⟨b₀⟩ := (inferInstance : Nonempty B)
  haveI : Nonempty (Fin 1 ↪ A) := ⟨⟨fun _ => a₀, fun i j _ => Subsingleton.elim i j⟩⟩
  haveI : Nonempty (Fin 1 ↪ B) := ⟨⟨fun _ => b₀, fun i j _ => Subsingleton.elim i j⟩⟩
  obtain ⟨P', hP', hd⟩ := Dev.Prot.exists_opt (OneOut 1 R) (Dev.Prot.oneOut_total R hR 1 le_rfl)
  let eA : A → (Fin 1 ↪ A) := fun x => ⟨fun _ => x, fun i j _ => Subsingleton.elim i j⟩
  let eB : B → (Fin 1 ↪ B) := fun y => ⟨fun _ => y, fun i j _ => Subsingleton.elim i j⟩
  have hs : (Dev.Prot.pmap eA eB Prod.snd P').SolvesOn R Set.univ Set.univ := by
    intro x _ y _
    rw [Dev.Prot.pmap_eval]
    exact hP' (eA x) (Set.mem_univ _) (eB y) (Set.mem_univ _)
  have := Dev.Prot.cc_le R _ hs
  rw [Dev.Prot.pmap_depth, hd] at this
  exact this

theorem oneOut_le_cc {A B O : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (R : A → B → O → Prop) (hR : IsTotal R) (k : ℕ) (hk : 1 ≤ k)
    (hkA : k ≤ Fintype.card A) (hkB : k ≤ Fintype.card B) : CC (OneOut k R) ≤ CC R := by
  obtain ⟨P, hP, hd⟩ := Dev.Prot.exists_opt R hR
  let eA : (Fin k ↪ A) → A := fun X => X ⟨0, hk⟩
  let eB : (Fin k ↪ B) → B := fun Y => Y ⟨0, hk⟩
  have hs : (Dev.Prot.pmap eA eB (fun o => ((⟨0, hk⟩ : Fin k), o)) P).SolvesOn (OneOut k R)
      Set.univ Set.univ := by
    intro X _ Y _
    rw [Dev.Prot.pmap_eval]
    exact hP (eA X) (Set.mem_univ _) (eB Y) (Set.mem_univ _)
  have := Dev.Prot.cc_le (OneOut k R) _ hs
  rw [Dev.Prot.pmap_depth, hd] at this
  exact this

end Dev.T11

namespace Supplement
open OneOfManyCC

theorem chk_theorem_1_1 :
    ∃ C : ℝ, 0 < C ∧ ∀ (A B : Type) [Fintype A] [Fintype B] (F : A → B → Bool) (n k : ℕ),
      Fintype.card A ≤ 2 ^ n → Fintype.card B ≤ 2 ^ n → 1 ≤ n →
      1 ≤ k → k ≤ min (Fintype.card A) (Fintype.card B) →
        (CC (fun x y b => F x y = b) : ℝ) - C * (Real.logb 2 k + Real.logb 2 n)
            ≤ (CC (OneOut k (fun x y b => F x y = b)) : ℝ) ∧
          CC (OneOut k (fun x y b => F x y = b)) ≤ CC (fun x y b => F x y = b) := by
  obtain ⟨C₁, hC₁, h12⟩ := OneOfManyCC.theorem_1_2
  refine ⟨C₁ + 1, by positivity, ?_⟩
  intro A B _ _ F n k hA hB hn hk1 hk
  have hkA : k ≤ Fintype.card A := hk.trans (min_le_left _ _)
  have hkB : k ≤ Fintype.card B := hk.trans (min_le_right _ _)
  haveI : Nonempty A := Fintype.card_pos_iff.mp (hk1.trans hkA)
  haveI : Nonempty B := Fintype.card_pos_iff.mp (hk1.trans hkB)
  have htot : IsTotal (fun (x : A) (y : B) (b : Bool) => F x y = b) := fun x y => ⟨F x y, rfl⟩
  have hlogn : 0 ≤ Real.logb 2 (n : ℝ) :=
    Real.logb_nonneg one_lt_two (by exact_mod_cast hn)
  have hlogk : 0 ≤ Real.logb 2 (k : ℝ) :=
    Real.logb_nonneg one_lt_two (by exact_mod_cast hk1)
  refine ⟨?_, Dev.T11.oneOut_le_cc _ htot k hk1 hkA hkB⟩
  by_cases hk' : k = 1
  · subst hk'
    have := Dev.T11.cc_le_oneOut_one _ htot
    have h2 : (CC (fun x y b => F x y = b) : ℝ) ≤ CC (OneOut 1 fun x y b => F x y = b) := by
      exact_mod_cast this
    simp only [Nat.cast_one, Real.logb_one, zero_add]
    nlinarith [mul_nonneg (by positivity : (0:ℝ) ≤ C₁ + 1) hlogn]
  · have hk2 : 2 ≤ k := by omega
    have hL : 1 ≤ Real.logb 2 (k : ℝ) := by
      have := Real.logb_le_logb_of_le one_lt_two (by norm_num) (show (2:ℝ) ≤ k by exact_mod_cast hk2)
      simpa using this
    have h := h12 A B Bool _ htot n k hA hB hk1 hk
    have hc : Nat.clog 2 (Fintype.card Bool) = 1 := by
      rw [Fintype.card_bool]; simpa using Nat.clog_pow 2 1 one_lt_two
    rw [hc] at h
    have hm : max (CC (OneOut k fun x y b => F x y = b) : ℝ) ((1 : ℕ) : ℝ)
        ≤ (CC (OneOut k fun x y b => F x y = b) : ℝ) + 1 := by
      rw [max_le_iff]; constructor <;> push_cast <;> linarith [(Nat.cast_nonneg _ : (0:ℝ) ≤ CC (OneOut k fun x y b => F x y = b))]
    nlinarith [mul_nonneg hC₁.le hlogn, mul_nonneg hC₁.le hlogk]

end Supplement
end OneOfManyCC
end

theorem solution : type_of% @OneOfManyCC.Supplement.chk_theorem_1_1 := @OneOfManyCC.Supplement.chk_theorem_1_1
