-- Prove2me | solution 1 for LexAssign.lex_assignment_polytime
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T03:45:11.542773+00:00
-- url     : https://prove2.me/submissions/0aad7427-f9b9-4a8f-88b9-e48f5c51c3d2

import Theorems.hex_53.hex_8e.Thm_AssignmentLP_max_weight_perm_polytime
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_f4.hex_b9.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Option
import Definitions.hex_92.hex_7b.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat
import Definitions.hex_83.hex_39.Def_BuhaiPapers_Background_PolyTime_Rat
import Definitions.hex_b2.hex_86.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Option
import Definitions.hex_ab.hex_0a.Def_Complexitylib_0ebd467_Tactic_PolyTime_Init

open Turing.MultiTapeTM

namespace LexAssign

abbrev Entry := Option ℚ × ℕ

def denP (W : List (List Entry)) : ℚ := (W.flatten.map (fun e => ((e.1.getD 0).den : ℚ))).prod
def absS (W : List (List Entry)) : ℚ := (W.flatten.map (fun e => |e.1.getD 0|)).sum
def cTot (W : List (List Entry)) : ℚ := (W.flatten.map (fun e => (e.2 : ℚ))).sum + 1
def eps (W : List (List Entry)) : ℚ := 1 / (denP W * cTot W)
def big (W : List (List Entry)) : ℚ := 2 * (absS W + 1) + 1

def adjRow (p : (ℚ × ℚ) × List Entry) : List ℚ :=
  p.2.map (fun e => if e.1.isSome then e.1.getD 0 + p.1.1 * (e.2 : ℚ) else -p.1.2)

def adj (W : List (List Entry)) : List (List ℚ) :=
  W.map (fun row => adjRow ((eps W, big W), row))

theorem eps_poly : ComputableInPolyTime eps (encList (encList (encPair (encOption Encoding.encRat) encUnary)))
    Encoding.encRat := by
  unfold eps denP cTot; fun_prop

theorem big_poly : ComputableInPolyTime big (encList (encList (encPair (encOption Encoding.encRat) encUnary)))
    Encoding.encRat := by
  unfold big absS; fun_prop

theorem adjRow_poly : ComputableInPolyTime adjRow
    (encPair (encPair Encoding.encRat Encoding.encRat) (encList (encPair (encOption Encoding.encRat) encUnary)))
    (encList Encoding.encRat) := by
  unfold adjRow; fun_prop

theorem adj_poly : ComputableInPolyTime adj (encList (encList (encPair (encOption Encoding.encRat) encUnary)))
    (encList (encList Encoding.encRat)) := by
  have h1 := eps_poly; have h2 := big_poly; have h3 := adjRow_poly
  unfold adj; fun_prop


section Correct

variable {N : ℕ} (w : Fin N → Fin N → Option ℚ) (c : Fin N → Fin N → ℕ)

def mk : List (List Entry) := List.ofFn fun i => List.ofFn fun j => (w i j, c i j)

theorem flat_sum (f : Entry → ℚ) :
    ((mk w c).flatten.map f).sum = ∑ i, ∑ j, f (w i j, c i j) := by
  simp [mk, List.sum_flatten, List.map_flatten, List.sum_ofFn, Function.comp_def]

theorem flat_prod (f : Entry → ℚ) :
    ((mk w c).flatten.map f).prod = ∏ i, ∏ j, f (w i j, c i j) := by
  simp [mk, List.prod_flatten, List.map_flatten, List.prod_ofFn, Function.comp_def]

theorem perm_le_sum (f : Fin N → Fin N → ℚ) (hf : ∀ i j, 0 ≤ f i j) (τ : Equiv.Perm (Fin N)) :
    ∑ i, f i (τ i) ≤ ∑ i, ∑ j, f i j :=
  Finset.sum_le_sum fun i _ =>
    Finset.single_le_sum (f := fun j => f i j) (fun j _ => hf i j) (Finset.mem_univ (τ i))

theorem denP_pos : 0 < denP (mk w c) := by
  unfold denP; rw [flat_prod]
  exact Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => by exact_mod_cast (w i j |>.getD 0).den_pos

theorem den_dvd (i j : Fin N) : ∃ k : ℤ, denP (mk w c) = ((w i j).getD 0).den * k := by
  unfold denP; rw [flat_prod]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  refine ⟨(∏ x ∈ Finset.univ.erase j, (((w i x).getD 0).den : ℤ)) *
    ∏ y ∈ Finset.univ.erase i, ∏ x, (((w y x).getD 0).den : ℤ), ?_⟩
  push_cast; ring

theorem int_mul (i j : Fin N) : ∃ z : ℤ, (w i j).getD 0 * denP (mk w c) = z := by
  obtain ⟨k, hk⟩ := den_dvd w c i j
  refine ⟨((w i j).getD 0).num * k, ?_⟩
  rw [hk, ← mul_assoc, Rat.mul_den_eq_num]; push_cast; ring

theorem int_sum (τ : Equiv.Perm (Fin N)) :
    ∃ z : ℤ, (∑ i, (w i (τ i)).getD 0) * denP (mk w c) = z := by
  choose z hz using fun i => int_mul w c i (τ i)
  exact ⟨∑ i, z i, by rw [Finset.sum_mul]; push_cast; exact Finset.sum_congr rfl fun i _ => hz i⟩

end Correct

theorem lex_assignment_polytime_aux :
    ∃ solve : List (List (Option ℚ × ℕ)) → List ℕ,
      ComputableInPolyTime solve (encList (encList (encPair (encOption Encoding.encRat) encUnary)))
        (encList encUnary) ∧
      ∀ (N : ℕ) (w : Fin N → Fin N → Option ℚ) (c : Fin N → Fin N → ℕ),
        (∃ τ : Equiv.Perm (Fin N), ∀ i, (w i (τ i)).isSome) →
        ∃ σ : Equiv.Perm (Fin N),
          solve (List.ofFn fun i => List.ofFn fun j => (w i j, c i j)) =
            List.ofFn (fun i => (σ i : ℕ)) ∧
          (∀ i, (w i (σ i)).isSome) ∧
          ∀ τ : Equiv.Perm (Fin N), (∀ i, (w i (τ i)).isSome) →
            ∑ i, (w i (τ i)).getD 0 < ∑ i, (w i (σ i)).getD 0 ∨
            (∑ i, (w i (τ i)).getD 0 = ∑ i, (w i (σ i)).getD 0 ∧
              ∑ i, c i (τ i) ≤ ∑ i, c i (σ i)) := by
  obtain ⟨solve, hpoly, hspec⟩ := AssignmentLP.max_weight_perm_polytime
  refine ⟨fun W => solve (adj W), by have := adj_poly; fun_prop, ?_⟩
  intro N w c ⟨τ0, hτ0⟩
  set W := mk w c with hW
  set ε := eps W
  set B := big W
  let W' : Fin N → Fin N → ℚ := fun i j =>
    if (w i j).isSome then (w i j).getD 0 + ε * (c i j : ℚ) else -B
  have hadj : adj W = List.ofFn fun i => List.ofFn (W' i) := by
    simp [adj, adjRow, W, mk, List.map_ofFn, Function.comp_def, W', ε, B]
  obtain ⟨σ, hσ, hopt⟩ := hspec N W'
  have hD := denP_pos w c
  have hCsum : ∑ i, ∑ j, (c i j : ℚ) = cTot W - 1 := by
    unfold cTot; rw [hW, flat_sum]; ring
  have hC : 0 < cTot W := by
    have : 0 ≤ ∑ i, ∑ j, (c i j : ℚ) := by positivity
    linarith
  have hε : 0 < ε := by unfold ε eps; positivity
  have hεC : ε * cTot W = 1 / denP W := by
    unfold ε eps; field_simp
  have hA : ∑ i, ∑ j, |(w i j).getD 0| = absS W := by unfold absS; rw [hW, flat_sum]
  have hAbs : 0 ≤ absS W := by rw [← hA]; positivity
  have hB0 : 0 ≤ B := by unfold B big; linarith
  -- upper bound per entry
  let g : Fin N → Fin N → ℚ := fun i j => |(w i j).getD 0| + ε * (c i j : ℚ)
  have hg0 : ∀ i j, 0 ≤ g i j := fun i j => by positivity
  have hW'g : ∀ i j, W' i j ≤ g i j := by
    intro i j; simp only [W', g]; split
    · gcongr; exact le_abs_self _
    · linarith [hg0 i j]
  have hgsum : ∑ i, ∑ j, g i j ≤ absS W + 1 := by
    simp only [g, Finset.sum_add_distrib, ← Finset.mul_sum, hA, hCsum]
    have : ε * (cTot W - 1) ≤ 1 := by
      rw [mul_sub, hεC, mul_one]
      have : 1 / denP W ≤ 1 := by
        rw [div_le_one hD]
        have h1 : (1 : ℚ) ≤ denP W := by
          unfold denP; rw [hW, flat_prod]
          have hpos : 0 < ∏ i, ∏ j, ((w i j).getD 0).den :=
            Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => Rat.den_pos _
          have : (1:ℚ) ≤ ((∏ i, ∏ j, ((w i j).getD 0).den : ℕ) : ℚ) := by exact_mod_cast hpos
          push_cast at this; exact this
        exact h1
      linarith
    linarith
  -- feasibility of σ
  have feas : ∀ i, (w i (σ i)).isSome := by
    by_contra hn
    push Not at hn
    obtain ⟨i0, hi0⟩ := hn
    have h1 := hopt τ0
    have hlow : -absS W ≤ ∑ i, W' i (τ0 i) := by
      have : ∑ i, -|(w i (τ0 i)).getD 0| ≤ ∑ i, W' i (τ0 i) := by
        refine Finset.sum_le_sum fun i _ => ?_
        simp only [W', hτ0 i, if_true]
        have := neg_abs_le ((w i (τ0 i)).getD 0)
        have : 0 ≤ ε * (c i (τ0 i) : ℚ) := by positivity
        linarith
      have h2 : ∑ i, |(w i (τ0 i)).getD 0| ≤ absS W := by
        rw [← hA]; exact perm_le_sum (fun i j => |(w i j).getD 0|) (fun _ _ => abs_nonneg _) τ0
      simp only [Finset.sum_neg_distrib] at this; linarith
    have hup : ∑ i, W' i (σ i) ≤ (absS W + 1) - B := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
      have e1 : W' i0 (σ i0) = -B := by
        simp only [W']; rw [if_neg]; simpa using hi0
      have e2 : ∑ i ∈ Finset.univ.erase i0, W' i (σ i) ≤ ∑ i, g i (σ i) :=
        (Finset.sum_le_sum fun i _ => hW'g i (σ i)).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun i _ _ => hg0 i (σ i))
      have e3 := perm_le_sum g hg0 σ
      linarith
    unfold B big at hup
    linarith
  refine ⟨σ, by show solve (adj W) = _; rw [hadj]; exact hσ, feas, fun τ hτ => ?_⟩
  have val : ∀ ρ : Equiv.Perm (Fin N), (∀ i, (w i (ρ i)).isSome) →
      ∑ i, W' i (ρ i) = ∑ i, (w i (ρ i)).getD 0 + ε * ∑ i, (c i (ρ i) : ℚ) := by
    intro ρ hρ
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp only [W', hρ i, if_true]
  have h := hopt τ
  rw [val τ hτ, val σ feas] at h
  have hcσ : ε * ∑ i, (c i (σ i) : ℚ) < 1 / denP W := by
    rw [← hεC]
    have : ∑ i, (c i (σ i) : ℚ) ≤ cTot W - 1 := by
      rw [← hCsum]; exact perm_le_sum (fun i j => (c i j : ℚ)) (fun _ _ => by positivity) σ
    have := mul_le_mul_of_nonneg_left this hε.le
    nlinarith
  have hcτ : 0 ≤ ε * ∑ i, (c i (τ i) : ℚ) := by positivity
  rcases lt_trichotomy (∑ i, (w i (τ i)).getD 0) (∑ i, (w i (σ i)).getD 0) with hl | he | hg
  · exact Or.inl hl
  · refine Or.inr ⟨he, ?_⟩
    rw [he] at h
    have : ε * ∑ i, (c i (τ i) : ℚ) ≤ ε * ∑ i, (c i (σ i) : ℚ) := by linarith
    have := le_of_mul_le_mul_left this hε
    exact_mod_cast this
  · exfalso
    obtain ⟨zτ, hzτ⟩ := int_sum w c τ
    obtain ⟨zσ, hzσ⟩ := int_sum w c σ
    have hlt : (zσ : ℚ) < zτ := by
      rw [← hzτ, ← hzσ]; exact mul_lt_mul_of_pos_right hg hD
    have hz : (zσ : ℚ) + 1 ≤ zτ := by exact_mod_cast (show zσ + 1 ≤ zτ by exact_mod_cast hlt)
    have : 1 / denP W ≤ ∑ i, (w i (τ i)).getD 0 - ∑ i, (w i (σ i)).getD 0 := by
      rw [div_le_iff₀ hD, sub_mul, hzτ, hzσ]; linarith
    linarith

end LexAssign

open LexAssign in
theorem solution :
    ∃ solve : List (List (Option ℚ × ℕ)) → List ℕ,
      ComputableInPolyTime solve (encList (encList (encPair (encOption Encoding.encRat) encUnary)))
        (encList encUnary) ∧
      ∀ (N : ℕ) (w : Fin N → Fin N → Option ℚ) (c : Fin N → Fin N → ℕ),
        (∃ τ : Equiv.Perm (Fin N), ∀ i, (w i (τ i)).isSome) →
        ∃ σ : Equiv.Perm (Fin N),
          solve (List.ofFn fun i => List.ofFn fun j => (w i j, c i j)) =
            List.ofFn (fun i => (σ i : ℕ)) ∧
          (∀ i, (w i (σ i)).isSome) ∧
          ∀ τ : Equiv.Perm (Fin N), (∀ i, (w i (τ i)).isSome) →
            ∑ i, (w i (τ i)).getD 0 < ∑ i, (w i (σ i)).getD 0 ∨
            (∑ i, (w i (τ i)).getD 0 = ∑ i, (w i (σ i)).getD 0 ∧
              ∑ i, c i (τ i) ≤ ∑ i, c i (σ i)) :=
  lex_assignment_polytime_aux
