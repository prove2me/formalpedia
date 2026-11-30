-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.pinning_conditioning
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T20:21:17.703325+00:00
-- url     : https://prove2.me/submissions/d0abba99-ac3a-4d77-91ad-9f361353229c

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications
import Theorems.hex_0e.hex_75.Thm_ChenCapacityTerminals_Exact_terminal_machine_realization
import Theorems.hex_af.hex_25.Thm_ChenCapacityTerminals_Exact_legal_construction_exists
import Theorems.hex_25.hex_7b.Thm_ChenCapacityTerminals_Exact_terminal_cardinality
import Theorems.hex_6b.hex_f0.Thm_ChenCapacityTerminals_Exact_terminal_expansion

set_option autoImplicit false


namespace ChenCapacityTerminals.Exact

theorem weight_eq_sum_pairs (H : Network) (A C : Finset ℕ) :
    weight H A C = ∑ a ∈ A, ∑ c ∈ C, weight H {a} {c} := by
  classical
  unfold weight
  induction H.arcs with
  | nil => simp
  | cons e es ih =>
    simp only [List.map_cons, List.sum_cons, ih, Finset.mem_singleton, Finset.sum_add_distrib]
    congr 1
    by_cases h1 : e.tail ∈ A
    · by_cases h2 : e.head ∈ C
      · rw [if_pos ⟨h1, h2⟩, Finset.sum_eq_single e.tail]
        · rw [Finset.sum_eq_single e.head]
          · simp
          · intro c _ hc; simp [Ne.symm hc]
          · intro h; exact absurd h2 h
        · intro a _ ha
          apply Finset.sum_eq_zero; intro c _; simp [Ne.symm ha]
        · intro h; exact absurd h1 h
      · rw [if_neg (by tauto)]
        symm; apply Finset.sum_eq_zero; intro a _; apply Finset.sum_eq_zero; intro c hc
        rw [if_neg]; rintro ⟨-, rfl⟩; exact h2 hc
    · rw [if_neg (by tauto)]
      symm; apply Finset.sum_eq_zero; intro a ha; apply Finset.sum_eq_zero; intro c _
      rw [if_neg]; rintro ⟨rfl, -⟩; exact h1 ha

theorem weight_nonneg (H : Network) (hH : ∀ e ∈ H.arcs, 0 ≤ e.capacity) (A C : Finset ℕ) :
    0 ≤ weight H A C := by
  unfold weight
  apply List.sum_nonneg
  intro x hx
  rw [List.mem_map] at hx
  obtain ⟨e, he, rfl⟩ := hx
  split_ifs
  · exact hH e he
  · exact le_refl 0

theorem list_sum_map_filter {α : Type} (l : List α) (p : α → Bool) (g : α → ℝ) :
    ((l.filter p).map g).sum = (l.map fun x => if p x then g x else 0).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    by_cases hx : p x
    · simp [hx, ih]
    · simp [hx, ih]

theorem cut_coalesce (H : Network) (r : ℕ) (X : Finset ℕ)
    (hcap : ∀ e ∈ H.arcs, 0 ≤ e.capacity) (hX : X ⊆ H.vertices) (hr : r ∉ X) :
    cut (coalesce H r) X = weight H (H.vertices \ X) X := by
  classical
  unfold cut coalesce
  simp only
  rw [weight_eq_sum_pairs H]
  unfold weight
  rw [List.map_map, list_sum_map_filter, Finset.sum_map_toList, ← Finset.sum_product']
  rw [show (H.vertices \ X) ×ˢ X = ((H.vertices ×ˢ H.vertices).filter
      fun p => p.1 ∈ H.vertices \ X ∧ p.2 ∈ X) by
    ext p; simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_sdiff]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, hX h3⟩, ⟨h1, h2⟩, h3⟩
    · rintro ⟨-, h, h3⟩; exact ⟨h, h3⟩]
  rw [Finset.sum_filter]
  apply Finset.sum_congr (by rfl)
  intro p hp
  simp only [Function.comp_apply]
  have hw := weight_nonneg H hcap {p.1} {p.2}
  unfold weight at hw
  generalize (List.map (fun e => if e.tail ∈ ({p.1} : Finset ℕ) ∧
        e.head ∈ ({p.2} : Finset ℕ) then e.capacity else 0) H.arcs).sum = w at hw ⊢
  by_cases hin : p.1 ∈ H.vertices \ X ∧ p.2 ∈ X
  · have hne : p.1 ≠ p.2 := by
      intro h; rw [Finset.mem_sdiff] at hin; exact hin.1.2 (h ▸ hin.2)
    have hr2 : p.2 ≠ r := by rintro h; exact hr (h ▸ hin.2)
    rw [if_pos hin]
    by_cases hpos : 0 < w
    · rw [if_pos (by simp [hne, hr2, hpos])]
    · rw [if_neg (by simp [hpos])]; linarith
  · rw [if_neg hin]; split_ifs <;> rfl

theorem restrict_cut_eq (G : Network) (r : ℕ) (S X : Finset ℕ) (hG : G.Valid)
    (hr : r ∉ S) (hX : X ⊆ S) : cut (restrict G r S) X = cut G X := by
  classical
  unfold restrict
  have hrX : r ∉ X := fun h => hr (hX h)
  rw [cut_coalesce _ r X ?_ ?_ hrX]
  · unfold cut weight
    simp only [List.map_map]
    congr 1
    apply List.map_congr_left
    intro e he
    obtain ⟨ht, -, -⟩ := hG e he
    simp only [Function.comp_apply]
    have h1 : ((if e.head ∈ S then e.head else r) ∈ X) ↔ e.head ∈ X := by
      split_ifs with h
      · rfl
      · exact ⟨fun h' => absurd h' hrX, fun h' => absurd (hX h') h⟩
    have h2 : ((if e.tail ∈ S then e.tail else r) ∈ insert r S \ X) ↔ e.tail ∈ G.vertices \ X := by
      simp only [Finset.mem_sdiff, Finset.mem_insert]
      split_ifs with h
      · exact ⟨fun h' => ⟨ht, h'.2⟩, fun h' => ⟨Or.inr h, h'.2⟩⟩
      · exact ⟨fun _ => ⟨ht, fun h' => h (hX h')⟩, fun _ => ⟨Or.inl rfl, hrX⟩⟩
    simp only [h1, h2]
  · intro e he
    simp only [List.mem_map] at he
    obtain ⟨e', he', rfl⟩ := he
    exact (hG e' he').2.2
  · intro x hx; exact Finset.mem_insert_of_mem (hX hx)

end ChenCapacityTerminals.Exact



namespace ChenCapacityTerminals.Exact

theorem sum_indegree_le (G : Network) (V : Finset ℕ) :
    ∑ v ∈ V, indegree G v ≤ G.arcs.length := by
  classical
  unfold indegree
  have key : ∀ l : List Arc, ∑ v ∈ V, (l.filter fun e => e.head = v).length ≤ l.length := by
    intro l
    induction l with
    | nil => simp
    | cons e es ih =>
      simp only [List.filter_cons, List.length_cons]
      have : ∑ v ∈ V, (if (decide (e.head = v)) = true then
          (e :: es.filter fun e => e.head = v) else es.filter fun e => e.head = v).length
          = ∑ v ∈ V, ((es.filter fun e => e.head = v).length + if e.head = v then 1 else 0) := by
        apply Finset.sum_congr rfl; intro v _
        by_cases h : e.head = v <;> simp [h]
      rw [this, Finset.sum_add_distrib]
      have h2 : ∑ v ∈ V, (if e.head = v then 1 else 0) ≤ 1 := by
        rw [Finset.sum_ite_eq]; split_ifs <;> simp
      omega
  exact key G.arcs

theorem mass_indegreeMass_le (G : Network) (r : ℕ) :
    mass (indegreeMass G r) G.vertices ≤ G.size := by
  unfold mass Network.size
  have h1 : ∀ v ∈ G.vertices, indegreeMass G r v ≤ 1 + indegree G v := by
    intro v _; unfold indegreeMass; split_ifs <;> omega
  calc ∑ v ∈ G.vertices, indegreeMass G r v ≤ ∑ v ∈ G.vertices, (1 + indegree G v) :=
        Finset.sum_le_sum h1
    _ = G.vertices.card + ∑ v ∈ G.vertices, indegree G v := by
        rw [Finset.sum_add_distrib]; simp
    _ ≤ G.vertices.card + G.arcs.length := by
        have := sum_indegree_le G G.vertices; omega

theorem separatorThreshold_mul (G : Network) (d : ℕ) (hn : 0 < G.vertices.card) :
    G.size * d ≤ G.vertices.card * separatorThreshold G d := by
  unfold separatorThreshold
  have h1 := Nat.div_add_mod (G.size * d + G.vertices.card - 1) G.vertices.card
  have h2 := Nat.mod_lt (G.size * d + G.vertices.card - 1) hn
  generalize G.size * d = a at *
  generalize G.vertices.card = n at *
  generalize n * ((a + n - 1) / n) = X at *
  omega

theorem separatorThreshold_le (G : Network) (d : ℕ) (hn : 0 < G.vertices.card)
    (hd : d ≤ G.vertices.card) : separatorThreshold G d ≤ G.size + 1 := by
  unfold separatorThreshold
  apply Nat.div_le_of_le_mul
  have : G.size * d ≤ G.size * G.vertices.card := Nat.mul_le_mul_left _ hd
  have h3 : G.vertices.card * (G.size + 1) = G.size * G.vertices.card + G.vertices.card := by ring
  rw [h3]; omega

end ChenCapacityTerminals.Exact


open ChenCapacityTerminals.Exact

namespace ChenCapacityTerminals.Exact

theorem pinningTime_of_terminalTime (P : List TrulySubcubicAPSP.Instr) (hP : TerminalTime P) :
    PinningTime P := by
  intro p q h
  obtain ⟨B, C, k, hB, hC, hrun⟩ := hP p q (h + p + 2)
  refine ⟨B, C, k, hB, hC, ?_⟩
  intro G r d L hpar hpoly hnum hden W hW
  apply hrun G r d L _ _ hpar _ W hW
  have hn2 : 2 ≤ G.n := hpar.1.1
  have hcard : G.network.vertices.card = G.n := by simp [IntegerInput.network]
  have hlen : G.network.arcs.length = G.arcs.length := by simp [IntegerInput.network]
  have hsize : G.network.size = G.n + G.arcs.length := by
    unfold Network.size; rw [hcard, hlen]
  have hm : G.arcs.length ≤ G.n ^ p := hpoly.1
  have hmono : ∀ a b : ℕ, a ≤ b → G.n ^ a ≤ G.n ^ b := fun a b hab =>
    Nat.pow_le_pow_right (by omega) hab
  have hpow2 : G.n + G.n ^ p + 1 ≤ G.n ^ (p + 2) := by
    have e : G.n ^ (p + 2) = G.n ^ p * G.n * G.n := by ring
    have h1 : 1 ≤ G.n ^ p := Nat.one_le_pow _ _ (by omega)
    rw [e]
    generalize G.n ^ p = x at *
    generalize G.n = y at *
    have h3 : x * 2 ≤ x * y := Nat.mul_le_mul_left x hn2
    have h4 : x * y * 2 ≤ x * y * y := Nat.mul_le_mul_left (x * y) hn2
    have h5 : 1 * y ≤ x * y := Nat.mul_le_mul_right y h1
    omega
  refine ⟨hpoly, ?_, ?_, ?_, ?_⟩
  · have := separatorThreshold_le G.network d (by rw [hcard]; omega) (by rw [hcard]; exact hpar.2.2.2.1)
    rw [hsize] at this
    have := hmono (p + 2) (h + p + 2) (by omega)
    omega
  · have := mass_indegreeMass_le G.network r
    rw [hsize] at this
    have := hmono (p + 2) (h + p + 2) (by omega)
    omega
  · exact le_trans hnum (hmono _ _ (by omega))
  · exact le_trans hden (hmono _ _ (by omega))

end ChenCapacityTerminals.Exact

theorem solution :
    ∃ C : ℝ, ∃ k : ℕ, ∃ P : List TrulySubcubicAPSP.Instr, 0 < C ∧ PinningTime P ∧
      ∀ (G : IntegerInput) (r d : ℕ) (L : ℚ),
        TerminalParameters G r d L (indegreeMass G.network r) (separatorThreshold G.network d) →
        (∃ c, LegalConstruction G.network r d L
          (indegreeMass G.network r) (separatorThreshold G.network d) c) ∧
        ∀ c, LegalConstruction G.network r d L
          (indegreeMass G.network r) (separatorThreshold G.network d) c →
            PinningShape C k G.network r d L c := by
  obtain ⟨P, hP⟩ := terminal_machine_realization
  obtain ⟨C0, hC0, hcard⟩ := terminal_cardinality
  refine ⟨C0 + 1, 1, P, by linarith, pinningTime_of_terminalTime P hP, ?_⟩
  intro G r d L hpar
  obtain ⟨hGv, hprep, hd, hdn, hL, ht, hmass⟩ := hpar
  have hcardV : G.network.vertices.card = G.n := by simp [IntegerInput.network]
  have hdn' : d ≤ G.network.vertices.card := by rw [hcardV]; exact hdn
  refine ⟨legal_construction_exists _ r d L _ _ hprep hd hdn' hL ht, ?_⟩
  intro c hc
  have hval : G.network.Valid := hprep.1
  set H := G.network with hH
  set b := indegreeMass H r
  set t := separatorThreshold H d
  set n := H.vertices.card
  set m := H.arcs.length
  have hn2 : 2 ≤ n := hprep.2.2.1
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog4 : 1 < Real.log (2 + (n : ℝ) + m) := by
    rw [Real.lt_log_iff_exp_lt (by positivity)]
    have : Real.exp 1 < 3 := by
      have := Real.exp_one_lt_d9; norm_num at this ⊢; linarith
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    have : (0 : ℝ) ≤ m := by positivity
    linarith
  refine ⟨?_, ?_, ?_⟩
  · -- cardinality
    obtain ⟨-, hc1⟩ := hcard H r d L b t c hprep hd hdn' hL ht hc
    have hmb : (mass b H.vertices : ℝ) ≤ (H.size : ℝ) := by
      exact_mod_cast mass_indegreeMass_le H r
    have hst : (H.size : ℝ) * d ≤ n * t := by
      exact_mod_cast separatorThreshold_mul H d (by omega)
    have hsizepos : (0 : ℝ) < H.size := by
      have : 0 < H.size := by unfold Network.size; omega
      exact_mod_cast this
    have hfrac : (mass b H.vertices : ℝ) / (t + 1 : ℕ) ≤ n / d := by
      rw [div_le_div_iff₀ (by positivity) hdpos]
      push_cast
      nlinarith
    have hlogm : Real.log (2 + (m : ℝ)) ≤ Real.log (2 + (n : ℝ) + m) := by
      apply Real.log_le_log (by positivity); linarith
    unfold polylog
    rw [pow_one]
    have hnd : (0 : ℝ) ≤ n / d := by positivity
    calc ((c.terminals H r ((L : ℝ) / (4 * d)) b t).card : ℝ)
        ≤ C0 * (n / d) * Real.log (2 + (m : ℝ)) + (mass b H.vertices : ℝ) / (t + 1 : ℕ) := hc1
      _ ≤ C0 * (n / d) * Real.log (2 + (n : ℝ) + m) + (n / d) * Real.log (2 + (n : ℝ) + m) := by
          gcongr
          nlinarith
      _ = (C0 + 1) * (n / d) * Real.log (2 + (n : ℝ) + m) := by ring
  · intro hlow S hS X hX
    have hrS : r ∉ S := by
      intro h; have := hS h; simp at this
    have hXS : X ⊆ S := by
      intro x hx
      have := hX hx
      simp only [restrict, coalesce, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with ⟨h1 | h1, h2⟩
      · exact absurd h1 h2
      · exact h1
    rw [restrict_cut_eq H r S X hval hrS hXS]
    have hXc : X ⊆ H.vertices \ (c.terminals H r ((L : ℝ) / (4 * d)) b t ∪ {r}) :=
      fun x hx => hS (hXS hx)
    have hexp := (terminal_expansion H r d L b t c hprep hd hdn' hL ht hc).1 hlow X hXc
    have hcoef : (0 : ℝ) < (terminalCoefficient n d : ℝ) * t := by
      have h1 : 0 < terminalCoefficient n d := by
        unfold terminalCoefficient; positivity
      have h2 : (1 : ℝ) ≤ t := by exact_mod_cast ht
      have : (0 : ℝ) < terminalCoefficient n d := by exact_mod_cast h1
      nlinarith
    have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
    rw [div_mul_eq_mul_div, div_le_iff₀ hcoef]
    rw [mul_div_assoc] at hexp
    have : (mass b X : ℝ) * L ≤ (terminalCoefficient n d : ℝ) * t * cut H X := by
      rw [← mul_div_assoc, le_div_iff₀ hLpos] at hexp; linarith
    linarith
  · intro S hS X hX
    have hrS : r ∉ S := by
      intro h; have := hS h; simp at this
    exact restrict_cut_eq H r S X hval hrS hX

