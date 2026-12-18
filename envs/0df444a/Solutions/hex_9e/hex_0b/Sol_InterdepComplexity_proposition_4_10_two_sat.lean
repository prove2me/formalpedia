-- Prove2me | solution 1 for InterdepComplexity.proposition_4_10_two_sat
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T08:00:25.370379+00:00
-- url     : https://prove2.me/submissions/d73baa2d-8530-4b99-ba90-ca18dfb41950

import Mathlib
import Definitions.hex_cf.hex_11.Def_InterdepComplexity_Model
import Definitions.hex_cf.hex_88.Def_InterdepComplexity_Ratios
import Definitions.hex_7c.hex_0c.Def_InterdepComplexity_TwoAgents

namespace InterdepComplexity.TwoSat

open Classical

theorem idx_inj {k : ℕ} {a b : Profile 2 k}
    (h : (a 0 : ℕ) * k + a 1 = (b 0 : ℕ) * k + b 1) : a = b := by
  have hk : 0 < k := Fin.pos (a 0)
  have ha1 : (a 1 : ℕ) < k := (a 1).isLt
  have hb1 : (b 1 : ℕ) < k := (b 1).isLt
  have e1 : (a 1 : ℕ) = b 1 := by
    have := congrArg (· % k) h
    simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt hb1] at this
    have h2 : ((a 0 : ℕ) * k + a 1) % k = a 1 := by
      rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha1]
    have h3 : ((b 0 : ℕ) * k + b 1) % k = b 1 := by
      rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb1]
    rw [← h2, ← h3, h]
  have e0 : (a 0 : ℕ) = b 0 := by
    have h2 : ((a 0 : ℕ) * k + a 1) / k = a 0 := by
      rw [add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt ha1, zero_add]
    have h3 : ((b 0 : ℕ) * k + b 1) / k = b 0 := by
      rw [add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt hb1, zero_add]
    rw [← h2, ← h3, h]
  funext j
  fin_cases j
  · exact Fin.ext e0
  · exact Fin.ext e1

theorem sum2 {k : ℕ} {x : AllocRule 2 k} (hx : ∀ s, ∑ i, x i s = 1) (s : Profile 2 k) :
    x 0 s + x 1 s = 1 := by
  have := hx s
  rwa [Fin.sum_univ_two] at this

theorem arc_mono {k : ℕ} {σ : SignalOrders 2 k} {x : AllocRule 2 k} (hx : x ∈ truthfulPolytope σ)
    {a b : Profile 2 k} (h : arc σ a b) : x 0 a ≤ x 0 b := by
  obtain ⟨_, hs, hm⟩ := hx
  rcases h with ⟨r, t, t', hσ, rfl, rfl⟩ | ⟨r, t, t', hσ, rfl, rfl⟩
  · exact hm 0 r t t' hσ
  · have := hm 1 r t t' hσ
    have e1 := sum2 hs (join 1 t r)
    have e2 := sum2 hs (join 1 t' r)
    linarith

theorem prec_mono {k : ℕ} {σ : SignalOrders 2 k} {x : AllocRule 2 k} (hx : x ∈ truthfulPolytope σ)
    {a b : Profile 2 k} (h : Relation.TransGen (arc σ) a b) : x 0 a ≤ x 0 b := by
  induction h with
  | single h => exact arc_mono hx h
  | tail _ h ih => exact ih.trans (arc_mono hx h)

theorem ratio_term_le {k : ℕ} {ρ : Fin 2 → Profile 2 k → ℝ} {x : AllocRule 2 k} {α : ℝ}
    (h : ratioD ρ x ≤ α) (s : Profile 2 k) : 1 / ∑ i, x i s * ρ i s ≤ α := by
  refine le_trans ?_ h
  unfold ratioD ratioV
  exact le_ciSup (f := fun s => 1 / ∑ i, x i s * ρ i s) (Set.finite_range _).bddAbove s

theorem one_div_le_iff' {r α : ℝ} (hr : 0 < r) (hα : 0 < α) : 1 / r ≤ α ↔ 1 / α ≤ r := by
  rw [div_le_iff₀ hr, div_le_iff₀ hα]
  constructor <;> intro h <;> linarith [mul_comm α r]

theorem part13 {k : ℕ} (ρ : Fin 2 → Profile 2 k → ℝ) (σ : SignalOrders 2 k)
    (hρ : ∀ i s, 0 < ρ i s) (α : ℝ) (hα : 0 < α) (G : ℕ → ℕ → Prop)
    (hG : ∀ a b : Profile 2 k, Prec σ a b ↔
      a ≠ b ∧ Relation.TransGen G ((a 0 : ℕ) * k + a 1) ((b 0 : ℕ) * k + b 1))
    (h1 : ∃ x ∈ detTruthful σ, ratioD ρ x ≤ α) :
    ∀ a b : Profile 2 k, ρ 1 a < 1 / α → ρ 0 b < 1 / α →
      ¬ Relation.ReflTransGen G ((a 0 : ℕ) * k + a 1) ((b 0 : ℕ) * k + b 1) := by
  obtain ⟨x, ⟨hT, hD⟩, hr⟩ := h1
  have hs := hT.2.1
  intro a b ha hb hab
  have xa : x 0 a = 1 := by
    rcases hD 0 a with h0 | h0
    · exfalso
      have e := sum2 hs a
      have x1 : x 1 a = 1 := by linarith
      have := ratio_term_le hr a
      rw [Fin.sum_univ_two, h0, x1] at this
      simp only [zero_mul, one_mul, zero_add] at this
      rw [one_div_le_iff' (hρ 1 a) hα] at this
      linarith
    · exact h0
  have xb : x 0 b = 0 := by
    rcases hD 0 b with h0 | h0
    · exact h0
    · exfalso
      have e := sum2 hs b
      have x1 : x 1 b = 0 := by linarith
      have := ratio_term_le hr b
      rw [Fin.sum_univ_two, h0, x1] at this
      simp only [zero_mul, one_mul, add_zero] at this
      rw [one_div_le_iff' (hρ 0 b) hα] at this
      linarith
  by_cases hab' : a = b
  · subst hab'; rw [xa] at xb; exact one_ne_zero xb
  rcases (Relation.reflTransGen_iff_eq_or_transGen).1 hab with he | ht
  · exact hab' (idx_inj he.symm)
  · have hp : Prec σ a b := (hG a b).2 ⟨hab', ht⟩
    have := prec_mono hT hp.1
    rw [xa, xb] at this
    exact absurd this (by norm_num)

theorem part32 {k : ℕ} (ρ : Fin 2 → Profile 2 k → ℝ) (α : ℝ) (G : ℕ → ℕ → Prop)
    (h3 : ∀ a b : Profile 2 k, ρ 1 a < 1 / α → ρ 0 b < 1 / α →
      ¬ Relation.ReflTransGen G ((a 0 : ℕ) * k + a 1) ((b 0 : ℕ) * k + b 1)) :
    ∃ y : ℕ → Bool,
        (∀ u w, G u w → (!(y u) || y w) = true) ∧
        (∀ s : Profile 2 k, ρ 0 s < 1 / α → y ((s 0 : ℕ) * k + s 1) = false) ∧
        (∀ s : Profile 2 k, ρ 1 s < 1 / α → y ((s 0 : ℕ) * k + s 1) = true) := by
  refine ⟨fun u => decide (∃ a : Profile 2 k, ρ 1 a < 1 / α ∧
      Relation.ReflTransGen G ((a 0 : ℕ) * k + a 1) u), ?_, ?_, ?_⟩
  · intro u w huw
    by_cases hu : ∃ a : Profile 2 k, ρ 1 a < 1 / α ∧ Relation.ReflTransGen G ((a 0 : ℕ) * k + a 1) u
    · obtain ⟨a, ha, hp⟩ := hu
      have : ∃ a : Profile 2 k, ρ 1 a < 1 / α ∧ Relation.ReflTransGen G ((a 0 : ℕ) * k + a 1) w :=
        ⟨a, ha, hp.tail huw⟩
      beta_reduce; rw [decide_eq_true this]; simp
    · beta_reduce; rw [decide_eq_false hu]; rfl
  · intro s hs
    simp only [decide_eq_false_iff_not, not_exists, not_and]
    intro a ha hp
    exact h3 a s ha hs hp
  · intro s hs
    simp only [decide_eq_true_eq]
    exact ⟨s, hs, Relation.ReflTransGen.refl⟩

theorem part21 {k : ℕ} (ρ : Fin 2 → Profile 2 k → ℝ) (σ : SignalOrders 2 k)
    (hρ : ∀ i s, 0 < ρ i s) (α : ℝ) (hα : 0 < α) (G : ℕ → ℕ → Prop)
    (hG : ∀ a b : Profile 2 k, Prec σ a b ↔
      a ≠ b ∧ Relation.TransGen G ((a 0 : ℕ) * k + a 1) ((b 0 : ℕ) * k + b 1))
    (h2 : ∃ y : ℕ → Bool,
        (∀ u w, G u w → (!(y u) || y w) = true) ∧
        (∀ s : Profile 2 k, ρ 0 s < 1 / α → y ((s 0 : ℕ) * k + s 1) = false) ∧
        (∀ s : Profile 2 k, ρ 1 s < 1 / α → y ((s 0 : ℕ) * k + s 1) = true)) :
    ∃ x ∈ detTruthful σ, ratioD ρ x ≤ α := by
  obtain ⟨y, hy, hF, hTr⟩ := h2
  have prop : ∀ u w, Relation.TransGen G u w → y u = true → y w = true := by
    intro u w h
    induction h with
    | single h => intro hu; have := hy _ _ h; simpa [hu] using this
    | tail _ h ih => intro hu; have := hy _ _ h; simpa [ih hu] using this
  let I : Profile 2 k → ℕ := fun s => (s 0 : ℕ) * k + s 1
  let x : AllocRule 2 k := fun i s =>
    if i = 0 then (if y (I s) then 1 else 0) else (if y (I s) then 0 else 1)
  have x0 : ∀ s, x 0 s = if y (I s) then 1 else 0 := fun s => by simp [x]
  have x1 : ∀ s, x 1 s = if y (I s) then 0 else 1 := fun s => by simp [x]
  have hsum : ∀ s, ∑ i, x i s = 1 := by
    intro s; rw [Fin.sum_univ_two, x0, x1]; split_ifs <;> norm_num
  have yprec : ∀ a b : Profile 2 k, arc σ a b → y (I a) = true → y (I b) = true := by
    intro a b hab hya
    by_cases he : a = b
    · subst he; exact hya
    · have hp : Prec σ a b := ⟨Relation.TransGen.single hab, he⟩
      exact prop _ _ ((hG a b).1 hp).2 hya
  refine ⟨x, ⟨⟨?_, hsum, ?_⟩, ?_⟩, ?_⟩
  · intro i s; fin_cases i <;> simp [x] <;> split_ifs <;> norm_num
  · intro i r t t' hσ
    fin_cases i
    · show x 0 (join 0 t r) ≤ x 0 (join 0 t' r)
      rw [x0, x0]
      have := yprec (join 0 t r) (join 0 t' r) (Or.inl ⟨r, t, t', hσ, rfl, rfl⟩)
      split_ifs with h1 h2 <;> simp_all
    · show x 1 (join 1 t r) ≤ x 1 (join 1 t' r)
      rw [x1, x1]
      have := yprec (join 1 t' r) (join 1 t r) (Or.inr ⟨r, t, t', hσ, rfl, rfl⟩)
      split_ifs with h1 h2 <;> simp_all
  · intro i s; fin_cases i <;> simp [x] <;> split_ifs <;> simp
  · unfold ratioD ratioV
    refine Real.iSup_le (fun s => ?_) hα.le
    rw [Fin.sum_univ_two, x0, x1]
    by_cases hys : y (I s) = true
    · simp only [hys, if_true, one_mul, zero_mul, add_zero]
      rw [one_div_le_iff' (hρ 0 s) hα]
      by_contra hc
      have := hF s (lt_of_not_ge hc)
      simp only [I] at hys
      rw [this] at hys; exact Bool.false_ne_true hys
    · simp only [hys, Bool.false_eq_true, if_false, zero_mul, one_mul, zero_add]
      rw [one_div_le_iff' (hρ 1 s) hα]
      by_contra hc
      exact hys (hTr s (lt_of_not_ge hc))

theorem main {k : ℕ} (ρ : Fin 2 → Profile 2 k → ℝ) (σ : SignalOrders 2 k)
    (hρ : ∀ i s, 0 < ρ i s) (α : ℝ) (hα : 0 < α) (G : ℕ → ℕ → Prop)
    (hG : ∀ a b : Profile 2 k, Prec σ a b ↔
      a ≠ b ∧ Relation.TransGen G ((a 0 : ℕ) * k + a 1) ((b 0 : ℕ) * k + b 1)) :
    ((∃ x ∈ detTruthful σ, ratioD ρ x ≤ α) ↔
      ∃ y : ℕ → Bool,
        (∀ u w, G u w → (!(y u) || y w) = true) ∧
        (∀ s : Profile 2 k, ρ 0 s < 1 / α → y ((s 0 : ℕ) * k + s 1) = false) ∧
        (∀ s : Profile 2 k, ρ 1 s < 1 / α → y ((s 0 : ℕ) * k + s 1) = true)) ∧
    ((∃ x ∈ detTruthful σ, ratioD ρ x ≤ α) ↔
      ∀ a b : Profile 2 k, ρ 1 a < 1 / α → ρ 0 b < 1 / α →
        ¬ Relation.ReflTransGen G ((a 0 : ℕ) * k + a 1) ((b 0 : ℕ) * k + b 1)) :=
  ⟨⟨fun h => part32 ρ α G (part13 ρ σ hρ α hα G hG h), part21 ρ σ hρ α hα G hG⟩,
   ⟨part13 ρ σ hρ α hα G hG, fun h => part21 ρ σ hρ α hα G hG (part32 ρ α G h)⟩⟩

end InterdepComplexity.TwoSat

theorem solution {k : ℕ} (ρ : Fin 2 → InterdepComplexity.Profile 2 k → ℝ)
    (σ : InterdepComplexity.SignalOrders 2 k)
    (hρ : ∀ i s, 0 < ρ i s) (α : ℝ) (hα : 0 < α) (G : ℕ → ℕ → Prop)
    (hG : ∀ a b : InterdepComplexity.Profile 2 k, InterdepComplexity.Prec σ a b ↔
      a ≠ b ∧ Relation.TransGen G ((a 0 : ℕ) * k + a 1) ((b 0 : ℕ) * k + b 1)) :
    ((∃ x ∈ InterdepComplexity.detTruthful σ, InterdepComplexity.ratioD ρ x ≤ α) ↔
      ∃ y : ℕ → Bool,
        (∀ u w, G u w → (!(y u) || y w) = true) ∧
        (∀ s : InterdepComplexity.Profile 2 k, ρ 0 s < 1 / α → y ((s 0 : ℕ) * k + s 1) = false) ∧
        (∀ s : InterdepComplexity.Profile 2 k, ρ 1 s < 1 / α → y ((s 0 : ℕ) * k + s 1) = true)) ∧
    ((∃ x ∈ InterdepComplexity.detTruthful σ, InterdepComplexity.ratioD ρ x ≤ α) ↔
      ∀ a b : InterdepComplexity.Profile 2 k, ρ 1 a < 1 / α → ρ 0 b < 1 / α →
        ¬ Relation.ReflTransGen G ((a 0 : ℕ) * k + a 1) ((b 0 : ℕ) * k + b 1)) :=
  InterdepComplexity.TwoSat.main ρ σ hρ α hα G hG
