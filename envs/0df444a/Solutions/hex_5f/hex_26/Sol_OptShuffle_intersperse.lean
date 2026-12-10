-- Prove2me | solution 1 for OptShuffle.intersperse
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-09T22:00:01.039941+00:00
-- url     : https://prove2.me/submissions/d31c57f2-6c1a-4125-9852-2b579cda1929

-- REQUIRES published Thm_OptCompact_distribution
-- (Theorems.Thm_OptCompact_distribution must be a published, proved theorem; this sketch
-- proves OptShuffle.intersperse from OptCompact.distribution with all other helpers inlined.)
import Mathlib
import Definitions.hex_42.hex_01.Def_OptShuffle
import Theorems.hex_03.hex_e4.Thm_OptCompact_distribution


-- ===== inlined: Basic.lean =====
/-! Circuit library: concatenation, gate frame lemmas, uprob lemmas. -/

namespace OptShuffleAux

open OblivCircuit

variable {W : Type}

/-- Tape of a concatenation. -/
def tapeAppend : (c₁ c₂ : Circuit W) → Circuit.Tape (c₁ ++ c₂) ≃ c₁.Tape × c₂.Tape
  | [], c₂ => (Equiv.punitProd _).symm
  | g :: c₁, c₂ =>
      ((Equiv.refl (Fin g.m)).prodCongr (tapeAppend c₁ c₂)).trans
        (Equiv.prodAssoc _ _ _).symm

theorem run_append : (c₁ c₂ : Circuit W) → (t : Circuit.Tape (c₁ ++ c₂)) → (mem : ℕ → W) →
    Circuit.run (c₁ ++ c₂) t mem =
      Circuit.run c₂ (tapeAppend c₁ c₂ t).2 (Circuit.run c₁ (tapeAppend c₁ c₂ t).1 mem)
  | [], c₂, t, mem => rfl
  | g :: c₁, c₂, t, mem => by
      show Circuit.run (c₁ ++ c₂) t.2 (g.apply mem t.1) = _
      rw [run_append c₁ c₂ t.2]
      rfl

theorem cost_append (c₁ c₂ : Circuit W) : Circuit.cost (c₁ ++ c₂) = c₁.cost + c₂.cost := by
  simp [Circuit.cost]

theorem cost_cons (g : Gate W) (c : Circuit W) : Circuit.cost (g :: c) = g.k + c.cost := by
  simp [Circuit.cost]

theorem cost_nil : Circuit.cost ([] : Circuit W) = 0 := rfl

theorem maxArity_append {c₁ c₂ : Circuit W} {K : ℕ} (h₁ : c₁.MaxArity K) (h₂ : c₂.MaxArity K) :
    Circuit.MaxArity (c₁ ++ c₂) K := by
  intro g hg
  rcases List.mem_append.1 hg with h | h
  exacts [h₁ g h, h₂ g h]

theorem maxSample_append {c₁ c₂ : Circuit W} {M : ℕ} (h₁ : c₁.MaxSample M)
    (h₂ : c₂.MaxSample M) : Circuit.MaxSample (c₁ ++ c₂) M := by
  intro g hg
  rcases List.mem_append.1 hg with h | h
  exacts [h₁ g h, h₂ g h]

theorem maxArity_cons {g : Gate W} {c : Circuit W} {K : ℕ} (hg : g.k ≤ K) (h : c.MaxArity K) :
    Circuit.MaxArity (g :: c) K := by
  intro g' hg'
  rcases List.mem_cons.1 hg' with rfl | h'
  exacts [hg, h g' h']

theorem maxSample_cons {g : Gate W} {c : Circuit W} {M : ℕ} (hg : g.m ≤ M) (h : c.MaxSample M) :
    Circuit.MaxSample (g :: c) M := by
  intro g' hg'
  rcases List.mem_cons.1 hg' with rfl | h'
  exacts [hg, h g' h']

theorem maxSample_of_det {c : Circuit W} {M : ℕ} (hM : 1 ≤ M) (h : c.Deterministic) :
    c.MaxSample M := fun g hg => (h g hg).symm ▸ hM

/-! ## Gates -/

theorem Gate.apply_of_not_mem (g : Gate W) (mem : ℕ → W) (ρ : Fin g.m) (a : ℕ)
    (ha : ∀ i, g.addr i ≠ a) : g.apply mem ρ a = mem a := by
  unfold Gate.apply
  have : ¬ ∃ i, g.addr i = a := fun ⟨i, hi⟩ => ha i hi
  simp only [this, dite_false]

theorem Gate.apply_addr (g : Gate W) (mem : ℕ → W) (ρ : Fin g.m) (i : Fin g.k) :
    g.apply mem ρ (g.addr i) = g.f (fun j => mem (g.addr j)) ρ i := by
  unfold Gate.apply
  have h : ∃ j, g.addr j = g.addr i := ⟨i, rfl⟩
  simp only [h, dite_true]
  congr 1
  exact g.addr_inj (Classical.choose_spec h)

/-! ## Probability -/

theorem uprob_eq {Ω : Type*} [Fintype Ω] (E : Ω → Prop) [DecidablePred E] :
    uprob E = ((Finset.univ.filter E).card : ℝ) / (Fintype.card Ω : ℝ) := by
  unfold uprob
  congr

end OptShuffleAux

-- ===== inlined: Unif.lean =====
/-! Uniformity of composed permutations: fiber counting. -/

namespace OptShuffleAux

open OblivCircuit Finset

/-- Number of `true` entries. -/
def cnt {n : ℕ} (B : Fin n → Bool) : ℕ := (univ.filter fun i => B i = true).card

theorem cnt_comp_perm {n : ℕ} (m : Fin n → Bool) (τ : Equiv.Perm (Fin n)) :
    cnt (m ∘ τ) = cnt m := by
  unfold cnt
  refine Finset.card_bij (fun i _ => τ i) ?_ ?_ ?_
  · intro a ha; simpa using ha
  · intro a _ b _ h; exact τ.injective h
  · intro b hb
    refine ⟨τ.symm b, ?_, by simp⟩
    simpa using hb

theorem uprob_comp_of_fiber {Ω : Type*} [Fintype Ω] {n : ℕ} {α : Type*}
    (Θ : Ω → Equiv.Perm (Fin n)) (K : ℕ) (hK0 : 0 < K)
    (hK : ∀ τ, (univ.filter fun ω => Θ ω = τ).card = K) (x y : Fin n → α) :
    uprob (fun ω => x ∘ Θ ω = y) = uprob (fun τ : Equiv.Perm (Fin n) => x ∘ τ = y) := by
  classical
  rw [uprob_eq, uprob_eq]
  have h1 : (univ.filter fun ω => x ∘ Θ ω = y).card =
      K * (univ.filter fun τ : Equiv.Perm (Fin n) => x ∘ τ = y).card := by
    rw [card_eq_sum_card_fiberwise (f := Θ) (t := univ.filter fun τ => x ∘ τ = y)
      (by intro ω hω; simpa using hω)]
    rw [mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun τ hτ => ?_
    rw [filter_filter, ← hK τ]
    congr 1
    ext ω
    simp only [mem_filter, mem_univ, true_and] at hτ ⊢
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨h ▸ hτ, h⟩
  have h2 : Fintype.card Ω = K * Fintype.card (Equiv.Perm (Fin n)) := by
    rw [← card_univ, card_eq_sum_card_fiberwise (f := Θ) (t := univ) (by simp)]
    rw [mul_comm, ← smul_eq_mul, ← card_univ, ← sum_const]
    refine sum_congr rfl fun τ _ => ?_
    rw [← hK τ]
  rw [h1, h2]
  have hp : (0 : ℝ) < Fintype.card (Equiv.Perm (Fin n)) := by
    exact_mod_cast Fintype.card_pos
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK0
  push_cast
  field_simp

/-- Fibers of `(p, t) ↦ β p * σ (A t)` all have the size of a fiber of `A`. -/
theorem fiber_card {n : ℕ} {P T : Type*} [Fintype P] [Fintype T] (m : Fin n → Bool)
    (β : P → Equiv.Perm (Fin n)) (hβinj : Function.Injective β) (hβm : ∀ p, m ∘ β p = m)
    (hβsurj : ∀ ρ : Equiv.Perm (Fin n), m ∘ ρ = m → ∃ p, β p = ρ)
    (A : T → Fin n → Bool) (σ : (Fin n → Bool) → Equiv.Perm (Fin n))
    (hσ : ∀ t, m ∘ σ (A t) = A t)
    (K : ℕ) (hA : ∀ B, cnt B = cnt m → (univ.filter fun t => A t = B).card = K)
    (τ : Equiv.Perm (Fin n)) :
    (univ.filter fun q : P × T => β q.1 * σ (A q.2) = τ).card = K := by
  classical
  rw [← hA (m ∘ τ) (cnt_comp_perm m τ)]
  refine Finset.card_bij (fun q _ => q.2) ?_ ?_ ?_
  · intro q hq
    simp only [mem_filter, mem_univ, true_and] at hq ⊢
    funext i
    rw [← hq]
    simp only [Function.comp, Equiv.Perm.mul_apply]
    have h1 := congrFun (hβm q.1) (σ (A q.2) i)
    simp only [Function.comp] at h1
    rw [h1]
    exact (congrFun (hσ q.2) i).symm
  · intro q₁ h₁ q₂ h₂ h
    simp only [mem_filter, mem_univ, true_and] at h₁ h₂
    have e₁ : β q₁.1 = τ * (σ (A q₁.2))⁻¹ := eq_mul_inv_of_mul_eq h₁
    have e₂ : β q₂.1 = τ * (σ (A q₂.2))⁻¹ := eq_mul_inv_of_mul_eq h₂
    rw [h] at e₁
    exact Prod.ext (hβinj (e₁.trans e₂.symm)) h
  · intro t ht
    simp only [mem_filter, mem_univ, true_and] at ht
    have hρ : m ∘ ⇑(τ * (σ (A t))⁻¹) = m := by
      funext i
      simp only [Function.comp, Equiv.Perm.mul_apply]
      have h1 := congrFun ht ((σ (A t))⁻¹ i)
      simp only [Function.comp] at h1
      rw [← h1]
      have h2 := congrFun (hσ t) ((σ (A t))⁻¹ i)
      simp only [Function.comp] at h2
      rw [← h2]; simp
    obtain ⟨p, hp⟩ := hβsurj _ hρ
    refine ⟨(p, t), ?_, rfl⟩
    simp [hp]

end OptShuffleAux

-- ===== inlined: Samp.lean =====
/-! Sequential sampling of a uniformly random bit vector with a fixed number of ones, and a
counting circuit. -/

namespace OptShuffleAux

open OblivCircuit Finset

/-- The word holding `k mod 2^w`. -/
def wnat (w k : ℕ) : Word w := ⟨k % 2 ^ w, Nat.mod_lt _ (Nat.two_pow_pos w)⟩

theorem wnat_val {w k : ℕ} (h : k < 2 ^ w) : (wnat w k).val = k := Nat.mod_eq_of_lt h

/-- The encoding of a bit used by `OptCompact.loadRecsBits`. -/
def bitw (w : ℕ) (b : Bool) : Word w :=
  if b then ⟨1 % 2 ^ w, Nat.mod_lt _ (Nat.two_pow_pos w)⟩ else Word.zero w

theorem cnt_eq_sum {n : ℕ} (B : Fin n → Bool) : cnt B = ∑ i, if B i = true then 1 else 0 := by
  unfold cnt; rw [card_filter]

theorem cnt_cons {k : ℕ} (b : Bool) (B : Fin k → Bool) :
    cnt (Fin.cons b B : Fin (k + 1) → Bool) = (if b = true then 1 else 0) + cnt B := by
  rw [cnt_eq_sum, cnt_eq_sum, Fin.sum_univ_succ]
  simp

theorem cnt_le {n : ℕ} (B : Fin n → Bool) : cnt B ≤ n := by
  unfold cnt
  exact (card_filter_le _ _).trans (by simp)

theorem cnt_tail {k : ℕ} (B : Fin (k + 1) → Bool) :
    cnt B = (if B 0 = true then 1 else 0) + cnt (Fin.tail B) := by
  conv_lhs => rw [← Fin.cons_self_tail B]
  exact cnt_cons _ _

theorem two_inj {a b : ℕ} (h : a ≠ b) : Function.Injective (![a, b] : Fin 2 → ℕ) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [eq_comm]

/-! ## Sampling gates -/

/-- Draw `ρ ∈ Fin (k+1)`, write the bit `ρ < r` to cell `a` (`r` = counter in cell `C`) and
decrement the counter when the bit is `1`. -/
def sampGate (w C a k : ℕ) (h : C ≠ a) : Gate (Word w) where
  k := 2
  addr := ![C, a]
  addr_inj := two_inj h
  m := k + 1
  m_pos := Nat.succ_pos k
  f := fun v ρ => ![wnat w ((v 0).val - if ρ.val < (v 0).val then 1 else 0),
    bitw w (decide (ρ.val < (v 0).val))]

/-- Sampling gates for positions `base + j, …, base + j + k - 1`. -/
def sampC (w C base : ℕ) : (k j : ℕ) → base + j + k ≤ C → Circuit (Word w)
  | 0, _, _ => []
  | k + 1, j, h => sampGate w C (base + j) k (by omega) :: sampC w C base k (j + 1) (by omega)

/-- The bits produced by the sampling gates, with initial counter `r`. -/
def samp (w C base : ℕ) : (k j : ℕ) → (h : base + j + k ≤ C) → (sampC w C base k j h).Tape →
    ℕ → Fin k → Bool
  | 0, _, _, _, _ => Fin.elim0
  | k + 1, j, h, t, r =>
      Fin.cons (decide (t.1.val < r))
        (samp w C base k (j + 1) (by omega) t.2 (if t.1.val < r then r - 1 else r))

theorem sampC_cost (w C base : ℕ) : ∀ k j h, (sampC w C base k j h).cost = 2 * k
  | 0, _, _ => rfl
  | k + 1, j, h => by
      rw [sampC, cost_cons, sampC_cost w C base k (j + 1)]
      simp only [sampGate]; ring

theorem sampC_arity (w C base : ℕ) : ∀ k j h, (sampC w C base k j h).MaxArity 2
  | 0, _, _ => fun g hg => by simp [sampC] at hg
  | k + 1, j, h => maxArity_cons (by simp [sampGate]) (sampC_arity w C base k (j + 1) _)

theorem sampC_sample (w C base : ℕ) : ∀ k j h, (sampC w C base k j h).MaxSample k
  | 0, _, _ => fun g hg => by simp [sampC] at hg
  | k + 1, j, h => maxSample_cons (by simp [sampGate])
      (fun g hg => (sampC_sample w C base k (j + 1) _ g hg).trans (Nat.le_succ k))

theorem cnt_samp (w C base : ℕ) : ∀ k j h t r, r ≤ k → cnt (samp w C base k j h t r) = r
  | 0, _, _, _, r, hr => by
      have : r = 0 := by omega
      subst this; unfold cnt; simp
  | k + 1, j, h, t, r, hr => by
      rw [samp, cnt_cons]
      by_cases hρ : t.1.val < r
      · simp only [hρ, decide_true, if_true]
        rw [cnt_samp w C base k (j + 1) _ _ _ (by omega)]; omega
      · simp only [hρ, decide_false, if_false, Bool.false_eq_true]
        have : t.1.val < k + 1 := t.1.isLt
        rw [cnt_samp w C base k (j + 1) _ _ _ (by omega)]; omega

theorem card_fin_lt (k r : ℕ) (hr : r ≤ k) :
    (univ.filter fun ρ : Fin k => ρ.val < r).card = r := by
  have : (univ.filter fun ρ : Fin k => ρ.val < r) = (univ : Finset (Fin r)).map
      (Fin.castLEEmb hr) := by
    ext ρ
    simp only [mem_filter, mem_univ, true_and, mem_map, Fin.castLEEmb_apply]
    constructor
    · intro h; exact ⟨⟨ρ.val, h⟩, rfl⟩
    · rintro ⟨i, rfl⟩; simp
  rw [this, card_map, card_univ, Fintype.card_fin]

theorem card_fin_ge (k r : ℕ) (hr : r ≤ k) :
    (univ.filter fun ρ : Fin k => ¬ ρ.val < r).card = k - r := by
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin k)))
    (fun ρ : Fin k => ρ.val < r)
  rw [card_fin_lt k r hr, card_univ, Fintype.card_fin] at h
  omega

/-- Card of a filter on a product, as a sum over the first coordinate. -/
theorem card_filter_prod {α β : Type*} [Fintype α] [Fintype β] (P : α × β → Prop)
    [DecidablePred P] :
    (univ.filter P).card = ∑ a, (univ.filter fun b => P (a, b)).card := by
  classical
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) (by simp)]
  refine sum_congr rfl fun a _ => ?_
  refine Finset.card_bij (fun q _ => q.2) ?_ ?_ ?_
  · intro q hq; simp only [mem_filter, mem_univ, true_and] at hq ⊢; rw [← hq.2]; exact hq.1
  · intro q₁ h₁ q₂ h₂ h
    simp only [mem_filter, mem_univ, true_and] at h₁ h₂
    exact Prod.ext (h₁.2.trans h₂.2.symm) h
  · intro b hb
    simp only [mem_filter, mem_univ, true_and] at hb
    exact ⟨(a, b), by simp [hb], rfl⟩

theorem card_samp (w C base : ℕ) : ∀ k j h r (B : Fin k → Bool), cnt B = r →
    (univ.filter fun t => samp w C base k j h t r = B).card = r.factorial * (k - r).factorial
  | 0, j, h, r, B, hB => by
      have : r = 0 := by have := cnt_le B; omega
      subst this
      simp only [Nat.factorial_zero, Nat.sub_zero, mul_one]
      have hall : ∀ t, samp w C base 0 j h t 0 = B := fun t => funext fun i => i.elim0
      rw [Finset.filter_true_of_mem (fun t _ => hall t)]
      rfl
  | k + 1, j, h, r, B, hB => by
      classical
      have key : ∀ t : (sampC w C base (k + 1) j h).Tape,
          (samp w C base (k + 1) j h t r = B ↔
            decide (t.1.val < r) = B 0 ∧
              samp w C base k (j + 1) (by omega) t.2 (if t.1.val < r then r - 1 else r) =
                Fin.tail B) := by
        intro t
        rw [samp]
        constructor
        · intro e; rw [← e]; exact ⟨rfl, rfl⟩
        · rintro ⟨e1, e2⟩; rw [e1, e2]; exact Fin.cons_self_tail B
      simp_rw [key]
      refine Eq.trans (card_filter_prod (α := Fin (k + 1))
        (β := (sampC w C base k (j + 1) (by omega)).Tape) (fun t =>
        decide (t.1.val < r) = B 0 ∧
          samp w C base k (j + 1) (by omega) t.2 (if t.1.val < r then r - 1 else r) =
            Fin.tail B)) ?_
      have hBt := cnt_tail B
      by_cases hb : B 0 = true
      · rw [if_pos hb] at hBt
        have hr : r ≤ k + 1 := by have := cnt_le B; omega
        have : ∀ ρ : Fin (k + 1), (univ.filter fun t =>
            decide (ρ.val < r) = B 0 ∧
              samp w C base k (j + 1) (by omega) t (if ρ.val < r then r - 1 else r) =
                Fin.tail B).card =
            if ρ.val < r then (r - 1).factorial * (k - (r - 1)).factorial else 0 := by
          intro ρ
          by_cases hρ : ρ.val < r
          · simp only [hρ, decide_true, hb, true_and, if_true]
            exact card_samp w C base k (j + 1) _ (r - 1) (Fin.tail B) (by omega)
          · simp [hρ, hb]
        rw [sum_congr rfl fun ρ _ => this ρ, sum_ite, sum_const_zero, add_zero, sum_const,
          card_fin_lt _ _ hr, smul_eq_mul]
        obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
        simp only [Nat.add_sub_cancel]
        rw [Nat.factorial_succ, show k + 1 - (r' + 1) = k - r' by omega]
        ring
      · have hb' : B 0 = false := by simpa using hb
        rw [if_neg hb] at hBt
        have hr : r ≤ k := by have := cnt_le (Fin.tail B); omega
        have : ∀ ρ : Fin (k + 1), (univ.filter fun t =>
            decide (ρ.val < r) = B 0 ∧
              samp w C base k (j + 1) (by omega) t (if ρ.val < r then r - 1 else r) =
                Fin.tail B).card =
            if ¬ ρ.val < r then r.factorial * (k - r).factorial else 0 := by
          intro ρ
          by_cases hρ : ρ.val < r
          · simp [hρ, hb']
          · simp only [hρ, decide_false, hb', true_and, if_false, not_false_eq_true, if_true]
            exact card_samp w C base k (j + 1) _ r (Fin.tail B) (by omega)
        rw [sum_congr rfl fun ρ _ => this ρ, sum_ite, sum_const_zero, add_zero, sum_const,
          card_fin_ge _ _ (by omega), smul_eq_mul]
        rw [show k + 1 - r = (k - r) + 1 by omega, Nat.factorial_succ]
        ring

end OptShuffleAux

-- ===== inlined: Mem.lean =====
/-! Memory semantics of the sampling and counting circuits. -/

namespace OptShuffleAux

open OblivCircuit Finset

theorem sampGate_apply_C (w C a k : ℕ) (h : C ≠ a) (mem : ℕ → Word w) (ρ : Fin (sampGate w C a k h).m) :
    (sampGate w C a k h).apply mem ρ C =
      wnat w ((mem C).val - if ρ.val < (mem C).val then 1 else 0) := by
  exact Gate.apply_addr (sampGate w C a k h) mem ρ ⟨0, by simp [sampGate]⟩

theorem sampGate_apply_a (w C a k : ℕ) (h : C ≠ a) (mem : ℕ → Word w) (ρ : Fin (sampGate w C a k h).m) :
    (sampGate w C a k h).apply mem ρ a = bitw w (decide (ρ.val < (mem C).val)) := by
  exact Gate.apply_addr (sampGate w C a k h) mem ρ ⟨1, by simp [sampGate]⟩

theorem sampGate_apply_other (w C a k : ℕ) (h : C ≠ a) (mem : ℕ → Word w) (ρ : Fin (sampGate w C a k h).m)
    (b : ℕ) (hb1 : b ≠ C) (hb2 : b ≠ a) : (sampGate w C a k h).apply mem ρ b = mem b := by
  apply Gate.apply_of_not_mem
  intro i
  fin_cases i <;> simp [sampGate] <;> omega

theorem run_sampC_frame (w C base : ℕ) : ∀ (k j : ℕ) (h : base + j + k ≤ C)
    (t : (sampC w C base k j h).Tape) (mem : ℕ → Word w) (a : ℕ), a ≠ C →
    (a < base + j ∨ base + j + k ≤ a) → Circuit.run (sampC w C base k j h) t mem a = mem a
  | 0, _, _, _, _, _, _, _ => rfl
  | k + 1, j, h, t, mem, a, haC, ha => by
      obtain ⟨ρ, t⟩ := t
      show Circuit.run (sampC w C base k (j + 1) _) t
        ((sampGate w C (base + j) k (by omega)).apply mem ρ) a = _
      rw [run_sampC_frame w C base k (j + 1) _ t _ a haC (by omega)]
      exact sampGate_apply_other w C (base + j) k _ mem ρ a haC (by omega)

theorem run_sampC_bits (w C base : ℕ) : ∀ (k j : ℕ) (h : base + j + k ≤ C)
    (t : (sampC w C base k j h).Tape) (mem : ℕ → Word w) (r : ℕ), r < 2 ^ w →
    mem C = wnat w r → ∀ i : Fin k,
      Circuit.run (sampC w C base k j h) t mem (base + j + i) = bitw w (samp w C base k j h t r i)
  | 0, _, _, _, _, _, _, _, i => i.elim0
  | k + 1, j, h, t, mem, r, hr, hC, i => by
      obtain ⟨ρ, t⟩ := t
      show Circuit.run (sampC w C base k (j + 1) _) t
        ((sampGate w C (base + j) k (by omega)).apply mem ρ) (base + j + i) =
          bitw w ((Fin.cons (decide (ρ.val < r))
            (samp w C base k (j + 1) (by omega) t (if ρ.val < r then r - 1 else r)) :
              Fin (k + 1) → Bool) i)
      have hCv : (mem C).val = r := by rw [hC]; exact wnat_val hr
      refine Fin.cases ?_ (fun i' => ?_) i
      · rw [run_sampC_frame w C base k (j + 1) _ t _ _ (by simp; omega) (by simp)]
        simp only [Fin.val_zero, add_zero, Fin.cons_zero]
        rw [sampGate_apply_a, hCv]
      · have hm : (sampGate w C (base + j) k (by omega)).apply mem ρ C =
            wnat w (if ρ.val < r then r - 1 else r) := by
          rw [sampGate_apply_C, hCv]
          split_ifs <;> rfl
        have := run_sampC_bits w C base k (j + 1) (by omega) t _
          (if ρ.val < r then r - 1 else r) (by split_ifs <;> omega) hm i'
        simp only [Fin.val_succ, Fin.cons_succ]
        rw [show base + j + (i'.val + 1) = base + (j + 1) + i'.val by omega, this]

/-! ## Counting gates -/

/-- Add `mark (header of record i)` to the counter in cell `C`. -/
def cntGate (w s C i : ℕ) (mark : Word w → Bool) (h : s * i ≠ C) : Gate (Word w) where
  k := 2
  addr := ![s * i, C]
  addr_inj := two_inj h
  m := 1
  m_pos := Nat.one_pos
  f := fun v _ => ![v 0, wnat w ((v 1).val + if mark (v 0) then 1 else 0)]

theorem cntGate_apply_C (w s C i : ℕ) (mark : Word w → Bool) (h : s * i ≠ C)
    (mem : ℕ → Word w) (ρ : Fin (cntGate w s C i mark h).m) :
    (cntGate w s C i mark h).apply mem ρ C =
      wnat w ((mem C).val + if mark (mem (s * i)) then 1 else 0) :=
  Gate.apply_addr (cntGate w s C i mark h) mem ρ (⟨1, Nat.one_lt_two⟩ : Fin 2)

theorem lt_of_mul {s j k C : ℕ} (hs : 0 < s) (h : s * (j + (k + 1)) ≤ C) : s * j < C := by
  have : s * j < s * (j + (k + 1)) := Nat.mul_lt_mul_of_pos_left (by omega) hs
  omega

theorem mul_mono' {s j k C : ℕ} (h : s * (j + (k + 1)) ≤ C) : s * (j + 1 + k) ≤ C := by
  rwa [show j + 1 + k = j + (k + 1) by omega]

/-- Counting gates for records `j, …, j + k - 1`. -/
def cntC (w s C : ℕ) (mark : Word w → Bool) (hs : 0 < s) :
    (k j : ℕ) → s * (j + k) ≤ C → Circuit (Word w)
  | 0, _, _ => []
  | k + 1, j, h => cntGate w s C j mark (lt_of_mul hs h).ne ::
      cntC w s C mark hs k (j + 1) (mul_mono' h)

theorem cntC_cost (w s C : ℕ) (mark : Word w → Bool) (hs : 0 < s) :
    ∀ k j h, (cntC w s C mark hs k j h).cost = 2 * k
  | 0, _, _ => rfl
  | k + 1, j, h => by
      rw [cntC, cost_cons, cntC_cost w s C mark hs k (j + 1)]
      simp only [cntGate]; ring

theorem cntC_arity (w s C : ℕ) (mark : Word w → Bool) (hs : 0 < s) :
    ∀ k j h, (cntC w s C mark hs k j h).MaxArity 2
  | 0, _, _ => fun g hg => by simp [cntC] at hg
  | k + 1, j, h => maxArity_cons (by simp [cntGate]) (cntC_arity w s C mark hs k (j + 1) _)

theorem cntC_det (w s C : ℕ) (mark : Word w → Bool) (hs : 0 < s) :
    ∀ k j h, (cntC w s C mark hs k j h).Deterministic
  | 0, _, _ => fun g hg => by simp [cntC] at hg
  | k + 1, j, h => by
      intro g hg
      rcases List.mem_cons.1 hg with rfl | hg
      · rfl
      · exact cntC_det w s C mark hs k (j + 1) _ g hg

theorem run_cntC (w s C : ℕ) (mark : Word w → Bool) (hs : 0 < s) :
    ∀ (k j : ℕ) (h : s * (j + k) ≤ C) (t : (cntC w s C mark hs k j h).Tape)
    (mem : ℕ → Word w), (mem C).val + k < 2 ^ w → ∀ a,
      Circuit.run (cntC w s C mark hs k j h) t mem a =
        if a = C then
          wnat w ((mem C).val + ∑ i : Fin k, if mark (mem (s * (j + i))) then 1 else 0)
        else mem a
  | 0, j, h, t, mem, hk, a => by
      show mem a = _
      split_ifs with ha
      · subst ha; simp only [univ_eq_empty, sum_empty, add_zero]
        exact (Fin.ext (wnat_val (by omega))).symm
      · rfl
  | k + 1, j, h, t, mem, hk, a => by
      obtain ⟨ρ, t⟩ := t
      show Circuit.run (cntC w s C mark hs k (j + 1) _) t
        ((cntGate w s C j mark (lt_of_mul hs h).ne).apply mem ρ) a = _
      have hjC : s * j < C := lt_of_mul hs h
      have hother : ∀ b, b ≠ C →
          (cntGate w s C j mark (lt_of_mul hs h).ne).apply mem ρ b = mem b := by
        intro b hb
        by_cases hbj : b = s * j
        · subst hbj
          exact Gate.apply_addr (cntGate w s C j mark (lt_of_mul hs h).ne) mem ρ
            (⟨0, Nat.two_pos⟩ : Fin 2)
        · apply Gate.apply_of_not_mem
          intro i; fin_cases i <;> simp [cntGate] <;> omega
      have hgC : (cntGate w s C j mark (lt_of_mul hs h).ne).apply mem ρ C =
          wnat w ((mem C).val + if mark (mem (s * j)) then 1 else 0) :=
        cntGate_apply_C w s C j mark _ mem ρ
      have hgCv : ((cntGate w s C j mark (lt_of_mul hs h).ne).apply mem ρ C).val =
          (mem C).val + if mark (mem (s * j)) then 1 else 0 := by
        rw [hgC]; apply wnat_val; split_ifs <;> omega
      rw [run_cntC w s C mark hs k (j + 1) _ t _ (by rw [hgCv]; split_ifs <;> omega) a]
      split_ifs with ha
      · rw [hgCv, Fin.sum_univ_succ]
        simp only [Fin.val_zero, add_zero, Fin.val_succ]
        have : ∀ i : Fin k, (cntGate w s C j mark (lt_of_mul hs h).ne).apply mem ρ
            (s * (j + 1 + i)) = mem (s * (j + (i + 1))) := by
          intro i
          rw [hother _ ?_, show j + 1 + i.val = j + (i.val + 1) by omega]
          have : s * (j + 1 + i) < s * (j + (k + 1)) :=
            Nat.mul_lt_mul_of_pos_left (by omega) hs
          omega
        simp only [this]
        congr 1
        ring
      · exact hother a ha

end OptShuffleAux

-- ===== inlined: Lib2.lean =====
/-! Generic lemmas: uprob under equivalences, tapes, zero gate, stabilizer decomposition. -/

namespace OptShuffleAux

open OblivCircuit Finset

theorem uprob_equiv {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] (e : Ω ≃ Ω') (E : Ω' → Prop) :
    uprob (fun ω => E (e ω)) = uprob E := by
  classical
  rw [uprob_eq, uprob_eq, Fintype.card_congr e]
  congr 2
  refine Finset.card_bij (fun ω _ => e ω) ?_ ?_ ?_
  · intro a ha; simpa using ha
  · intro a _ b _ h; exact e.injective h
  · intro b hb; exact ⟨e.symm b, by simpa using hb, by simp⟩

theorem uprob_prod_irrel {Ω Q : Type*} [Fintype Ω] [Fintype Q] [Nonempty Q] (E : Ω → Prop) :
    uprob (fun q : Ω × Q => E q.1) = uprob E := by
  classical
  rw [uprob_eq, uprob_eq]
  have : (univ.filter fun q : Ω × Q => E q.1) = (univ.filter E) ×ˢ (univ : Finset Q) := by
    ext q; simp
  rw [this, card_product, Fintype.card_prod, card_univ]
  have hQ : (0 : ℝ) < Fintype.card Q := by exact_mod_cast Fintype.card_pos
  push_cast
  rw [mul_div_mul_right _ _ hQ.ne']

instance tape_nonempty {W : Type} : (c : Circuit W) → Nonempty (Circuit.Tape c)
  | [] => ⟨PUnit.unit⟩
  | g :: c => by
      haveI := tape_nonempty c
      haveI : Nonempty (Fin g.m) := ⟨⟨0, g.m_pos⟩⟩
      exact inferInstanceAs (Nonempty (Fin g.m × Circuit.Tape c))

theorem card_filter_equiv_fst {T X Y : Type*} [Fintype T] [Fintype X] [Fintype Y]
    (e : T ≃ X × Y) (P : X → Prop) [DecidablePred P] :
    (univ.filter fun t => P (e t).1).card = (univ.filter P).card * Fintype.card Y := by
  rw [← card_univ (α := Y), ← card_product]
  refine Finset.card_bij (fun t _ => e t) ?_ ?_ ?_
  · intro a ha; simpa using ha
  · intro a _ b _ h; exact e.injective h
  · intro b hb; exact ⟨e.symm b, by simpa using hb, by simp⟩

theorem card_filter_equiv_snd {T X Y : Type*} [Fintype T] [Fintype X] [Fintype Y]
    (e : T ≃ X × Y) (P : Y → Prop) [DecidablePred P] :
    (univ.filter fun t => P (e t).2).card = Fintype.card X * (univ.filter P).card := by
  rw [← card_univ (α := X), ← card_product]
  refine Finset.card_bij (fun t _ => e t) ?_ ?_ ?_
  · intro a ha; simpa using ha
  · intro a _ b _ h; exact e.injective h
  · intro b hb; exact ⟨e.symm b, by simpa using hb, by simp⟩

/-! ## Zero gate -/

/-- Set cell `C` to `0`. -/
def zeroGate (w C : ℕ) : Gate (Word w) where
  k := 1
  addr := ![C]
  addr_inj := fun i j _ => Subsingleton.elim i j
  m := 1
  m_pos := Nat.one_pos
  f := fun _ _ => ![Word.zero w]

theorem zeroGate_apply (w C : ℕ) (mem : ℕ → Word w) (ρ : Fin (zeroGate w C).m) (a : ℕ) :
    (zeroGate w C).apply mem ρ a = if a = C then Word.zero w else mem a := by
  split_ifs with h
  · rw [h]; exact Gate.apply_addr (zeroGate w C) mem ρ (⟨0, Nat.one_pos⟩ : Fin 1)
  · apply Gate.apply_of_not_mem
    intro i; fin_cases i; simp [zeroGate]; exact Ne.symm h

/-! ## Stabilizer of a marking: decomposition into two pointwise stabilizers -/

section Stab

variable {n : ℕ} (m : Fin n → Bool)

/-- Permutations fixing every unmarked point. -/
abbrev FixF := {π : Equiv.Perm (Fin n) // ∀ i, m i = false → π i = i}
/-- Permutations fixing every marked point. -/
abbrev FixH := {π : Equiv.Perm (Fin n) // ∀ i, m i = true → π i = i}

theorem fixF_pres (π : FixF m) : m ∘ π.1 = m := by
  funext i
  simp only [Function.comp]
  by_cases hi : m i = false
  · rw [π.2 i hi]
  · have hπi : m (π.1 i) = true := by
      by_contra h
      have h' : m (π.1 i) = false := by simpa using h
      have e := π.1.injective (π.2 _ h')
      rw [e] at h'; exact hi h'
    rw [hπi]; simpa using hi

theorem fixH_pres (π : FixH m) : m ∘ π.1 = m := by
  funext i
  simp only [Function.comp]
  by_cases hi : m i = true
  · rw [π.2 i hi]
  · have hπi : m (π.1 i) = false := by
      by_contra h
      have h' : m (π.1 i) = true := by simpa using h
      have e := π.1.injective (π.2 _ h')
      rw [e] at h'; exact hi h'
    rw [hπi]; simpa using hi

/-- `(π, δ) ↦ π * δ`. -/
def stabMul (p : FixF m × FixH m) : Equiv.Perm (Fin n) := p.1.1 * p.2.1

theorem stabMul_pres (p : FixF m × FixH m) : m ∘ stabMul m p = m := by
  unfold stabMul
  rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, fixF_pres, fixH_pres]

theorem stabMul_inj : Function.Injective (stabMul m) := by
  rintro ⟨π, δ⟩ ⟨π', δ'⟩ h
  simp only [stabMul] at h
  have hd : ∀ i, m i = false → δ.1 i = δ'.1 i := by
    intro i hi
    have e := congrArg (fun f : Equiv.Perm (Fin n) => f i) h
    simp only [Equiv.Perm.mul_apply] at e
    have h1 : m (δ.1 i) = false := by rw [← hi]; exact congrFun (fixH_pres m δ) i
    have h2 : m (δ'.1 i) = false := by rw [← hi]; exact congrFun (fixH_pres m δ') i
    rwa [π.2 _ h1, π'.2 _ h2] at e
  have hdd : δ = δ' := by
    apply Subtype.ext; ext i
    cases hi : m i
    · rw [hd i hi]
    · rw [δ.2 i hi, δ'.2 i hi]
  subst hdd
  have : π.1 = π'.1 := mul_right_cancel h
  rw [Subtype.ext this]

theorem stabMul_surj (ρ : Equiv.Perm (Fin n)) (hρ : m ∘ ρ = m) : ∃ p, stabMul m p = ρ := by
  have hρ' : ∀ i, m (ρ i) = m i := fun i => congrFun hρ i
  have h1 : ∀ x, (m (ρ x) = true) ↔ (m x = true) := fun x => by rw [hρ']
  have h2 : ∀ x, (m (ρ x) = false) ↔ (m x = false) := fun x => by rw [hρ']
  let π : Equiv.Perm (Fin n) := Equiv.Perm.ofSubtype (ρ.subtypePerm (p := fun x => m x = true) h1)
  let δ : Equiv.Perm (Fin n) := Equiv.Perm.ofSubtype (ρ.subtypePerm (p := fun x => m x = false) h2)
  have hπ : ∀ i, m i = false → π i = i := fun i hi =>
    Equiv.Perm.ofSubtype_subtypePerm_of_not_mem h1 (by simp [hi])
  have hδ : ∀ i, m i = true → δ i = i := fun i hi =>
    Equiv.Perm.ofSubtype_subtypePerm_of_not_mem h2 (by simp [hi])
  refine ⟨(⟨π, hπ⟩, ⟨δ, hδ⟩), ?_⟩
  ext i
  simp only [stabMul, Equiv.Perm.mul_apply]
  cases hi : m i
  · have hdi : δ i = ρ i := Equiv.Perm.ofSubtype_subtypePerm_of_mem h2 hi
    rw [hdi, hπ _ (by rw [hρ']; exact hi)]
  · rw [hδ i hi]
    exact congrArg _ (Equiv.Perm.ofSubtype_subtypePerm_of_mem h1 hi)

end Stab

end OptShuffleAux

-- ===== inlined: RD.lean =====
/-! Claim 6.7 (IntersperseRD), conditional on the distribution statement (Theorem 5.21). -/

namespace OptShuffleAux

open OblivCircuit OptCompact Finset

/-- The statement of `OptCompact.distribution` (Theorem 5.21), verbatim. -/
def DistStmt : Prop :=
  ∀ (w s n : ℕ) (hs : 0 < s) (mark : Word w → Bool) (hn : n < 2 ^ w),
    ∃ c : Circuit (Word w), c.Deterministic ∧ c.MaxArity 8 ∧ c.cost ≤ 2 ^ 1000 * s * n ∧
      ∃ σ : (Fin n → Bool) → (Fin n → Bool) → Equiv.Perm (Fin n),
      ∀ (x : Fin n → Rec w s) (A : Fin n → Bool),
        countMarked (fun r => mark (header hs r)) x = (Finset.univ.filter fun i => A i = true).card →
        ∀ t : c.Tape,
          readRecs w s n 0 (c.run t (loadRecsBits x A))
              = x ∘ σ (fun i => mark (header hs (x i))) A ∧
          IsDistribution (fun r => mark (header hs r)) x A
            (readRecs w s n 0 (c.run t (loadRecsBits x A)))

theorem loadRecs_header {w s n : ℕ} (hs : 0 < s) (x : Fin n → Rec w s) (i : Fin n) :
    loadRecs x (s * i) = header hs (x i) := by
  have h : s * i < s * n := Nat.mul_lt_mul_of_pos_left i.2 hs
  unfold loadRecs header
  rw [dif_pos h]
  have e1 : (⟨s * i / s, by rw [Nat.mul_div_cancel_left _ hs]; exact i.2⟩ : Fin n)
      = i := Fin.ext (by simp [Nat.mul_div_cancel_left _ hs])
  have e2 : (⟨s * i % s, Nat.mod_lt _ hs⟩ : Fin s) = ⟨0, hs⟩ := Fin.ext (by simp)
  dsimp only
  rw [e1, e2]

theorem loadRecs_high {w s n : ℕ} (x : Fin n → Rec w s) (a : ℕ) (ha : s * n ≤ a) :
    loadRecs x a = Word.zero w := by
  unfold loadRecs; rw [dif_neg (by omega)]

theorem maxArity_mono {W : Type} {c : Circuit W} {K L : ℕ} (h : c.MaxArity K) (hKL : K ≤ L) :
    c.MaxArity L := fun g hg => (h g hg).trans hKL

theorem maxSample_mono {W : Type} {c : Circuit W} {K L : ℕ} (h : c.MaxSample K) (hKL : K ≤ L) :
    c.MaxSample L := fun g hg => (h g hg).trans hKL

section RD

variable (w s n : ℕ) (mark : Word w → Bool) (hs : 0 < s)

/-- Count the reals into cell `s n + n`. -/
abbrev rdC1 : Circuit (Word w) := cntC w s (s * n + n) mark hs n 0 (by simp)
/-- Sample the bit array `A` (at `s n, …, s n + n - 1`). -/
abbrev rdC2 : Circuit (Word w) := sampC w (s * n + n) (s * n) n 0 (by omega)
/-- Reset the counter. -/
abbrev rdC3 : Circuit (Word w) := [zeroGate w (s * n + n)]
/-- Preprocessing: count, sample, reset. -/
abbrev rdPre : Circuit (Word w) := rdC1 w s n mark hs ++ (rdC2 w s n ++ rdC3 w s n)

/-- The sampling part of a preprocessing tape. -/
def rdProj (t : (rdPre w s n mark hs).Tape) : (rdC2 w s n).Tape :=
  (tapeAppend (rdC2 w s n) (rdC3 w s n)
    (tapeAppend (rdC1 w s n mark hs) (rdC2 w s n ++ rdC3 w s n) t).2).1

/-- The sampled bit array, for `r` reals. -/
def rdA (t : (rdPre w s n mark hs).Tape) (r : ℕ) : Fin n → Bool :=
  samp w (s * n + n) (s * n) n 0 (by omega) (rdProj w s n mark hs t) r

theorem run_rdPre (hn : n < 2 ^ w) (x : Fin n → Rec w s) (t : (rdPre w s n mark hs).Tape) :
    Circuit.run (rdPre w s n mark hs) t (loadRecs x) =
      loadRecsBits x (rdA w s n mark hs t (cnt fun i => mark (header hs (x i)))) := by
  set r := cnt fun i => mark (header hs (x i)) with hr
  have hrn : r ≤ n := cnt_le _
  unfold rdPre
  rw [run_append, run_append]
  set t1 := (tapeAppend (rdC1 w s n mark hs) (rdC2 w s n ++ rdC3 w s n) t).1
  set t23 := (tapeAppend (rdC1 w s n mark hs) (rdC2 w s n ++ rdC3 w s n) t).2
  set t2 := (tapeAppend (rdC2 w s n) (rdC3 w s n) t23).1
  set t3 := (tapeAppend (rdC2 w s n) (rdC3 w s n) t23).2
  have hC0 : (loadRecs x (s * n + n)).val = 0 := by
    rw [loadRecs_high x _ (by omega)]; rfl
  -- after counting
  have h1 : ∀ a, Circuit.run (rdC1 w s n mark hs) t1 (loadRecs x) a =
      if a = s * n + n then wnat w r else loadRecs x a := by
    intro a
    unfold rdC1
    rw [run_cntC w s _ mark hs n 0 _ t1 _ (by rw [hC0]; omega) a]
    split_ifs
    · congr 1
      rw [hC0, zero_add, hr, cnt_eq_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [zero_add, loadRecs_header hs x i]
    · rfl
  set mem1 := Circuit.run (rdC1 w s n mark hs) t1 (loadRecs x)
  have hmem1C : mem1 (s * n + n) = wnat w r := by rw [h1]; simp
  funext a
  show (zeroGate w (s * n + n)).apply (Circuit.run (rdC2 w s n) t2 mem1) t3.1 a = _
  rw [zeroGate_apply]
  unfold loadRecsBits
  by_cases haC : a = s * n + n
  · rw [if_pos haC, dif_neg (by omega), loadRecs_high x _ (by omega)]
  rw [if_neg haC]
  by_cases hab : s * n ≤ a ∧ a < s * n + n
  · rw [dif_pos hab]
    obtain ⟨i, rfl⟩ : ∃ i, a = s * n + 0 + i := ⟨a - s * n, by omega⟩
    have := run_sampC_bits w (s * n + n) (s * n) n 0 (by omega) t2 mem1 r (by omega) hmem1C
      ⟨i, by omega⟩
    simp only at this
    rw [this]
    unfold bitw rdA rdProj
    simp only [add_zero, Nat.add_sub_cancel_left]
    rfl
  · rw [dif_neg hab]
    rw [show Circuit.run (rdC2 w s n) t2 mem1 a = mem1 a from
      run_sampC_frame w (s * n + n) (s * n) n 0 (by omega) t2 mem1 a haC (by omega)]
    rw [h1, if_neg haC]

end RD

end OptShuffleAux

-- ===== inlined: RDMain.lean =====
/-! Claim 6.7 (IntersperseRD) from the distribution statement. -/

namespace OptShuffleAux

open OblivCircuit OptCompact Finset

theorem uprob_true {Ω : Type*} [Fintype Ω] [Nonempty Ω] (E : Ω → Prop) (h : ∀ ω, E ω) :
    uprob E = 1 := by
  classical
  rw [uprob_eq, filter_true_of_mem (fun ω _ => h ω), card_univ]
  have : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  field_simp

/-- `((a, b), c) ↦ ((a, c), b)`. -/
def swapE (α β γ : Type*) : (α × β) × γ ≃ (α × γ) × β where
  toFun q := ((q.1.1, q.2), q.1.2)
  invFun q := ((q.1.1, q.2), q.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem rdPre_cost (w s n : ℕ) (mark : Word w → Bool) (hs : 0 < s) :
    (rdPre w s n mark hs).cost = 4 * n + 1 := by
  rw [rdPre, cost_append, cost_append, rdC1, rdC2, cntC_cost, sampC_cost]
  simp [rdC3, cost_cons, cost_nil, zeroGate]
  ring

theorem rdPre_arity (w s n : ℕ) (mark : Word w → Bool) (hs : 0 < s) :
    (rdPre w s n mark hs).MaxArity 8 :=
  maxArity_append (maxArity_mono (cntC_arity _ _ _ _ _ _ _ _) (by norm_num))
    (maxArity_append (maxArity_mono (sampC_arity _ _ _ _ _ _) (by norm_num))
      (maxArity_cons (by simp [zeroGate]) (fun g hg => by simp at hg)))

theorem rdPre_sample (w s n : ℕ) (mark : Word w → Bool) (hs : 0 < s) (hn : n < 2 ^ w) :
    (rdPre w s n mark hs).MaxSample (2 ^ w) :=
  maxSample_append (maxSample_of_det Nat.one_le_two_pow (cntC_det _ _ _ _ _ _ _ _))
    (maxSample_append (maxSample_mono (sampC_sample _ _ _ _ _ _) hn.le)
      (maxSample_cons (by simp [zeroGate]; exact Nat.one_le_two_pow) (fun g hg => by simp at hg)))

theorem intersperse_rd_of_dist (hdist : DistStmt) (w s n : ℕ) (hs : 0 < s)
    (mark : Word w → Bool) (hn : n < 2 ^ w) :
    ∃ c : Circuit (Word w), c.MaxArity 8 ∧ c.MaxSample (2 ^ w) ∧ c.cost ≤ 2 ^ 1002 * s * n ∧
      ∀ (dum : Rec w s) (x y : Fin n → Rec w s),
        (∀ i, mark (header hs (x i)) = false → x i = dum) →
        uprob (fun ω : {π : Equiv.Perm (Fin n) //
              ∀ i, mark (header hs (x i)) = false → π i = i} × c.Tape =>
            OptShuffle.output c ω.2 (x ∘ ω.1.1) = y) =
          uprob (fun π : Equiv.Perm (Fin n) => x ∘ π = y) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · refine ⟨[], fun g hg => by simp at hg, fun g hg => by simp at hg, by simp [cost_nil], ?_⟩
    intro dum x y _
    have hxy : ∀ f : Fin 0 → Rec w s, f = y := fun f => funext fun i => i.elim0
    haveI : Nonempty {π : Equiv.Perm (Fin 0) //
        ∀ i, mark (header hs (x i)) = false → π i = i} := ⟨⟨1, fun _ _ => rfl⟩⟩
    rw [uprob_true _ (fun _ => hxy _), uprob_true _ (fun _ => hxy _)]
  obtain ⟨cd, hdet, har, hcost, σ, hσ⟩ := hdist w s n hs mark hn
  refine ⟨rdPre w s n mark hs ++ cd, maxArity_append (rdPre_arity w s n mark hs) har,
    maxSample_append (rdPre_sample w s n mark hs hn) (maxSample_of_det Nat.one_le_two_pow hdet),
    ?_, ?_⟩
  · rw [cost_append, rdPre_cost]
    have h2 : (2 : ℕ) ^ 1002 = 4 * 2 ^ 1000 := by
      rw [show 1002 = 2 + 1000 from rfl, pow_add]; norm_num
    have hK : 2 ≤ (2 : ℕ) ^ 1000 :=
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ 1000 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
    have hsn : n ≤ s * n := Nat.le_mul_of_pos_left n hs
    rw [h2]
    generalize (2 : ℕ) ^ 1000 = K at *
    have h3 : 2 * n ≤ K * (s * n) := Nat.mul_le_mul hK hsn
    nlinarith
  -- the probability statement
  intro dum x y hdum
  -- output of the circuit
  have hout : ∀ (x' : Fin n → Rec w s) (t : (rdPre w s n mark hs ++ cd).Tape),
      OptShuffle.output (rdPre w s n mark hs ++ cd) t x' =
        x' ∘ σ (fun i => mark (header hs (x' i)))
          (rdA w s n mark hs (tapeAppend _ _ t).1 (cnt fun i => mark (header hs (x' i)))) := by
    intro x' t
    unfold OptShuffle.output
    rw [run_append, run_rdPre w s n mark hs hn]
    refine (hσ x' _ ?_ _).1
    show cnt _ = cnt _
    rw [rdA, cnt_samp _ _ _ _ _ _ _ _ (cnt_le _)]
  set m : Fin n → Bool := fun i => mark (header hs (x i)) with hm
  set T := (rdPre w s n mark hs ++ cd).Tape
  set r := cnt m with hr
  have hrn : r ≤ n := cnt_le m
  let A : T → Fin n → Bool := fun t => rdA w s n mark hs (tapeAppend _ _ t).1 r
  have hcntA : ∀ t, cnt (A t) = cnt m := fun t => cnt_samp _ _ _ _ _ _ _ _ hrn
  have hout' : ∀ (π : FixF m) (t : T),
      OptShuffle.output (rdPre w s n mark hs ++ cd) t (x ∘ π.1) = x ∘ ⇑(π.1 * σ m (A t)) := by
    intro π t
    rw [hout]
    have hmπ : (fun i => mark (header hs ((x ∘ π.1) i))) = m := fixF_pres m π
    rw [hmπ, Equiv.Perm.coe_mul]
    rfl
  have hσ' : ∀ t, m ∘ σ m (A t) = A t := by
    intro t
    obtain ⟨t0⟩ := (inferInstance : Nonempty cd.Tape)
    have h := hσ x (A t) (by show cnt _ = cnt _; rw [hcntA]) t0
    have h2 := h.2.2
    rw [h.1] at h2
    funext i
    exact h2 i
  have hdummy : ∀ (π : FixF m) (δ : FixH m), x ∘ ⇑(π.1 * δ.1) = x ∘ π.1 := by
    intro π δ; funext i
    simp only [Function.comp, Equiv.Perm.mul_apply]
    by_cases hi : m i = true
    · rw [δ.2 i hi]
    · have hi' : m i = false := by simpa using hi
      have hd : m (δ.1 i) = false := by rw [← hi']; exact congrFun (fixH_pres m δ) i
      rw [π.2 _ hd, π.2 _ hi', hdum _ hd, hdum _ hi']
  -- step 1: rewrite the event
  haveI : Nonempty (FixH m) := ⟨⟨1, fun _ _ => rfl⟩⟩
  have step1 : uprob (fun ω : FixF m × T =>
      OptShuffle.output (rdPre w s n mark hs ++ cd) ω.2 (x ∘ ω.1.1) = y) =
      uprob (fun q : (FixF m × FixH m) × T => x ∘ ⇑(stabMul m q.1 * σ m (A q.2)) = y) := by
    calc uprob (fun ω : FixF m × T =>
          OptShuffle.output (rdPre w s n mark hs ++ cd) ω.2 (x ∘ ω.1.1) = y)
        = uprob (fun ω : FixF m × T => x ∘ ⇑(ω.1.1 * σ m (A ω.2)) = y) := by
          congr 1; funext ω; rw [hout']
      _ = uprob (fun q : (FixF m × T) × FixH m => x ∘ ⇑(q.1.1.1 * σ m (A q.1.2)) = y) :=
          (uprob_prod_irrel _).symm
      _ = uprob (fun q : (FixF m × FixH m) × T => x ∘ ⇑(q.1.1.1 * σ m (A q.2)) = y) :=
          (uprob_equiv (swapE _ _ _) _).symm
      _ = _ := by
          congr 1; funext q
          simp only [stabMul]
          rw [Equiv.Perm.coe_mul, Equiv.Perm.coe_mul, Equiv.Perm.coe_mul,
            ← Function.comp_assoc, ← Function.comp_assoc, ← Equiv.Perm.coe_mul, hdummy]
  change uprob (fun ω : FixF m × T =>
      OptShuffle.output (rdPre w s n mark hs ++ cd) ω.2 (x ∘ ω.1.1) = y) = _
  rw [step1]
  -- step 2: constant fibers
  classical
  set K := (Fintype.card (rdC1 w s n mark hs).Tape *
      (r.factorial * (n - r).factorial * Fintype.card (rdC3 w s n).Tape)) *
        Fintype.card cd.Tape with hK
  have hK0 : 0 < K := by
    rw [hK]
    have := Nat.factorial_pos r
    have := Nat.factorial_pos (n - r)
    have : 0 < Fintype.card (rdC1 w s n mark hs).Tape := Fintype.card_pos
    have : 0 < Fintype.card (rdC3 w s n).Tape := Fintype.card_pos
    have : 0 < Fintype.card cd.Tape := Fintype.card_pos
    positivity
  have hA : ∀ B, cnt B = cnt m → (univ.filter fun t => A t = B).card = K := by
    intro B hB
    rw [card_filter_equiv_fst (tapeAppend (rdPre w s n mark hs) cd)
      (fun u => rdA w s n mark hs u r = B)]
    unfold rdA rdProj
    rw [card_filter_equiv_snd (tapeAppend (rdC1 w s n mark hs) (rdC2 w s n ++ rdC3 w s n))
      (fun v => samp w (s * n + n) (s * n) n 0 _ (tapeAppend (rdC2 w s n) (rdC3 w s n) v).1 r = B)]
    rw [card_filter_equiv_fst (tapeAppend (rdC2 w s n) (rdC3 w s n))
      (fun z => samp w (s * n + n) (s * n) n 0 _ z r = B)]
    rw [card_samp _ _ _ _ _ _ r B (by rw [hB])]
  exact uprob_comp_of_fiber _ K hK0
    (fiber_card m (stabMul m) (stabMul_inj m) (stabMul_pres m) (stabMul_surj m) A
      (fun B => σ m B) hσ' K hA) x y

end OptShuffleAux

-- ===== inlined: Block.lean =====
/-! `blockPerm` is a bijection onto the stabilizer of the first block. -/

namespace OptShuffleAux

open OblivCircuit Finset

/-- Indicator of the first block. -/
def firstBlock (n₀ n₁ : ℕ) : Fin (n₀ + n₁) → Bool := fun i => decide ((i : ℕ) < n₀)

theorem blockPerm_castAdd {n₀ n₁ : ℕ} (π₀ : Equiv.Perm (Fin n₀)) (π₁ : Equiv.Perm (Fin n₁))
    (i : Fin n₀) : OptShuffle.blockPerm π₀ π₁ (Fin.castAdd n₁ i) = Fin.castAdd n₁ (π₀ i) := by
  simp [OptShuffle.blockPerm]

theorem blockPerm_natAdd {n₀ n₁ : ℕ} (π₀ : Equiv.Perm (Fin n₀)) (π₁ : Equiv.Perm (Fin n₁))
    (j : Fin n₁) : OptShuffle.blockPerm π₀ π₁ (Fin.natAdd n₀ j) = Fin.natAdd n₀ (π₁ j) := by
  simp [OptShuffle.blockPerm]

/-- `(π₀, π₁) ↦ blockPerm π₀ π₁`. -/
def bP {n₀ n₁ : ℕ} (p : Equiv.Perm (Fin n₀) × Equiv.Perm (Fin n₁)) : Equiv.Perm (Fin (n₀ + n₁)) :=
  OptShuffle.blockPerm p.1 p.2

theorem bP_pres {n₀ n₁ : ℕ} (p : Equiv.Perm (Fin n₀) × Equiv.Perm (Fin n₁)) :
    firstBlock n₀ n₁ ∘ bP p = firstBlock n₀ n₁ := by
  funext k
  refine Fin.addCases (fun i => ?_) (fun j => ?_) k
  · simp only [Function.comp, bP, blockPerm_castAdd, firstBlock, Fin.coe_castAdd]
    simp
  · simp only [Function.comp, bP, blockPerm_natAdd, firstBlock, Fin.coe_natAdd]
    simp

theorem bP_inj {n₀ n₁ : ℕ} : Function.Injective (bP (n₀ := n₀) (n₁ := n₁)) := by
  rintro ⟨π₀, π₁⟩ ⟨π₀', π₁'⟩ h
  simp only [bP] at h
  have h0 : π₀ = π₀' := by
    ext i
    have := congrArg (fun f : Equiv.Perm (Fin (n₀ + n₁)) => (f (Fin.castAdd n₁ i) : ℕ)) h
    simpa [blockPerm_castAdd] using this
  have h1 : π₁ = π₁' := by
    ext j
    have := congrArg (fun f : Equiv.Perm (Fin (n₀ + n₁)) => (f (Fin.natAdd n₀ j) : ℕ)) h
    simpa [blockPerm_natAdd] using this
  rw [h0, h1]

theorem bP_surj {n₀ n₁ : ℕ} (ρ : Equiv.Perm (Fin (n₀ + n₁)))
    (hρ : firstBlock n₀ n₁ ∘ ρ = firstBlock n₀ n₁) : ∃ p, bP p = ρ := by
  have hm : ∀ k, ((ρ k : ℕ) < n₀ ↔ (k : ℕ) < n₀) := by
    intro k
    have := congrFun hρ k
    simp only [Function.comp, firstBlock] at this
    simpa using this
  let f₀ : Fin n₀ → Fin n₀ := fun i => ⟨ρ (Fin.castAdd n₁ i), (hm _).2 (by simp)⟩
  let f₁ : Fin n₁ → Fin n₁ := fun j => ⟨ρ (Fin.natAdd n₀ j) - n₀, by
    have h1 : ¬ ((ρ (Fin.natAdd n₀ j) : ℕ) < n₀) := fun h => by
      have := (hm _).1 h; simp at this
    have := (ρ (Fin.natAdd n₀ j)).2
    omega⟩
  have hf₀ : Function.Injective f₀ := by
    intro a b h
    have : ρ (Fin.castAdd n₁ a) = ρ (Fin.castAdd n₁ b) := Fin.ext (by simpa [f₀] using h)
    have := ρ.injective this
    exact Fin.castAdd_injective _ _ this
  have hf₁ : Function.Injective f₁ := by
    intro a b h
    have ha : ¬ ((ρ (Fin.natAdd n₀ a) : ℕ) < n₀) := fun h => by
      have := (hm _).1 h; simp at this
    have hb : ¬ ((ρ (Fin.natAdd n₀ b) : ℕ) < n₀) := fun h => by
      have := (hm _).1 h; simp at this
    have h' : (ρ (Fin.natAdd n₀ a) : ℕ) = ρ (Fin.natAdd n₀ b) := by
      simp only [f₁, Fin.mk.injEq] at h; omega
    have := ρ.injective (Fin.ext h')
    exact Fin.natAdd_injective _ _ this
  let π₀ := Equiv.ofBijective f₀ (Finite.injective_iff_bijective.1 hf₀)
  let π₁ := Equiv.ofBijective f₁ (Finite.injective_iff_bijective.1 hf₁)
  refine ⟨(π₀, π₁), ?_⟩
  ext k
  refine Fin.addCases (fun i => ?_) (fun j => ?_) k
  · simp only [bP, blockPerm_castAdd, Fin.coe_castAdd]
    rfl
  · simp only [bP, blockPerm_natAdd, Fin.coe_natAdd]
    have h1 : ¬ ((ρ (Fin.natAdd n₀ j) : ℕ) < n₀) := fun h => by
      have := (hm _).1 h; simp at this
    show n₀ + ((ρ (Fin.natAdd n₀ j) : ℕ) - n₀) = _
    omega

end OptShuffleAux

-- ===== inlined: Copy.lean =====
/-! Copy and set circuits (in-place relayout of record arrays). -/

namespace OptShuffleAux

open OblivCircuit Finset

variable {W : Type}

/-- A copy instruction: source and distinct destination. -/
abbrev CP := {p : ℕ × ℕ // p.1 ≠ p.2}

/-- Copy cell `a` into cell `b ≠ a`. -/
def copyGate (a b : ℕ) (h : a ≠ b) : Gate W where
  k := 2
  addr := ![a, b]
  addr_inj := two_inj h
  m := 1
  m_pos := Nat.one_pos
  f := fun v _ => ![v 0, v 0]

theorem copyGate_apply (a b : ℕ) (h : a ≠ b) (mem : ℕ → W) (ρ : Fin (copyGate a b h : Gate W).m)
    (c : ℕ) : (copyGate a b h : Gate W).apply mem ρ c = if c = b then mem a else mem c := by
  split_ifs with hc
  · rw [hc]; exact Gate.apply_addr (copyGate a b h) mem ρ (⟨1, Nat.one_lt_two⟩ : Fin 2)
  · by_cases hca : c = a
    · rw [hca]; exact Gate.apply_addr (copyGate a b h) mem ρ (⟨0, Nat.two_pos⟩ : Fin 2)
    · apply Gate.apply_of_not_mem
      intro i; fin_cases i <;> simp [copyGate] <;> omega

/-- A list of copies, executed in order. -/
def copyC (ps : List CP) : Circuit W := ps.map fun p => copyGate p.1.1 p.1.2 p.2

theorem copyC_cost (ps : List CP) : (copyC ps : Circuit W).cost = 2 * ps.length := by
  induction ps with
  | nil => simp [copyC, cost_nil]
  | cons p ps ih =>
      simp only [copyC, List.map_cons] at ih ⊢
      rw [cost_cons, ih]
      simp [copyGate]; ring

theorem copyC_arity (ps : List CP) : (copyC ps : Circuit W).MaxArity 2 := by
  intro g hg
  simp only [copyC, List.mem_map] at hg
  obtain ⟨p, _, rfl⟩ := hg
  simp [copyGate]

theorem copyC_det (ps : List CP) : (copyC ps : Circuit W).Deterministic := by
  intro g hg
  simp only [copyC, List.mem_map] at hg
  obtain ⟨p, _, rfl⟩ := hg
  rfl

/-- Safety: a later copy never reads or rewrites a cell written by an earlier one. -/
def Safe (ps : List CP) : Prop := ps.Pairwise fun p q => p.1.2 ≠ q.1.2 ∧ p.1.2 ≠ q.1.1

theorem run_copyC_other : ∀ (ps : List CP) (t : (copyC ps : Circuit W).Tape) (mem : ℕ → W)
    (a : ℕ), (∀ p ∈ ps, p.1.2 ≠ a) → Circuit.run (copyC ps) t mem a = mem a
  | [], _, _, _, _ => rfl
  | p :: ps, t, mem, a, ha => by
      obtain ⟨ρ, t⟩ := t
      show Circuit.run (copyC ps) t ((copyGate p.1.1 p.1.2 p.2 : Gate W).apply mem ρ) a = _
      rw [run_copyC_other ps t _ a (fun q hq => ha q (List.mem_cons_of_mem _ hq)), copyGate_apply,
        if_neg (Ne.symm (ha p List.mem_cons_self))]

theorem run_copyC_dst : ∀ (ps : List CP), Safe ps → ∀ (t : (copyC ps : Circuit W).Tape)
    (mem : ℕ → W), ∀ p ∈ ps, Circuit.run (copyC ps) t mem p.1.2 = mem p.1.1
  | [], _, _, _, p, hp => by simp at hp
  | q :: ps, hsafe, t, mem, p, hp => by
      obtain ⟨ρ, t⟩ := t
      show Circuit.run (copyC ps) t ((copyGate q.1.1 q.1.2 q.2 : Gate W).apply mem ρ) p.1.2 = _
      rw [Safe, List.pairwise_cons] at hsafe
      rcases List.mem_cons.1 hp with rfl | hp
      · rw [run_copyC_other ps t _ _ (fun r hr => Ne.symm (hsafe.1 r hr).1), copyGate_apply, if_pos rfl]
      · rw [run_copyC_dst ps hsafe.2 t _ p hp, copyGate_apply,
          if_neg (Ne.symm (hsafe.1 p hp).2)]

/-! ## Setting cells to constants -/

/-- Set cell `a` to `v`. -/
def setGate (a : ℕ) (v : W) : Gate W where
  k := 1
  addr := ![a]
  addr_inj := fun i j _ => Subsingleton.elim i j
  m := 1
  m_pos := Nat.one_pos
  f := fun _ _ => ![v]

theorem setGate_apply (a : ℕ) (v : W) (mem : ℕ → W) (ρ : Fin (setGate a v).m) (c : ℕ) :
    (setGate a v).apply mem ρ c = if c = a then v else mem c := by
  split_ifs with h
  · rw [h]; exact Gate.apply_addr (setGate a v) mem ρ (⟨0, Nat.one_pos⟩ : Fin 1)
  · apply Gate.apply_of_not_mem
    intro i; fin_cases i; simp [setGate]; exact Ne.symm h

/-- A list of constant writes. -/
def setC (ps : List (ℕ × W)) : Circuit W := ps.map fun p => setGate p.1 p.2

theorem setC_cost (ps : List (ℕ × W)) : (setC ps).cost = ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
      simp only [setC, List.map_cons] at ih ⊢
      rw [cost_cons, ih]; simp [setGate]; ring

theorem setC_arity (ps : List (ℕ × W)) : (setC ps).MaxArity 1 := by
  intro g hg
  simp only [setC, List.mem_map] at hg
  obtain ⟨p, _, rfl⟩ := hg
  simp [setGate]

theorem setC_det (ps : List (ℕ × W)) : (setC ps).Deterministic := by
  intro g hg
  simp only [setC, List.mem_map] at hg
  obtain ⟨p, _, rfl⟩ := hg
  rfl

theorem run_setC_other : ∀ (ps : List (ℕ × W)) (t : (setC ps).Tape) (mem : ℕ → W)
    (a : ℕ), (∀ p ∈ ps, p.1 ≠ a) → Circuit.run (setC ps) t mem a = mem a
  | [], _, _, _, _ => rfl
  | p :: ps, t, mem, a, ha => by
      obtain ⟨ρ, t⟩ := t
      show Circuit.run (setC ps) t ((setGate p.1 p.2).apply mem ρ) a = _
      rw [run_setC_other ps t _ a (fun q hq => ha q (List.mem_cons_of_mem _ hq)), setGate_apply,
        if_neg (Ne.symm (ha p List.mem_cons_self))]

theorem run_setC_mem : ∀ (ps : List (ℕ × W)), ps.Pairwise (fun p q => p.1 ≠ q.1) →
    ∀ (t : (setC ps).Tape) (mem : ℕ → W), ∀ p ∈ ps, Circuit.run (setC ps) t mem p.1 = p.2
  | [], _, _, _, p, hp => by simp at hp
  | q :: ps, hd, t, mem, p, hp => by
      obtain ⟨ρ, t⟩ := t
      show Circuit.run (setC ps) t ((setGate q.1 q.2).apply mem ρ) p.1 = _
      rw [List.pairwise_cons] at hd
      rcases List.mem_cons.1 hp with rfl | hp
      · rw [run_setC_other ps t _ _ (fun r hr => Ne.symm (hd.1 r hr)), setGate_apply, if_pos rfl]
      · exact run_setC_mem ps hd.2 t _ p hp

end OptShuffleAux

-- ===== inlined: Relayout.lean =====
/-! Adding a tag word to every record (stride `s → s+1`) and removing it again, in place. -/

namespace OptShuffleAux

open OblivCircuit Finset

theorem divmod {d q r : ℕ} (hr : r < d) : (d * q + r) / d = q ∧ (d * q + r) % d = r := by
  have hd : 0 < d := by omega
  exact (Nat.div_mod_unique hd).2 ⟨by ring, hr⟩

theorem loadRecs_apply {w s n : ℕ} (x : Fin n → Rec w s) (i : Fin n) (j : Fin s) :
    loadRecs x (s * i + j) = x i j := by
  have hs : 0 < s := by have := j.2; omega
  have h : s * i + j < s * n := by
    have : s * (i + 1) ≤ s * n := Nat.mul_le_mul_left s i.2
    have := j.2; rw [Nat.mul_add] at *; omega
  obtain ⟨h1, h2⟩ := divmod (q := (i : ℕ)) j.2
  unfold loadRecs
  rw [dif_pos h]
  dsimp only
  congr 1
  · exact Fin.ext h1
  · exact Fin.ext h2

theorem mul_lt_of {s i n j : ℕ} (hi : i < n) (hj : j < s) : s * i + j < s * n := by
  have : s * (i + 1) ≤ s * n := Nat.mul_le_mul_left s hi
  rw [Nat.mul_add] at this; omega

/-- Expansion copies, in decreasing order of the source address. -/
def expandPairs (s n : ℕ) : List CP :=
  (List.range (s * n)).reverse.map fun a => ⟨(a, a + a / s + 1), by show a ≠ a + a / s + 1; generalize a / s = q; omega⟩

/-- Compression copies, in increasing order of the destination address. -/
def compressPairs (s n : ℕ) : List CP :=
  (List.range (s * n)).map fun a => ⟨(a + a / s + 1, a), by show a + a / s + 1 ≠ a; generalize a / s = q; omega⟩

theorem expandPairs_safe (s n : ℕ) : Safe (expandPairs s n) := by
  unfold Safe expandPairs
  rw [List.pairwise_map, List.pairwise_reverse]
  refine (List.pairwise_lt_range).imp ?_
  intro a b hab
  have : a / s ≤ b / s := Nat.div_le_div_right hab.le
  show (b + b / s + 1 ≠ a + a / s + 1) ∧ (b + b / s + 1 ≠ a)
  generalize a / s = qa at *
  generalize b / s = qb at *
  constructor <;> omega

theorem compressPairs_safe (s n : ℕ) : Safe (compressPairs s n) := by
  unfold Safe compressPairs
  rw [List.pairwise_map]
  refine (List.pairwise_lt_range).imp ?_
  intro a b hab
  show (a ≠ b) ∧ (a ≠ b + b / s + 1)
  generalize b / s = qb
  constructor <;> omega

theorem expandPairs_length (s n : ℕ) : (expandPairs s n).length = s * n := by
  simp [expandPairs]

theorem compressPairs_length (s n : ℕ) : (compressPairs s n).length = s * n := by
  simp [compressPairs]

/-- Tag writes: cell `(s+1) i` gets `tag i`. -/
def tagPairs {w : ℕ} (s n : ℕ) (tag : ℕ → Word w) : List (ℕ × Word w) :=
  (List.range n).map fun i => ((s + 1) * i, tag i)

theorem tagPairs_nodup {w : ℕ} (s n : ℕ) (tag : ℕ → Word w) :
    (tagPairs s n tag).Pairwise fun p q => p.1 ≠ q.1 := by
  unfold tagPairs
  rw [List.pairwise_map]
  refine (List.pairwise_lt_range).imp ?_
  intro a b hab
  have : (s + 1) * a < (s + 1) * b := Nat.mul_lt_mul_of_pos_left hab (by omega)
  simp only; omega

/-- The tagged array: record `i` becomes `(tag i, x i)`. -/
def tagged {w s n : ℕ} (x : Fin n → Rec w s) (tag : ℕ → Word w) : Fin n → Rec w (s + 1) :=
  fun i => Fin.cons (tag i) (x i)

/-- Expansion followed by tagging. -/
abbrev expandC (w s n : ℕ) (tag : ℕ → Word w) : Circuit (Word w) :=
  copyC (expandPairs s n) ++ setC (tagPairs s n tag)

theorem expandC_cost (w s n : ℕ) (tag : ℕ → Word w) :
    (expandC w s n tag).cost = 2 * (s * n) + n := by
  rw [expandC, cost_append, copyC_cost, setC_cost, expandPairs_length]
  simp [tagPairs]

theorem expandC_arity (w s n : ℕ) (tag : ℕ → Word w) : (expandC w s n tag).MaxArity 2 :=
  maxArity_append (copyC_arity _) (maxArity_mono (setC_arity _) (by norm_num))

theorem expandC_det (w s n : ℕ) (tag : ℕ → Word w) : (expandC w s n tag).Deterministic := by
  intro g hg
  rcases List.mem_append.1 hg with h | h
  exacts [copyC_det _ g h, setC_det _ g h]

theorem run_expandC {w s n : ℕ} (hs : 0 < s) (tag : ℕ → Word w) (x : Fin n → Rec w s)
    (t : (expandC w s n tag).Tape) :
    Circuit.run (expandC w s n tag) t (loadRecs x) = loadRecs (tagged x tag) := by
  unfold expandC
  rw [run_append]
  set t1 := (tapeAppend (copyC (expandPairs s n)) (setC (tagPairs s n tag)) t).1
  set t2 := (tapeAppend (copyC (expandPairs s n)) (setC (tagPairs s n tag)) t).2
  set M1 := Circuit.run (copyC (expandPairs s n) : Circuit (Word w)) t1 (loadRecs x)
  funext a
  by_cases hlt : a < (s + 1) * n
  · obtain ⟨i, j, hj, rfl⟩ : ∃ i j, j < s + 1 ∧ a = (s + 1) * i + j :=
      ⟨a / (s + 1), a % (s + 1), Nat.mod_lt _ (by omega), (Nat.div_add_mod a (s + 1)).symm⟩
    have hi : i < n := by
      by_contra h
      have : (s + 1) * n ≤ (s + 1) * i := Nat.mul_le_mul_left _ (by omega)
      omega
    rcases j with _ | j'
    · -- tag cell
      have hmem : ((s + 1) * i, tag i) ∈ tagPairs s n tag := by
        simp only [tagPairs, List.mem_map, List.mem_range]; exact ⟨i, hi, rfl⟩
      have h1 := run_setC_mem _ (tagPairs_nodup s n tag) t2
        (Circuit.run (copyC (expandPairs s n) : Circuit (Word w)) t1 (loadRecs x)) _ hmem
      have h2 : loadRecs (tagged x tag) ((s + 1) * i) = tag i := by
        have := loadRecs_apply (tagged x tag) ⟨i, hi⟩ ⟨0, by omega⟩
        simpa [tagged] using this
      simp only [add_zero]
      rw [h2]
      exact h1
    · -- data cell: destination of source `s * i + j'`
      have hj' : j' < s := by omega
      have hnot : ∀ p ∈ tagPairs s n tag, p.1 ≠ (s + 1) * i + (j' + 1) := by
        intro p hp
        simp only [tagPairs, List.mem_map, List.mem_range] at hp
        obtain ⟨i', _, rfl⟩ := hp
        have h1 := (divmod (d := s + 1) (q := i') (r := 0) (by omega)).2
        have h2 := (divmod (d := s + 1) (q := i) (r := j' + 1) (by omega)).2
        intro h
        simp only at h
        rw [add_zero, h] at h1
        omega
      rw [run_setC_other _ t2 _ _ hnot]
      have hb : s * i + j' < s * n := mul_lt_of hi hj'
      have hbs : (s * i + j') / s = i := (divmod (d := s) (q := i) (r := j') hj').1
      have hmem : (⟨(s * i + j', s * i + j' + (s * i + j') / s + 1),
          by show s * i + j' ≠ s * i + j' + (s * i + j') / s + 1; generalize (s * i + j') / s = q; omega⟩ : CP)
            ∈ expandPairs s n := by
        simp only [expandPairs, List.mem_map, List.mem_reverse, List.mem_range]
        exact ⟨s * i + j', hb, rfl⟩
      have h1 := run_copyC_dst _ (expandPairs_safe s n) t1 (loadRecs x) _ hmem
      simp only at h1
      rw [hbs] at h1
      rw [show (s + 1) * i + (j' + 1) = s * i + j' + i + 1 by ring]
      refine Eq.trans h1 ?_
      have h2 := loadRecs_apply x ⟨i, hi⟩ ⟨j', hj'⟩
      have h3 := loadRecs_apply (tagged x tag) ⟨i, hi⟩ ⟨j' + 1, hj⟩
      simp only at h2 h3
      rw [h2, show s * i + j' + i + 1 = (s + 1) * i + (j' + 1) by ring, h3]
      simp only [tagged]
      rw [show (⟨j' + 1, hj⟩ : Fin (s + 1)) = Fin.succ ⟨j', hj'⟩ from rfl, Fin.cons_succ]
  · -- beyond the array
    have hz : loadRecs (tagged x tag) a = Word.zero w := loadRecs_high _ _ (by omega)
    rw [hz]
    have hnot : ∀ p ∈ tagPairs s n tag, p.1 ≠ a := by
      intro p hp
      simp only [tagPairs, List.mem_map, List.mem_range] at hp
      obtain ⟨i', hi', rfl⟩ := hp
      have : (s + 1) * (i' + 1) ≤ (s + 1) * n := Nat.mul_le_mul_left _ hi'
      simp only; rw [Nat.mul_add] at this; omega
    rw [run_setC_other _ t2 M1 a hnot]
    have hnot2 : ∀ p ∈ expandPairs s n, p.1.2 ≠ a := by
      intro p hp
      simp only [expandPairs, List.mem_map, List.mem_reverse, List.mem_range] at hp
      obtain ⟨b, hb, rfl⟩ := hp
      simp only
      have hbs : b / s < n := by
        rw [Nat.div_lt_iff_lt_mul hs]; rw [Nat.mul_comm]; exact hb
      have : b % s < s := Nat.mod_lt _ hs
      have e := Nat.div_add_mod b s
      have : (s + 1) * (b / s + 1) ≤ (s + 1) * n := Nat.mul_le_mul_left _ hbs
      intro h
      rw [Nat.mul_add] at this
      have e2 : (s + 1) * (b / s) = s * (b / s) + b / s := by ring
      omega
    show Circuit.run (copyC (expandPairs s n) : Circuit (Word w)) t1 (loadRecs x) a = _
    rw [run_copyC_other _ t1 _ a hnot2]
    exact loadRecs_high _ _ (by nlinarith)

/-- Compression: drop word `0` of every `(s+1)`-word record. -/
abbrev compressC (w s n : ℕ) : Circuit (Word w) := copyC (compressPairs s n)

theorem compressC_cost (w s n : ℕ) : (compressC w s n).cost = 2 * (s * n) := by
  rw [compressC, copyC_cost, compressPairs_length]

theorem readRecs_compressC {w s n : ℕ} (hs : 0 < s) (t : (compressC w s n).Tape)
    (M : ℕ → Word w) :
    readRecs w s n 0 (Circuit.run (compressC w s n) t M) =
      fun i j => readRecs w (s + 1) n 0 M i j.succ := by
  funext i j
  unfold readRecs
  set a := s * i + j
  have ha : a < s * n := mul_lt_of i.2 j.2
  have has : a / s = i := (divmod (d := s) (q := i) (r := j) j.2).1
  have hmem : (⟨(a + a / s + 1, a), by show a + a / s + 1 ≠ a; generalize a / s = q; omega⟩ : CP) ∈ compressPairs s n := by
    simp only [compressPairs, List.mem_map, List.mem_range]
    exact ⟨a, ha, rfl⟩
  have := run_copyC_dst _ (compressPairs_safe s n) t M _ hmem
  simp only at this
  rw [zero_add, this, has, zero_add, Fin.val_succ]
  congr 1
  simp only [a]; ring

end OptShuffleAux

-- ===== inlined: Inter.lean =====
/-! Claim 6.3 (Intersperse) from the distribution statement. -/

namespace OptShuffleAux

open OblivCircuit OptCompact Finset

theorem card_rdA (w s n : ℕ) (mark : Word w → Bool) (hs : 0 < s) (r : ℕ)
    (B : Fin n → Bool) (hB : cnt B = r) :
    (univ.filter fun u : (rdPre w s n mark hs).Tape => rdA w s n mark hs u r = B).card =
      Fintype.card (rdC1 w s n mark hs).Tape *
        (r.factorial * (n - r).factorial * Fintype.card (rdC3 w s n).Tape) := by
  classical
  unfold rdA rdProj
  rw [card_filter_equiv_snd (tapeAppend (rdC1 w s n mark hs) (rdC2 w s n ++ rdC3 w s n))
    (fun v => samp w (s * n + n) (s * n) n 0 _ (tapeAppend (rdC2 w s n) (rdC3 w s n) v).1 r = B)]
  rw [card_filter_equiv_fst (tapeAppend (rdC2 w s n) (rdC3 w s n))
    (fun z => samp w (s * n + n) (s * n) n 0 _ z r = B)]
  rw [card_samp _ _ _ _ _ _ r B hB]

/-- The tag of record `i`: `1` in the first block, `0` in the second. -/
def itag (w n₀ : ℕ) (i : ℕ) : Word w := if i < n₀ then wnat w 1 else Word.zero w

/-- The mark used for distribution: the tag word is nonzero. -/
def imark (w : ℕ) (h : Word w) : Bool := decide (h.val ≠ 0)

theorem itag_mark {w n₀ : ℕ} (hw : 1 < 2 ^ w) (i : ℕ) :
    imark w (itag w n₀ i) = decide (i < n₀) := by
  unfold imark itag
  split_ifs with h
  · simp [h, wnat_val hw]
  · simp [h, Word.zero]

theorem intersperse_of_dist (hdist : DistStmt) (w s n₀ n₁ : ℕ) (hs : 0 < s)
    (hn : n₀ + n₁ < 2 ^ w) :
    ∃ c : Circuit (Word w), c.MaxArity 8 ∧ c.MaxSample (2 ^ w) ∧
      c.cost ≤ 2 ^ 1002 * s * (n₀ + n₁) ∧
      ∀ (x y : Fin (n₀ + n₁) → Rec w s),
        uprob (fun ω : Equiv.Perm (Fin n₀) × Equiv.Perm (Fin n₁) × c.Tape =>
            OptShuffle.output c ω.2.2 (x ∘ OptShuffle.blockPerm ω.1 ω.2.1) = y) =
          uprob (fun π : Equiv.Perm (Fin (n₀ + n₁)) => x ∘ π = y) := by
  set n := n₀ + n₁ with hndef
  rcases Nat.eq_zero_or_pos n with hn0 | hn0
  · refine ⟨[], fun g hg => by simp at hg, fun g hg => by simp at hg, by simp [cost_nil], ?_⟩
    intro x y
    have hxy : ∀ f : Fin (n₀ + n₁) → Rec w s, f = y := fun f => funext fun i => by
      have := i.2; omega
    rw [uprob_true _ (fun _ => hxy _), uprob_true _ (fun _ => hxy _)]
  have hw : 1 < 2 ^ w := by omega
  have hs1 : 0 < s + 1 := by omega
  obtain ⟨cd, hdet, har, hcost, σ, hσ⟩ := hdist w (s + 1) n hs1 (imark w) hn
  let c : Circuit (Word w) := expandC w s n (itag w n₀) ++
    (rdPre w (s + 1) n (imark w) hs1 ++ (cd ++ compressC w s n))
  refine ⟨c, ?_, ?_, ?_, ?_⟩
  · exact maxArity_append (maxArity_mono (expandC_arity _ _ _ _) (by norm_num))
      (maxArity_append (rdPre_arity _ _ _ _ _)
        (maxArity_append har (maxArity_mono (copyC_arity _) (by norm_num))))
  · exact maxSample_append (maxSample_of_det Nat.one_le_two_pow (expandC_det _ _ _ _))
      (maxSample_append (rdPre_sample _ _ _ _ _ hn)
        (maxSample_append (maxSample_of_det Nat.one_le_two_pow hdet)
          (maxSample_of_det Nat.one_le_two_pow (copyC_det _))))
  · show Circuit.cost (expandC w s n (itag w n₀) ++
      (rdPre w (s + 1) n (imark w) hs1 ++ (cd ++ compressC w s n))) ≤ _
    rw [cost_append (expandC w s n (itag w n₀)), expandC_cost,
      cost_append (rdPre w (s + 1) n (imark w) hs1), rdPre_cost, cost_append cd, compressC_cost]
    have h2 : (2 : ℕ) ^ 1002 = 4 * 2 ^ 1000 := by
      rw [show 1002 = 2 + 1000 from rfl, pow_add]; norm_num
    have hK : 8 ≤ (2 : ℕ) ^ 1000 :=
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ 1000 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
    have hsn : n ≤ s * n := Nat.le_mul_of_pos_left n hs
    rw [← hndef, h2]
    generalize (2 : ℕ) ^ 1000 = K at *
    have h3 : 8 * (s * n) ≤ K * (s * n) := Nat.mul_le_mul_right _ hK
    have h4 : K * (s + 1) * n ≤ 2 * (K * (s * n)) := by
      have : K * n ≤ K * (s * n) := Nat.mul_le_mul_left _ hsn
      nlinarith
    nlinarith
  -- the probability statement
  intro x y
  set m := firstBlock n₀ n₁ with hm
  let T := c.Tape
  -- marks of a tagged array
  have hmarks : ∀ x' : Fin n → Rec w s,
      (fun i => imark w (header hs1 (tagged x' (itag w n₀) i))) = m := by
    intro x'; funext i
    simp only [header, tagged, Fin.cons_zero]
    show imark w (itag w n₀ i) = _
    rw [itag_mark hw]; rfl
  have hcm : cnt m = n₀ := by
    unfold cnt
    simp only [m, firstBlock, decide_eq_true_eq]
    exact card_fin_lt _ _ (by omega)
  have hn₀ : n₀ ≤ n := by omega
  let A : T → Fin n → Bool := fun t =>
    rdA w (s + 1) n (imark w) hs1
      ((tapeAppend (rdPre w (s + 1) n (imark w) hs1) (cd ++ compressC w s n)
        ((tapeAppend (expandC w s n (itag w n₀))
          (rdPre w (s + 1) n (imark w) hs1 ++ (cd ++ compressC w s n)) t).2)).1) n₀
  have hcntA : ∀ t, cnt (A t) = n₀ := fun t => cnt_samp _ _ _ _ _ _ _ _ hn₀
  have hcount : ∀ (x' : Fin n → Rec w s) (t : T),
      countMarked (fun r => imark w (header hs1 r)) (tagged x' (itag w n₀)) =
        (univ.filter fun i => A t i = true).card := by
    intro x' t
    show cnt _ = cnt _
    rw [hmarks, hcm, hcntA]
  have hout : ∀ (x' : Fin n → Rec w s) (t : T),
      OptShuffle.output c t x' = x' ∘ σ m (A t) := by
    intro x' t
    unfold OptShuffle.output
    show readRecs w s n 0 (Circuit.run (expandC w s n (itag w n₀) ++
      (rdPre w (s + 1) n (imark w) hs1 ++ (cd ++ compressC w s n))) t (loadRecs x')) = _
    rw [run_append (expandC w s n (itag w n₀)), run_expandC hs,
      run_append (rdPre w (s + 1) n (imark w) hs1), run_rdPre w (s + 1) n (imark w) hs1 hn,
      run_append cd, readRecs_compressC hs]
    rw [hmarks, hcm]
    have key : ∀ t3, readRecs w (s + 1) n 0 (cd.run t3 (loadRecsBits (tagged x' (itag w n₀)) (A t)))
        = tagged x' (itag w n₀) ∘ σ m (A t) := fun t3 => by
      have := (hσ _ (A t) (hcount x' t) t3).1; rwa [hmarks] at this
    rw [key]
    funext i j
    simp only [Function.comp, tagged, Fin.cons_succ]
  have hσ' : ∀ t, m ∘ σ m (A t) = A t := by
    intro t
    obtain ⟨t0⟩ := (inferInstance : Nonempty cd.Tape)
    have h := hσ (tagged x (itag w n₀)) (A t) (hcount x t) t0
    have h2 := h.2.2
    rw [h.1, hmarks] at h2
    funext i
    have h3 := h2 i
    simp only [Function.comp] at h3 ⊢
    rw [← h3]
    exact (congrFun (hmarks x) _).symm
  classical
  set K := Fintype.card (expandC w s n (itag w n₀)).Tape *
      ((Fintype.card (rdC1 w (s + 1) n (imark w) hs1).Tape *
        (n₀.factorial * (n - n₀).factorial * Fintype.card (rdC3 w (s + 1) n).Tape)) *
          Fintype.card (cd ++ compressC w s n).Tape) with hK
  have hK0 : 0 < K := by
    rw [hK]
    have := Nat.factorial_pos n₀
    have := Nat.factorial_pos (n - n₀)
    have : 0 < Fintype.card (expandC w s n (itag w n₀)).Tape := Fintype.card_pos
    have : 0 < Fintype.card (rdC1 w (s + 1) n (imark w) hs1).Tape := Fintype.card_pos
    have : 0 < Fintype.card (rdC3 w (s + 1) n).Tape := Fintype.card_pos
    have : 0 < Fintype.card (cd ++ compressC w s n).Tape := Fintype.card_pos
    positivity
  have hA : ∀ B, cnt B = cnt m → (univ.filter fun t => A t = B).card = K := by
    intro B hB
    rw [hcm] at hB
    rw [card_filter_equiv_snd (tapeAppend (expandC w s n (itag w n₀))
      (rdPre w (s + 1) n (imark w) hs1 ++ (cd ++ compressC w s n)))
      (fun v => rdA w (s + 1) n (imark w) hs1
        ((tapeAppend (rdPre w (s + 1) n (imark w) hs1) (cd ++ compressC w s n) v).1) n₀ = B)]
    rw [card_filter_equiv_fst (tapeAppend (rdPre w (s + 1) n (imark w) hs1)
      (cd ++ compressC w s n)) (fun u => rdA w (s + 1) n (imark w) hs1 u n₀ = B)]
    rw [card_rdA _ _ _ _ _ _ B hB]
  have step : uprob (fun ω : Equiv.Perm (Fin n₀) × Equiv.Perm (Fin n₁) × T =>
      OptShuffle.output c ω.2.2 (x ∘ OptShuffle.blockPerm ω.1 ω.2.1) = y) =
      uprob (fun q : (Equiv.Perm (Fin n₀) × Equiv.Perm (Fin n₁)) × T =>
        x ∘ ⇑(bP q.1 * σ m (A q.2)) = y) := by
    calc _ = uprob (fun ω : Equiv.Perm (Fin n₀) × Equiv.Perm (Fin n₁) × T =>
          x ∘ ⇑(bP (ω.1, ω.2.1) * σ m (A ω.2.2)) = y) := by
          congr 1; funext ω
          rw [hout, Equiv.Perm.coe_mul]
          rfl
      _ = _ := (uprob_equiv (Equiv.prodAssoc _ _ _) _).symm
  change uprob (fun ω : Equiv.Perm (Fin n₀) × Equiv.Perm (Fin n₁) × T =>
      OptShuffle.output c ω.2.2 (x ∘ OptShuffle.blockPerm ω.1 ω.2.1) = y) = _
  rw [step]
  exact uprob_comp_of_fiber _ K hK0
    (fiber_card m bP bP_inj bP_pres bP_surj A (fun B => σ m B) hσ' K hA) x y


end OptShuffleAux

open OblivCircuit OptShuffle

theorem solution (w s n₀ n₁ : ℕ) (hs : 0 < s) (hn : n₀ + n₁ < 2 ^ w) :
    ∃ c : Circuit (Word w), c.MaxArity 8 ∧ c.MaxSample (2 ^ w) ∧
      c.cost ≤ 2 ^ 1002 * s * (n₀ + n₁) ∧
      ∀ (x y : Fin (n₀ + n₁) → Rec w s),
        uprob (fun ω : Equiv.Perm (Fin n₀) × Equiv.Perm (Fin n₁) × c.Tape =>
            output c ω.2.2 (x ∘ blockPerm ω.1 ω.2.1) = y) =
          uprob (fun π : Equiv.Perm (Fin (n₀ + n₁)) => x ∘ π = y) :=
  OptShuffleAux.intersperse_of_dist OptCompact.distribution w s n₀ n₁ hs hn
