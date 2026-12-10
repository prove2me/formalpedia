-- Prove2me | solution 1 for OptShuffle.intersperse_multi
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-09T22:00:01.748112+00:00
-- url     : https://prove2.me/submissions/bce6cfdf-1ad4-47b9-abf8-1cb2fd809412

-- REQUIRES published Thm_OptCompact_distribution
-- (Theorems.Thm_OptCompact_distribution must be a published, proved theorem; this sketch
-- proves OptShuffle.intersperse_multi from OptCompact.distribution with all other helpers inlined.)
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

-- ===== inlined: Shift.lean =====
/-! Address shifting (relocation) and frame lemmas. -/

namespace OptShuffleAux

open OblivCircuit Finset

variable {W : Type}

/-- The gate `g` with every address increased by `d`. -/
def shiftGate (g : Gate W) (d : ℕ) : Gate W where
  k := g.k
  addr := fun i => g.addr i + d
  addr_inj := fun i j h => g.addr_inj (by simpa using h)
  m := g.m
  m_pos := g.m_pos
  f := g.f

/-- The circuit `c` relocated by `d`. -/
def shiftC (c : Circuit W) (d : ℕ) : Circuit W := c.map fun g => shiftGate g d

/-- Tapes of a relocated circuit. -/
def tapeShift (d : ℕ) : (c : Circuit W) → Circuit.Tape (shiftC c d) ≃ c.Tape
  | [] => Equiv.refl _
  | g :: c => (Equiv.refl (Fin g.m)).prodCongr (tapeShift d c)

theorem shiftC_cost (c : Circuit W) (d : ℕ) : (shiftC c d).cost = c.cost := by
  simp [shiftC, Circuit.cost, Function.comp_def, shiftGate]

theorem shiftC_arity {c : Circuit W} {K : ℕ} (h : c.MaxArity K) (d : ℕ) :
    (shiftC c d).MaxArity K := by
  intro g hg
  simp only [shiftC, List.mem_map] at hg
  obtain ⟨g', hg', rfl⟩ := hg
  exact h g' hg'

theorem shiftC_sample {c : Circuit W} {M : ℕ} (h : c.MaxSample M) (d : ℕ) :
    (shiftC c d).MaxSample M := by
  intro g hg
  simp only [shiftC, List.mem_map] at hg
  obtain ⟨g', hg', rfl⟩ := hg
  exact h g' hg'

theorem shiftC_det {c : Circuit W} (h : c.Deterministic) (d : ℕ) :
    (shiftC c d).Deterministic := by
  intro g hg
  simp only [shiftC, List.mem_map] at hg
  obtain ⟨g', hg', rfl⟩ := hg
  exact h g' hg'

theorem shiftGate_apply_low (g : Gate W) (d : ℕ) (mem : ℕ → W) (ρ : Fin (shiftGate g d).m)
    (a : ℕ) (ha : a < d) : (shiftGate g d).apply mem ρ a = mem a := by
  apply Gate.apply_of_not_mem
  intro i; simp only [shiftGate]; omega

theorem shiftGate_apply_high (g : Gate W) (d : ℕ) (mem : ℕ → W) (ρ : Fin (shiftGate g d).m)
    (b : ℕ) : (shiftGate g d).apply mem ρ (b + d) = g.apply (fun b => mem (b + d)) ρ b := by
  by_cases h : ∃ i, g.addr i = b
  · obtain ⟨i, rfl⟩ := h
    have e1 := Gate.apply_addr (shiftGate g d) mem ρ i
    have e2 := Gate.apply_addr g (fun b => mem (b + d)) ρ i
    exact e1.trans e2.symm
  · rw [Gate.apply_of_not_mem g _ ρ b (fun i hi => h ⟨i, hi⟩)]
    apply Gate.apply_of_not_mem
    intro i hi
    exact h ⟨i, by simpa [shiftGate] using hi⟩

theorem run_shiftC_low (d : ℕ) : ∀ (c : Circuit W) (t : (shiftC c d).Tape) (mem : ℕ → W)
    (a : ℕ), a < d → Circuit.run (shiftC c d) t mem a = mem a
  | [], _, _, _, _ => rfl
  | g :: c, t, mem, a, ha => by
      obtain ⟨ρ, t⟩ := t
      show Circuit.run (shiftC c d) t ((shiftGate g d).apply mem ρ) a = _
      rw [run_shiftC_low d c t _ a ha, shiftGate_apply_low g d mem ρ a ha]

theorem run_shiftC_high (d : ℕ) : ∀ (c : Circuit W) (t : (shiftC c d).Tape) (mem : ℕ → W),
    (fun b => Circuit.run (shiftC c d) t mem (b + d)) =
      Circuit.run c (tapeShift d c t) (fun b => mem (b + d))
  | [], _, _ => rfl
  | g :: c, t, mem => by
      obtain ⟨ρ, t⟩ := t
      show (fun b => Circuit.run (shiftC c d) t ((shiftGate g d).apply mem ρ) (b + d)) =
        Circuit.run c (tapeShift d c t) (g.apply (fun b => mem (b + d)) ρ)
      rw [run_shiftC_high d c t]
      congr 1
      funext b
      exact shiftGate_apply_high g d mem ρ b

/-- An upper bound on every address a circuit touches. -/
def bnd (c : Circuit W) : ℕ := (c.map fun g => ∑ i, (g.addr i + 1)).sum

theorem run_frame : ∀ (c : Circuit W) (t : c.Tape) (mem : ℕ → W) (a : ℕ), bnd c ≤ a →
    Circuit.run c t mem a = mem a
  | [], _, _, _, _ => rfl
  | g :: c, t, mem, a, ha => by
      obtain ⟨ρ, t⟩ := t
      show Circuit.run c t (g.apply mem ρ) a = _
      have hb : bnd (g :: c) = (∑ i, (g.addr i + 1)) + bnd c := by simp [bnd]
      rw [run_frame c t _ a (by omega)]
      apply Gate.apply_of_not_mem
      intro i hi
      have : g.addr i + 1 ≤ ∑ j, (g.addr j + 1) :=
        Finset.single_le_sum (f := fun j => g.addr j + 1) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i)
      omega

theorem run_shiftC_frame (d : ℕ) (c : Circuit W) (t : (shiftC c d).Tape) (mem : ℕ → W)
    (a : ℕ) (ha : d + bnd c ≤ a) : Circuit.run (shiftC c d) t mem a = mem a := by
  have := congrFun (run_shiftC_high d c t mem) (a - d)
  rw [show a - d + d = a by omega] at this
  rw [this, run_frame c _ _ _ (by omega), show a - d + d = a by omega]

end OptShuffleAux

-- ===== inlined: ORPLib.lean =====
/-! Tools for the recursive perfect ORP: block copies, deterministic tapes, substitution of
independent components with equal laws. -/

namespace OptShuffleAux

open OblivCircuit Finset

/-! ## Block copies -/

/-- Copy cells `S, …, S+L-1` to `T, …, T+L-1` (`S < T`). -/
def copyBlock (S T L : ℕ) (h : S < T) : List CP :=
  (List.range L).map fun a => ⟨(S + a, T + a), by show S + a ≠ T + a; omega⟩

theorem copyBlock_safe (S T L : ℕ) (h : S < T) (hL : S + L ≤ T) : Safe (copyBlock S T L h) := by
  unfold Safe copyBlock
  rw [List.pairwise_map]
  have : (List.range L).Pairwise fun a b => a < b ∧ b < L := by
    have h1 := List.pairwise_lt_range (n := L)
    have h2 : ∀ b ∈ List.range L, b < L := fun b hb => List.mem_range.1 hb
    rw [List.pairwise_iff_get] at h1 ⊢
    intro i j hij
    exact ⟨h1 i j hij, h2 _ (List.get_mem _ _)⟩
  refine this.imp ?_
  rintro a b ⟨hab, hb⟩
  show T + a ≠ T + b ∧ T + a ≠ S + b
  omega

theorem copyBlock_length (S T L : ℕ) (h : S < T) : (copyBlock S T L h).length = L := by
  simp [copyBlock]

theorem run_copyBlock {W : Type} (S T L : ℕ) (h : S < T) (hL : S + L ≤ T)
    (t : (copyC (copyBlock S T L h) : Circuit W).Tape) (mem : ℕ → W) (a : ℕ) :
    Circuit.run (copyC (copyBlock S T L h)) t mem a =
      if T ≤ a ∧ a < T + L then mem (a - T + S) else mem a := by
  split_ifs with ha
  · have hmem : (⟨(S + (a - T), T + (a - T)), by show S + (a - T) ≠ T + (a - T); omega⟩ : CP) ∈
        copyBlock S T L h := by
      simp only [copyBlock, List.mem_map, List.mem_range]
      exact ⟨a - T, by omega, rfl⟩
    have := run_copyC_dst _ (copyBlock_safe S T L h hL) t mem _ hmem
    simp only at this
    rw [show T + (a - T) = a by omega] at this
    rw [this, Nat.add_comm]
  · apply run_copyC_other
    intro p hp
    simp only [copyBlock, List.mem_map, List.mem_range] at hp
    obtain ⟨b, hb, rfl⟩ := hp
    show T + b ≠ a
    omega

/-! ## Deterministic tapes -/

/-- The tape of a deterministic circuit has exactly one element. -/
def uniqueTape {W : Type} : (c : Circuit W) → c.Deterministic → Unique c.Tape
  | [], _ => inferInstanceAs (Unique PUnit)
  | g :: c, h => by
      haveI := uniqueTape c (fun g' hg' => h g' (List.mem_cons_of_mem _ hg'))
      have hg : g.m = 1 := h g List.mem_cons_self
      haveI : Unique (Fin g.m) :=
        ⟨⟨⟨0, g.m_pos⟩⟩, fun a => Fin.ext (by have := a.2; simp; omega)⟩
      exact (⟨⟨(default, default)⟩, fun p => Prod.ext (Unique.eq_default _) (Unique.eq_default _)⟩ :
        Unique (Fin g.m × Circuit.Tape c))

/-- Tape of `a ++ b` with `a` deterministic. -/
def tapeDropDet {W : Type} (a b : Circuit W) (h : a.Deterministic) :
    Circuit.Tape (a ++ b) ≃ b.Tape :=
  haveI := uniqueTape a h
  (tapeAppend a b).trans (Equiv.uniqueProd b.Tape a.Tape)

theorem tapeDropDet_apply {W : Type} (a b : Circuit W) (h : a.Deterministic)
    (t : Circuit.Tape (a ++ b)) : tapeDropDet a b h t = (tapeAppend a b t).2 := rfl

/-! ## Probability: substituting a component by one with the same law -/

theorem uprob_prod_fiber {T R Z : Type*} [Fintype T] [Fintype R] [Fintype Z] [DecidableEq Z]
    (f : T → Z) (E : Z → R → Prop) :
    uprob (fun q : T × R => E (f q.1) q.2) =
      ∑ z, uprob (fun t => f t = z) * uprob (fun r => E z r) := by
  classical
  simp only [uprob_eq]
  rw [card_eq_sum_card_fiberwise (f := fun q : T × R => f q.1) (t := univ) (by simp)]
  rw [Nat.cast_sum, Finset.sum_div]
  refine sum_congr rfl fun z _ => ?_
  have : ((univ.filter fun q : T × R => E (f q.1) q.2).filter fun q => f q.1 = z) =
      (univ.filter fun t => f t = z) ×ˢ (univ.filter fun r => E z r) := by
    ext q; simp only [mem_filter, mem_univ, true_and, mem_product]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h2, h2 ▸ h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1 ▸ h2, h1⟩
  rw [this, card_product, Fintype.card_prod]
  push_cast
  rw [mul_div_mul_comm]

theorem uprob_subst {T P R Z : Type*} [Fintype T] [Fintype P] [Fintype R] [Fintype Z]
    [DecidableEq Z] (f : T → Z) (g : P → Z)
    (hfg : ∀ z, uprob (fun t => f t = z) = uprob (fun p => g p = z)) (E : Z → R → Prop) :
    uprob (fun q : T × R => E (f q.1) q.2) = uprob (fun q : P × R => E (g q.1) q.2) := by
  rw [uprob_prod_fiber, uprob_prod_fiber]
  exact sum_congr rfl fun z _ => by rw [hfg]

theorem prob_eq_uprob {W : Type} (c : Circuit W) (E : c.Tape → Prop) : c.prob E = uprob E := rfl

/-! ## Arrays -/

theorem readRecs_loadRecs {w s n : ℕ} (x : Fin n → Rec w s) : readRecs w s n 0 (loadRecs x) = x := by
  funext i j
  unfold readRecs
  rw [zero_add]
  exact loadRecs_apply x i j

theorem append_comp_blockPerm {α : Type*} {n₀ n₁ : ℕ} (x₀ : Fin n₀ → α) (x₁ : Fin n₁ → α)
    (π₀ : Equiv.Perm (Fin n₀)) (π₁ : Equiv.Perm (Fin n₁)) :
    Fin.append (x₀ ∘ π₀) (x₁ ∘ π₁) = Fin.append x₀ x₁ ∘ OptShuffle.blockPerm π₀ π₁ := by
  funext k
  refine Fin.addCases (fun i => ?_) (fun j => ?_) k
  · simp [blockPerm_castAdd]
  · simp [blockPerm_natAdd]

end OptShuffleAux

-- ===== inlined: ORPStep.lean =====
/-! One divide-and-conquer step of the perfect ORP (Algorithm 6.8), with relocation. -/

namespace OptShuffleAux

open OblivCircuit Finset

/-- A circuit with output base `o` that shuffles every input uniformly. -/
def IsORP (w s n : ℕ) (c : Circuit (Word w)) (o : ℕ) : Prop :=
  ∀ x y : Fin n → Rec w s,
    uprob (fun t : c.Tape => readRecs w s n o (c.run t (loadRecs x)) = y) =
      uprob (fun π : Equiv.Perm (Fin n) => x ∘ π = y)

/-- The conclusion of Claim 6.3 for a given circuit. -/
def IsInter (w s n₀ n₁ : ℕ) (c : Circuit (Word w)) : Prop :=
  ∀ x y : Fin (n₀ + n₁) → Rec w s,
    uprob (fun ω : Equiv.Perm (Fin n₀) × Equiv.Perm (Fin n₁) × c.Tape =>
        OptShuffle.output c ω.2.2 (x ∘ OptShuffle.blockPerm ω.1 ω.2.1) = y) =
      uprob (fun π : Equiv.Perm (Fin (n₀ + n₁)) => x ∘ π = y)

theorem loadRecs_of_lt {w s n : ℕ} (x : Fin n → Rec w s) (b : ℕ) (hb : b < s * n) :
    ∃ (h1 : b / s < n) (h2 : b % s < s), loadRecs x b = x ⟨b / s, h1⟩ ⟨b % s, h2⟩ := by
  have hs : 0 < s := by
    rcases Nat.eq_zero_or_pos s with h | h
    · subst h; simp at hb
    · exact h
  refine ⟨(Nat.div_lt_iff_lt_mul hs).2 (by rw [Nat.mul_comm]; exact hb), Nat.mod_lt _ hs, ?_⟩
  unfold loadRecs
  rw [dif_pos hb]

theorem loadRecs_append_left {w s n₁ n₂ : ℕ} (z₁ : Fin n₁ → Rec w s) (z₂ : Fin n₂ → Rec w s)
    (b : ℕ) (hb : b < s * n₁) : loadRecs (Fin.append z₁ z₂) b = loadRecs z₁ b := by
  have hb' : b < s * (n₁ + n₂) := by rw [Nat.mul_add]; omega
  obtain ⟨h1, h2, e1⟩ := loadRecs_of_lt (Fin.append z₁ z₂) b hb'
  obtain ⟨h1', h2', e2⟩ := loadRecs_of_lt z₁ b hb
  rw [e1, e2]
  rw [show (⟨b / s, h1⟩ : Fin (n₁ + n₂)) = Fin.castAdd n₂ ⟨b / s, h1'⟩ from rfl, Fin.append_left]

theorem loadRecs_append_right {w s n₁ n₂ : ℕ} (z₁ : Fin n₁ → Rec w s) (z₂ : Fin n₂ → Rec w s)
    (b : ℕ) (hb : b < s * n₂) :
    loadRecs (Fin.append z₁ z₂) (s * n₁ + b) = loadRecs z₂ b := by
  have hs : 0 < s := by
    rcases Nat.eq_zero_or_pos s with h | h
    · subst h; simp at hb
    · exact h
  have hb' : s * n₁ + b < s * (n₁ + n₂) := by rw [Nat.mul_add]; omega
  obtain ⟨h1, h2, e1⟩ := loadRecs_of_lt (Fin.append z₁ z₂) _ hb'
  obtain ⟨h1', h2', e2⟩ := loadRecs_of_lt z₂ b hb
  rw [e1, e2]
  have hd : (s * n₁ + b) / s = n₁ + b / s := Nat.mul_add_div hs _ _
  have hm : (s * n₁ + b) % s = b % s := Nat.mul_add_mod _ _ _
  have : (⟨(s * n₁ + b) / s, h1⟩ : Fin (n₁ + n₂)) = Fin.natAdd n₁ ⟨b / s, h1'⟩ :=
    Fin.ext (by simp [hd])
  rw [this, Fin.append_right]
  congr 1
  exact Fin.ext hm

theorem loadRecs_append_high {w s n₁ n₂ : ℕ} (z₁ : Fin n₁ → Rec w s) (z₂ : Fin n₂ → Rec w s)
    (b : ℕ) (hb : s * (n₁ + n₂) ≤ b) : loadRecs (Fin.append z₁ z₂) b = Word.zero w :=
  loadRecs_high _ _ hb

/-- `((a, (b, c))) ↦ (b, (a, c))`. -/
def lcomm (α β γ : Type*) : α × (β × γ) ≃ β × (α × γ) where
  toFun q := (q.2.1, (q.1, q.2.2))
  invFun q := (q.2.1, (q.1, q.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

section Step

variable {w s n₁ n₂ : ℕ} (c₁ c₂ ci : Circuit (Word w)) (o₁ o₂ : ℕ)

/-- Region bases. -/
def D1 (s n₁ n₂ : ℕ) : ℕ := s * (n₁ + n₂) + 1
def D2 (s n₁ n₂ : ℕ) (c₁ : Circuit (Word w)) (o₁ : ℕ) : ℕ :=
  D1 s n₁ n₂ + (bnd c₁ + o₁ + s * n₁ + 1)
def D3 (s n₁ n₂ : ℕ) (c₁ c₂ : Circuit (Word w)) (o₁ o₂ : ℕ) : ℕ :=
  D2 s n₁ n₂ c₁ o₁ + (bnd c₂ + o₂ + s * n₂ + 1)

/-- The pieces of the step circuit. -/
abbrev mv1 (s n₁ n₂ : ℕ) : Circuit (Word w) :=
  copyC (copyBlock 0 (D1 s n₁ n₂) (s * n₁) (by unfold D1; omega))
abbrev mv2 (s n₁ n₂ : ℕ) (c₁ : Circuit (Word w)) (o₁ : ℕ) : Circuit (Word w) :=
  copyC (copyBlock (s * n₁) (D2 s n₁ n₂ c₁ o₁) (s * n₂) (by unfold D2 D1; rw [Nat.mul_add]; omega))
abbrev mv3a (s n₁ n₂ : ℕ) (c₁ c₂ : Circuit (Word w)) (o₁ o₂ : ℕ) : Circuit (Word w) :=
  copyC (copyBlock (D1 s n₁ n₂ + o₁) (D3 s n₁ n₂ c₁ c₂ o₁ o₂) (s * n₁) (by unfold D3 D2; omega))
abbrev mv3b (s n₁ n₂ : ℕ) (c₁ c₂ : Circuit (Word w)) (o₁ o₂ : ℕ) : Circuit (Word w) :=
  copyC (copyBlock (D2 s n₁ n₂ c₁ o₁ + o₂) (D3 s n₁ n₂ c₁ c₂ o₁ o₂ + s * n₁) (s * n₂)
    (by unfold D3; omega))

/-- The step circuit: relocate each half, shuffle it, gather both outputs, intersperse. -/
abbrev stepC (s n₁ n₂ : ℕ) : Circuit (Word w) :=
  mv1 s n₁ n₂ ++ (shiftC c₁ (D1 s n₁ n₂) ++ (mv2 s n₁ n₂ c₁ o₁ ++
    (shiftC c₂ (D2 s n₁ n₂ c₁ o₁) ++ (mv3a s n₁ n₂ c₁ c₂ o₁ o₂ ++
      (mv3b s n₁ n₂ c₁ c₂ o₁ o₂ ++ shiftC ci (D3 s n₁ n₂ c₁ c₂ o₁ o₂))))))

/-- The three random tapes of the step circuit. -/
def stepTape (s n₁ n₂ : ℕ) :
    (stepC c₁ c₂ ci o₁ o₂ s n₁ n₂).Tape ≃ c₁.Tape × (c₂.Tape × ci.Tape) :=
  (tapeDropDet _ _ (copyC_det _)).trans ((tapeAppend _ _).trans (Equiv.prodCongr
    (tapeShift _ c₁) ((tapeDropDet _ _ (copyC_det _)).trans ((tapeAppend _ _).trans
      (Equiv.prodCongr (tapeShift _ c₂) ((tapeDropDet _ _ (copyC_det _)).trans
        ((tapeDropDet _ _ (copyC_det _)).trans (tapeShift _ ci))))))))

theorem stepC_cost (s n₁ n₂ : ℕ) :
    (stepC c₁ c₂ ci o₁ o₂ s n₁ n₂).cost = c₁.cost + c₂.cost + ci.cost + 4 * (s * (n₁ + n₂)) := by
  simp only [stepC, cost_append, shiftC_cost, copyC_cost, copyBlock_length]
  ring

end Step

end OptShuffleAux

-- ===== inlined: ORPMem.lean =====
/-! Memory analysis of one ORP step. -/

namespace OptShuffleAux

open OblivCircuit Finset

theorem readRecs_apply (w s n o : ℕ) (M : ℕ → Word w) (i : Fin n) (j : Fin s) :
    readRecs w s n o M i j = M (o + s * i + j) := rfl

theorem loadRecs_readRecs_eq {w s n o : ℕ} (M : ℕ → Word w) (b : ℕ) (hb : b < s * n) :
    loadRecs (readRecs w s n o M) b = M (o + b) := by
  obtain ⟨h1, h2, e⟩ := loadRecs_of_lt (readRecs w s n o M) b hb
  rw [e, readRecs_apply]
  congr 1
  simp only
  have := Nat.div_add_mod b s
  omega

theorem stepMem {w s n₁ n₂ : ℕ} (c₁ c₂ ci : Circuit (Word w)) (o₁ o₂ : ℕ)
    (x : Fin (n₁ + n₂) → Rec w s)
    (t1 : (mv1 s n₁ n₂ : Circuit (Word w)).Tape)
    (t2 : (shiftC c₁ (D1 s n₁ n₂)).Tape)
    (t3 : (mv2 s n₁ n₂ c₁ o₁ : Circuit (Word w)).Tape)
    (t4 : (shiftC c₂ (D2 s n₁ n₂ c₁ o₁)).Tape)
    (t5 : (mv3a s n₁ n₂ c₁ c₂ o₁ o₂ : Circuit (Word w)).Tape)
    (t6 : (mv3b s n₁ n₂ c₁ c₂ o₁ o₂ : Circuit (Word w)).Tape)
    (t7 : (shiftC ci (D3 s n₁ n₂ c₁ c₂ o₁ o₂)).Tape) :
    readRecs w s (n₁ + n₂) (D3 s n₁ n₂ c₁ c₂ o₁ o₂)
      (Circuit.run (shiftC ci (D3 s n₁ n₂ c₁ c₂ o₁ o₂)) t7
        (Circuit.run (mv3b s n₁ n₂ c₁ c₂ o₁ o₂) t6
          (Circuit.run (mv3a s n₁ n₂ c₁ c₂ o₁ o₂) t5
            (Circuit.run (shiftC c₂ (D2 s n₁ n₂ c₁ o₁)) t4
              (Circuit.run (mv2 s n₁ n₂ c₁ o₁) t3
                (Circuit.run (shiftC c₁ (D1 s n₁ n₂)) t2
                  (Circuit.run (mv1 s n₁ n₂) t1 (loadRecs x)))))))) =
      OptShuffle.output ci (tapeShift _ ci t7)
        (Fin.append
          (readRecs w s n₁ o₁ (Circuit.run c₁ (tapeShift _ c₁ t2)
            (loadRecs fun i => x (Fin.castAdd n₂ i))))
          (readRecs w s n₂ o₂ (Circuit.run c₂ (tapeShift _ c₂ t4)
            (loadRecs fun i => x (Fin.natAdd n₁ i))))) := by
  set x₁ : Fin n₁ → Rec w s := fun i => x (Fin.castAdd n₂ i) with hx₁
  set x₂ : Fin n₂ → Rec w s := fun i => x (Fin.natAdd n₁ i) with hx₂
  have hx : x = Fin.append x₁ x₂ := (Fin.append_castAdd_natAdd).symm
  set S₁ := s * n₁ with hS₁
  set S₂ := s * n₂ with hS₂
  have hN : s * (n₁ + n₂) = S₁ + S₂ := by rw [Nat.mul_add]
  have e₁ : (D1 s n₁ n₂) = S₁ + S₂ + 1 := by rw [D1, hN]
  have e₂ : (D2 s n₁ n₂ c₁ o₁) = (D1 s n₁ n₂) + (bnd c₁ + o₁ + S₁ + 1) := rfl
  have e₃ : (D3 s n₁ n₂ c₁ c₂ o₁ o₂) = (D2 s n₁ n₂ c₁ o₁) + (bnd c₂ + o₂ + S₂ + 1) := rfl
  -- stage 1
  set M0 := loadRecs x with hM0
  set M1 := Circuit.run (mv1 s n₁ n₂ : Circuit (Word w)) t1 M0 with hM1
  have H1 : ∀ a, M1 a = if (D1 s n₁ n₂) ≤ a ∧ a < (D1 s n₁ n₂) + S₁ then M0 (a - (D1 s n₁ n₂) + 0) else M0 a :=
    fun a => run_copyBlock _ _ _ _ (by omega) t1 M0 a
  have H1a : ∀ a, a < (D1 s n₁ n₂) → M1 a = M0 a := fun a ha => by rw [H1, if_neg (by omega)]
  have H1b : (fun b => M1 (b + (D1 s n₁ n₂))) = loadRecs x₁ := by
    funext b
    rw [H1]
    by_cases hb : b < S₁
    · rw [if_pos (by omega), show b + (D1 s n₁ n₂) - (D1 s n₁ n₂) + 0 = b by omega, hM0, hx,
        loadRecs_append_left _ _ _ hb]
    · rw [if_neg (by omega), hM0, loadRecs_high _ _ (by omega), loadRecs_high _ _ (by omega)]
  -- stage 2
  set u₁ := tapeShift (D1 s n₁ n₂) c₁ t2
  set M2 := Circuit.run (shiftC c₁ (D1 s n₁ n₂)) t2 M1 with hM2
  have H2a : ∀ a, a < (D1 s n₁ n₂) → M2 a = M1 a := fun a ha => run_shiftC_low _ _ _ _ _ ha
  have H2b : ∀ b, M2 (b + (D1 s n₁ n₂)) = Circuit.run c₁ u₁ (loadRecs x₁) b := by
    intro b
    have := congrFun (run_shiftC_high (D1 s n₁ n₂) c₁ t2 M1) b
    rw [H1b] at this
    exact this
  have H2c : ∀ a, (D1 s n₁ n₂) + bnd c₁ + S₁ ≤ a → M2 a = Word.zero w := by
    intro a ha
    rw [show a = (a - (D1 s n₁ n₂)) + (D1 s n₁ n₂) by omega, H2b, run_frame _ _ _ _ (by omega),
      loadRecs_high _ _ (by omega)]
  -- stage 3
  set M3 := Circuit.run (mv2 s n₁ n₂ c₁ o₁ : Circuit (Word w)) t3 M2 with hM3
  have H3 : ∀ a, M3 a = if (D2 s n₁ n₂ c₁ o₁) ≤ a ∧ a < (D2 s n₁ n₂ c₁ o₁) + S₂ then M2 (a - (D2 s n₁ n₂ c₁ o₁) + S₁) else M2 a :=
    fun a => run_copyBlock _ _ _ _ (by omega) t3 M2 a
  have H3a : ∀ a, a < (D2 s n₁ n₂ c₁ o₁) → M3 a = M2 a := fun a ha => by rw [H3, if_neg (by omega)]
  have H3b : (fun b => M3 (b + (D2 s n₁ n₂ c₁ o₁))) = loadRecs x₂ := by
    funext b
    rw [H3]
    by_cases hb : b < S₂
    · rw [if_pos (by omega), show b + (D2 s n₁ n₂ c₁ o₁) - (D2 s n₁ n₂ c₁ o₁) + S₁ = S₁ + b by omega, H2a _ (by omega),
        H1a _ (by omega), hM0, hx, loadRecs_append_right _ _ _ hb]
    · rw [if_neg (by omega), H2c _ (by omega), loadRecs_high _ _ (by omega)]
  -- stage 4
  set u₂ := tapeShift (D2 s n₁ n₂ c₁ o₁) c₂ t4
  set M4 := Circuit.run (shiftC c₂ (D2 s n₁ n₂ c₁ o₁)) t4 M3 with hM4
  have H4a : ∀ a, a < (D2 s n₁ n₂ c₁ o₁) → M4 a = M2 a := fun a ha =>
    (run_shiftC_low _ _ _ _ _ ha).trans (H3a _ ha)
  have H4b : ∀ b, M4 (b + (D2 s n₁ n₂ c₁ o₁)) = Circuit.run c₂ u₂ (loadRecs x₂) b := by
    intro b
    have := congrFun (run_shiftC_high (D2 s n₁ n₂ c₁ o₁) c₂ t4 M3) b
    rw [H3b] at this
    exact this
  have H4c : ∀ a, (D2 s n₁ n₂ c₁ o₁) + bnd c₂ + S₂ ≤ a → M4 a = Word.zero w := by
    intro a ha
    rw [show a = (a - (D2 s n₁ n₂ c₁ o₁)) + (D2 s n₁ n₂ c₁ o₁) by omega, H4b, run_frame _ _ _ _ (by omega),
      loadRecs_high _ _ (by omega)]
  -- stages 5, 6
  set M5 := Circuit.run (mv3a s n₁ n₂ c₁ c₂ o₁ o₂ : Circuit (Word w)) t5 M4 with hM5
  have H5 : ∀ a, M5 a = if (D3 s n₁ n₂ c₁ c₂ o₁ o₂) ≤ a ∧ a < (D3 s n₁ n₂ c₁ c₂ o₁ o₂) + S₁ then M4 (a - (D3 s n₁ n₂ c₁ c₂ o₁ o₂) + ((D1 s n₁ n₂) + o₁)) else M4 a :=
    fun a => run_copyBlock _ _ _ _ (by omega) t5 M4 a
  set M6 := Circuit.run (mv3b s n₁ n₂ c₁ c₂ o₁ o₂ : Circuit (Word w)) t6 M5 with hM6
  have H6 : ∀ a, M6 a = if (D3 s n₁ n₂ c₁ c₂ o₁ o₂) + S₁ ≤ a ∧ a < (D3 s n₁ n₂ c₁ c₂ o₁ o₂) + S₁ + S₂ then M5 (a - ((D3 s n₁ n₂ c₁ c₂ o₁ o₂) + S₁) + ((D2 s n₁ n₂ c₁ o₁) + o₂))
      else M5 a :=
    fun a => run_copyBlock _ _ _ _ (by omega) t6 M5 a
  set Z₁ := readRecs w s n₁ o₁ (Circuit.run c₁ u₁ (loadRecs x₁))
  set Z₂ := readRecs w s n₂ o₂ (Circuit.run c₂ u₂ (loadRecs x₂))
  have H6b : (fun b => M6 (b + (D3 s n₁ n₂ c₁ c₂ o₁ o₂))) = loadRecs (Fin.append Z₁ Z₂) := by
    funext b
    rw [H6]
    by_cases hb1 : b < S₁
    · rw [if_neg (by omega), H5, if_pos (by omega), show b + (D3 s n₁ n₂ c₁ c₂ o₁ o₂) - (D3 s n₁ n₂ c₁ c₂ o₁ o₂) + ((D1 s n₁ n₂) + o₁) = (o₁ + b) + (D1 s n₁ n₂)
        by omega, H4a _ (by omega), H2b, loadRecs_append_left _ _ _ hb1,
        loadRecs_readRecs_eq _ _ hb1]
    by_cases hb2 : b < S₁ + S₂
    · rw [if_pos (by omega), H5, if_neg (by omega),
        show b + (D3 s n₁ n₂ c₁ c₂ o₁ o₂) - ((D3 s n₁ n₂ c₁ c₂ o₁ o₂) + S₁) + ((D2 s n₁ n₂ c₁ o₁) + o₂) = (o₂ + (b - S₁)) + (D2 s n₁ n₂ c₁ o₁) by omega, H4b,
        show b = S₁ + (b - S₁) by omega, loadRecs_append_right _ _ _ (by omega),
        loadRecs_readRecs_eq _ _ (by omega)]
      congr 1; omega
    · rw [if_neg (by omega), H5, if_neg (by omega), H4c _ (by omega),
        loadRecs_append_high _ _ _ (by omega)]
  -- stage 7
  unfold OptShuffle.output
  funext i j
  rw [readRecs_apply, readRecs_apply]
  have := congrFun (run_shiftC_high (D3 s n₁ n₂ c₁ c₂ o₁ o₂) ci t7 M6) (0 + s * i + j)
  rw [H6b] at this
  rw [← this]
  congr 1
  omega

end OptShuffleAux

-- ===== inlined: ORPMain.lean =====
/-! Theorem 4.6 (perfect ORP) from Claim 6.3. -/

namespace OptShuffleAux

open OblivCircuit Finset

theorem stepTape_eq {w s n₁ n₂ : ℕ} (c₁ c₂ ci : Circuit (Word w)) (o₁ o₂ : ℕ)
    (t : (stepC c₁ c₂ ci o₁ o₂ s n₁ n₂).Tape) :
    stepTape c₁ c₂ ci o₁ o₂ s n₁ n₂ t =
      (tapeShift _ c₁ (tapeAppend (shiftC c₁ (D1 s n₁ n₂)) _ (tapeAppend (mv1 s n₁ n₂) _ t).2).1,
       (tapeShift _ c₂ (tapeAppend (shiftC c₂ (D2 s n₁ n₂ c₁ o₁)) _
          (tapeAppend (mv2 s n₁ n₂ c₁ o₁) _
            (tapeAppend (shiftC c₁ (D1 s n₁ n₂)) _ (tapeAppend (mv1 s n₁ n₂) _ t).2).2).2).1,
        tapeShift _ ci (tapeAppend (mv3b s n₁ n₂ c₁ c₂ o₁ o₂) _
          (tapeAppend (mv3a s n₁ n₂ c₁ c₂ o₁ o₂) _
            (tapeAppend (shiftC c₂ (D2 s n₁ n₂ c₁ o₁)) _
              (tapeAppend (mv2 s n₁ n₂ c₁ o₁) _
                (tapeAppend (shiftC c₁ (D1 s n₁ n₂)) _
                  (tapeAppend (mv1 s n₁ n₂) _ t).2).2).2).2).2).2)) := rfl

theorem stepC_output {w s n₁ n₂ : ℕ} (c₁ c₂ ci : Circuit (Word w)) (o₁ o₂ : ℕ)
    (x : Fin (n₁ + n₂) → Rec w s) (t : (stepC c₁ c₂ ci o₁ o₂ s n₁ n₂).Tape) :
    readRecs w s (n₁ + n₂) (D3 s n₁ n₂ c₁ c₂ o₁ o₂)
        (Circuit.run (stepC c₁ c₂ ci o₁ o₂ s n₁ n₂) t (loadRecs x)) =
      OptShuffle.output ci (stepTape c₁ c₂ ci o₁ o₂ s n₁ n₂ t).2.2
        (Fin.append
          (readRecs w s n₁ o₁ (Circuit.run c₁ (stepTape c₁ c₂ ci o₁ o₂ s n₁ n₂ t).1
            (loadRecs fun i => x (Fin.castAdd n₂ i))))
          (readRecs w s n₂ o₂ (Circuit.run c₂ (stepTape c₁ c₂ ci o₁ o₂ s n₁ n₂ t).2.1
            (loadRecs fun i => x (Fin.natAdd n₁ i))))) := by
  rw [stepTape_eq]
  rw [run_append (mv1 s n₁ n₂) _ t]
  rw [run_append (shiftC c₁ (D1 s n₁ n₂)) _ (tapeAppend (mv1 s n₁ n₂) _ t).2]
  rw [run_append (mv2 s n₁ n₂ c₁ o₁) _]
  rw [run_append (shiftC c₂ (D2 s n₁ n₂ c₁ o₁)) _]
  rw [run_append (mv3a s n₁ n₂ c₁ c₂ o₁ o₂) _]
  rw [run_append (mv3b s n₁ n₂ c₁ c₂ o₁ o₂) _]
  exact stepMem c₁ c₂ ci o₁ o₂ x _ _ _ _ _ _ _


theorem stepC_isORP {w s n₁ n₂ : ℕ} (c₁ c₂ ci : Circuit (Word w)) (o₁ o₂ : ℕ)
    (h₁ : IsORP w s n₁ c₁ o₁) (h₂ : IsORP w s n₂ c₂ o₂) (hi : IsInter w s n₁ n₂ ci) :
    IsORP w s (n₁ + n₂) (stepC c₁ c₂ ci o₁ o₂ s n₁ n₂) (D3 s n₁ n₂ c₁ c₂ o₁ o₂) := by
  intro x y
  classical
  obtain ⟨x₁, hx₁⟩ : ∃ x₁ : Fin n₁ → Rec w s, x₁ = fun i => x (Fin.castAdd n₂ i) := ⟨_, rfl⟩
  obtain ⟨x₂, hx₂⟩ : ∃ x₂ : Fin n₂ → Rec w s, x₂ = fun i => x (Fin.natAdd n₁ i) := ⟨_, rfl⟩
  have hx : Fin.append x₁ x₂ = x := by rw [hx₁, hx₂]; exact Fin.append_castAdd_natAdd
  obtain ⟨Z₁, hZ₁⟩ : ∃ Z₁ : c₁.Tape → Fin n₁ → Rec w s,
    Z₁ = fun u => readRecs w s n₁ o₁ (Circuit.run c₁ u (loadRecs x₁)) := ⟨_, rfl⟩
  obtain ⟨Z₂, hZ₂⟩ : ∃ Z₂ : c₂.Tape → Fin n₂ → Rec w s,
    Z₂ = fun u => readRecs w s n₂ o₂ (Circuit.run c₂ u (loadRecs x₂)) := ⟨_, rfl⟩
  have e1 : uprob (fun t => readRecs w s (n₁ + n₂) (D3 s n₁ n₂ c₁ c₂ o₁ o₂)
          (Circuit.run (stepC c₁ c₂ ci o₁ o₂ s n₁ n₂) t (loadRecs x)) = y)
      = uprob (fun t => (fun q : c₁.Tape × (c₂.Tape × ci.Tape) =>
          OptShuffle.output ci q.2.2 (Fin.append (Z₁ q.1) (Z₂ q.2.1)) = y)
            (stepTape c₁ c₂ ci o₁ o₂ s n₁ n₂ t)) := by
    congr 1; funext t; rw [stepC_output, hZ₁, hZ₂, hx₁, hx₂]
  have e2 := uprob_equiv (stepTape c₁ c₂ ci o₁ o₂ s n₁ n₂) (fun q : c₁.Tape × (c₂.Tape × ci.Tape) =>
          OptShuffle.output ci q.2.2 (Fin.append (Z₁ q.1) (Z₂ q.2.1)) = y)
  have e3 := uprob_subst (R := c₂.Tape × ci.Tape) Z₁ (fun π : Equiv.Perm (Fin n₁) => x₁ ∘ π)
    (fun z => by rw [hZ₁]; exact h₁ x₁ z)
    (fun z r => OptShuffle.output ci r.2 (Fin.append z (Z₂ r.1)) = y)
  have e4 : uprob (fun q : c₂.Tape × (Equiv.Perm (Fin n₁) × ci.Tape) =>
        OptShuffle.output ci q.2.2 (Fin.append (x₁ ∘ q.2.1) (Z₂ q.1)) = y) =
      uprob (fun q : Equiv.Perm (Fin n₁) × (c₂.Tape × ci.Tape) =>
        OptShuffle.output ci q.2.2 (Fin.append (x₁ ∘ q.1) (Z₂ q.2.1)) = y) :=
    uprob_equiv (lcomm (c₂.Tape) (Equiv.Perm (Fin n₁)) ci.Tape)
      (fun q : Equiv.Perm (Fin n₁) × (c₂.Tape × ci.Tape) =>
        OptShuffle.output ci q.2.2 (Fin.append (x₁ ∘ q.1) (Z₂ q.2.1)) = y)
  have e5 := uprob_subst (R := Equiv.Perm (Fin n₁) × ci.Tape) Z₂
    (fun π : Equiv.Perm (Fin n₂) => x₂ ∘ π) (fun z => by rw [hZ₂]; exact h₂ x₂ z)
    (fun z r => OptShuffle.output ci r.2 (Fin.append (x₁ ∘ r.1) z) = y)
  have e6 : uprob (fun q : Equiv.Perm (Fin n₁) × (Equiv.Perm (Fin n₂) × ci.Tape) =>
        OptShuffle.output ci q.2.2 (Fin.append (x₁ ∘ q.1) (x₂ ∘ q.2.1)) = y) =
      uprob (fun q : Equiv.Perm (Fin n₂) × (Equiv.Perm (Fin n₁) × ci.Tape) =>
        OptShuffle.output ci q.2.2 (Fin.append (x₁ ∘ q.2.1) (x₂ ∘ q.1)) = y) :=
    uprob_equiv (lcomm (Equiv.Perm (Fin n₁)) (Equiv.Perm (Fin n₂)) ci.Tape)
      (fun q : Equiv.Perm (Fin n₂) × (Equiv.Perm (Fin n₁) × ci.Tape) =>
        OptShuffle.output ci q.2.2 (Fin.append (x₁ ∘ q.2.1) (x₂ ∘ q.1)) = y)
  have e7 : uprob (fun q : Equiv.Perm (Fin n₁) × (Equiv.Perm (Fin n₂) × ci.Tape) =>
        OptShuffle.output ci q.2.2 (Fin.append (x₁ ∘ q.1) (x₂ ∘ q.2.1)) = y) =
      uprob (fun q : Equiv.Perm (Fin n₁) × Equiv.Perm (Fin n₂) × ci.Tape =>
        OptShuffle.output ci q.2.2 (x ∘ OptShuffle.blockPerm q.1 q.2.1) = y) := by
    congr 1; funext q; rw [append_comp_blockPerm, hx]
  rw [e1, e2, e3, ← e4, e5, ← e6, e7]
  exact hi x y

end OptShuffleAux

-- ===== inlined: ORPFinal.lean =====
/-! Theorem 4.6 (perfect ORP) from the statement of Claim 6.3. -/

namespace OptShuffleAux

open OblivCircuit Finset

/-- The statement of `OptShuffle.intersperse` (Claim 6.3), verbatim. -/
def InterStmt : Prop :=
  ∀ (w s n₀ n₁ : ℕ) (hs : 0 < s) (hn : n₀ + n₁ < 2 ^ w),
    ∃ c : Circuit (Word w), c.MaxArity 8 ∧ c.MaxSample (2 ^ w) ∧
      c.cost ≤ 2 ^ 1002 * s * (n₀ + n₁) ∧
      ∀ (x y : Fin (n₀ + n₁) → Rec w s),
        uprob (fun ω : Equiv.Perm (Fin n₀) × Equiv.Perm (Fin n₁) × c.Tape =>
            OptShuffle.output c ω.2.2 (x ∘ OptShuffle.blockPerm ω.1 ω.2.1) = y) =
          uprob (fun π : Equiv.Perm (Fin (n₀ + n₁)) => x ∘ π = y)

theorem uprob_const {Ω : Type*} [Fintype Ω] [Nonempty Ω] (P : Prop) [Decidable P] :
    uprob (fun _ : Ω => P) = if P then 1 else 0 := by
  classical
  split_ifs with h
  · exact uprob_true _ (fun _ => h)
  · rw [uprob_eq]; simp [h]

/-- Copy cells `S, …, S+L-1` down to `T, …, T+L-1` (`T + L ≤ S`). -/
def copyDown (S T L : ℕ) (h : T < S) : List CP :=
  (List.range L).map fun a => ⟨(S + a, T + a), by show S + a ≠ T + a; omega⟩

theorem copyDown_length (S T L : ℕ) (h : T < S) : (copyDown S T L h).length = L := by
  simp [copyDown]

theorem copyDown_safe (S T L : ℕ) (h : T < S) (hL : T + L ≤ S) : Safe (copyDown S T L h) := by
  unfold Safe copyDown
  rw [List.pairwise_map]
  have : (List.range L).Pairwise fun a b => a < b ∧ b < L := by
    have h1 := List.pairwise_lt_range (n := L)
    have h2 : ∀ b ∈ List.range L, b < L := fun b hb => List.mem_range.1 hb
    rw [List.pairwise_iff_get] at h1 ⊢
    intro i j hij
    exact ⟨h1 i j hij, h2 _ (List.get_mem _ _)⟩
  refine this.imp ?_
  rintro a b ⟨hab, hb⟩
  show T + a ≠ T + b ∧ T + a ≠ S + b
  omega

theorem run_copyDown {W : Type} (S T L : ℕ) (h : T < S) (hL : T + L ≤ S)
    (t : (copyC (copyDown S T L h) : Circuit W).Tape) (mem : ℕ → W) (a : ℕ) :
    Circuit.run (copyC (copyDown S T L h)) t mem a =
      if T ≤ a ∧ a < T + L then mem (a - T + S) else mem a := by
  split_ifs with ha
  · have hmem : (⟨(S + (a - T), T + (a - T)), by show S + (a - T) ≠ T + (a - T); omega⟩ : CP) ∈
        copyDown S T L h := by
      simp only [copyDown, List.mem_map, List.mem_range]
      exact ⟨a - T, by omega, rfl⟩
    have := run_copyC_dst _ (copyDown_safe S T L h hL) t mem _ hmem
    simp only at this
    rw [show T + (a - T) = a by omega] at this
    rw [this, Nat.add_comm]
  · apply run_copyC_other
    intro p hp
    simp only [copyDown, List.mem_map, List.mem_range] at hp
    obtain ⟨b, hb, rfl⟩ := hp
    show T + b ≠ a
    omega

theorem perm_trivial {n : ℕ} (hn : n ≤ 1) (π : Equiv.Perm (Fin n)) : π = 1 := by
  ext i
  have := (π i).2
  have := i.2
  simp only [Equiv.Perm.coe_one, id_eq]
  omega

theorem orp_rec (hI : InterStmt) (w s : ℕ) (hs : 0 < s) : ∀ n, n < 2 ^ w →
    ∃ (c : Circuit (Word w)) (o : ℕ), IsORP w s n c o ∧ c.MaxArity 8 ∧ c.MaxSample (2 ^ w) ∧
      c.cost ≤ (2 ^ 1002 + 4) * s * n * Nat.clog 2 n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn
  by_cases hn1 : n ≤ 1
  · refine ⟨[], 0, ?_, fun g hg => by simp at hg, fun g hg => by simp at hg, by simp [cost_nil]⟩
    intro x y
    have e1 : (fun t : Circuit.Tape ([] : Circuit (Word w)) =>
        readRecs w s n 0 (Circuit.run [] t (loadRecs x)) = y) = fun _ => x = y := by
      funext t; rw [show Circuit.run [] t (loadRecs x) = loadRecs x from rfl, readRecs_loadRecs]
    have e2 : (fun π : Equiv.Perm (Fin n) => x ∘ π = y) = fun _ => x = y := by
      funext π; rw [perm_trivial hn1 π]; rfl
    rw [e1, e2, uprob_const, uprob_const]
  -- n ≥ 2
  obtain ⟨n₁, hn₁⟩ : ∃ n₁, n₁ = (n + 1) / 2 := ⟨_, rfl⟩
  obtain ⟨n₂, hn₂⟩ : ∃ n₂, n₂ = n / 2 := ⟨_, rfl⟩
  have hL : Nat.clog 2 n = Nat.clog 2 n₁ + 1 := by
    rw [Nat.clog_of_two_le (by norm_num) (by omega), hn₁, show n + 2 - 1 = n + 1 by omega]
  have hL2 : Nat.clog 2 n₂ ≤ Nat.clog 2 n₁ := Nat.clog_mono_right 2 (by omega)
  obtain ⟨c₁, o₁, h₁, a₁, m₁, k₁⟩ := ih n₁ (by omega) (by omega)
  obtain ⟨c₂, o₂, h₂, a₂, m₂, k₂⟩ := ih n₂ (by omega) (by omega)
  obtain ⟨ci, ai, mi, ki, hi⟩ := hI w s n₁ n₂ hs (by omega)
  have hn12 : n = n₁ + n₂ := by omega
  subst hn12
  refine ⟨stepC c₁ c₂ ci o₁ o₂ s n₁ n₂, D3 s n₁ n₂ c₁ c₂ o₁ o₂,
    stepC_isORP c₁ c₂ ci o₁ o₂ h₁ h₂ hi, ?_, ?_, ?_⟩
  · refine maxArity_append (maxArity_mono (copyC_arity _) (by norm_num)) ?_
    refine maxArity_append (shiftC_arity a₁ _) ?_
    refine maxArity_append (maxArity_mono (copyC_arity _) (by norm_num)) ?_
    refine maxArity_append (shiftC_arity a₂ _) ?_
    refine maxArity_append (maxArity_mono (copyC_arity _) (by norm_num)) ?_
    exact maxArity_append (maxArity_mono (copyC_arity _) (by norm_num)) (shiftC_arity ai _)
  · have hd := fun l => maxSample_of_det (c := (copyC l : Circuit (Word w))) (Nat.one_le_two_pow (n := w))
      (copyC_det l)
    refine maxSample_append (hd _) ?_
    refine maxSample_append (shiftC_sample m₁ _) ?_
    refine maxSample_append (hd _) ?_
    refine maxSample_append (shiftC_sample m₂ _) ?_
    refine maxSample_append (hd _) ?_
    exact maxSample_append (hd _) (shiftC_sample mi _)
  · rw [stepC_cost, hL]
    have k₂' : c₂.cost ≤ (2 ^ 1002 + 4) * s * n₂ * Nat.clog 2 n₁ :=
      k₂.trans (Nat.mul_le_mul_left _ hL2)
    generalize Nat.clog 2 n₁ = L at *
    generalize (2 : ℕ) ^ 1002 = K at *
    nlinarith

theorem perfect_orp_of_inter (hI : InterStmt) (w s n : ℕ) (hs : 0 < s) (hn : n < 2 ^ w) :
    ∃ c : Circuit (Word w), c.MaxArity 8 ∧ c.MaxSample (2 ^ w) ∧
      c.cost ≤ 2 ^ 1003 * s * n * (Nat.clog 2 n + 1) ∧
      ∀ (x y : Fin n → Rec w s),
        c.prob (fun t => OptShuffle.output c t x = y) =
          uprob (fun π : Equiv.Perm (Fin n) => x ∘ π = y) := by
  obtain ⟨c, o, ho, ha, hm, hk⟩ := orp_rec hI w s hs n hn
  set F := o + bnd c + s * n + 1 with hF
  let up : Circuit (Word w) := copyC (copyBlock o F (s * n) (by omega))
  let dn : Circuit (Word w) := copyC (copyDown F 0 (s * n) (by omega))
  have hdet : (up ++ dn).Deterministic := by
    intro g hg
    rcases List.mem_append.1 hg with h | h
    exacts [copyC_det _ g h, copyC_det _ g h]
  refine ⟨c ++ (up ++ dn), ?_, ?_, ?_, ?_⟩
  · exact maxArity_append ha (maxArity_append (maxArity_mono (copyC_arity _) (by norm_num))
      (maxArity_mono (copyC_arity _) (by norm_num)))
  · exact maxSample_append hm (maxSample_of_det Nat.one_le_two_pow hdet)
  · rw [cost_append, cost_append]
    simp only [up, dn, copyC_cost, copyBlock_length, copyDown_length]
    have h4 : 4 ≤ (2 : ℕ) ^ 1002 :=
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ 1002 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
    rw [pow_succ]
    have e : 2 ^ 1002 * 2 * s * n * (Nat.clog 2 n + 1) =
        2 ^ 1002 * 2 * s * n * Nat.clog 2 n + 2 ^ 1002 * 2 * (s * n) := by ring
    rw [e]
    have hc : (2 ^ 1002 + 4) * s * n * Nat.clog 2 n ≤ 2 ^ 1002 * 2 * s * n * Nat.clog 2 n := by
      gcongr; omega
    have h5 : 2 * (s * n) + 2 * (s * n) ≤ 2 ^ 1002 * 2 * (s * n) := by
      have : 4 * (s * n) ≤ 2 ^ 1002 * 2 * (s * n) := Nat.mul_le_mul_right _ (by omega)
      omega
    omega
  intro x y
  have := uniqueTape (up ++ dn) hdet
  have hout : ∀ t : (c ++ (up ++ dn)).Tape, OptShuffle.output (c ++ (up ++ dn)) t x =
      readRecs w s n o (Circuit.run c (tapeAppend c (up ++ dn) t).1 (loadRecs x)) := by
    intro t
    unfold OptShuffle.output
    rw [run_append, run_append]
    funext i j
    rw [readRecs_apply, readRecs_apply]
    simp only [dn, up]
    rw [run_copyDown _ _ _ _ (by omega), if_pos (by
      constructor
      · omega
      · have h1 : s * (i + 1) ≤ s * n := Nat.mul_le_mul_left s i.2
        have := j.2; rw [Nat.mul_add] at h1; omega)]
    rw [run_copyBlock _ _ _ _ (by omega), if_pos (by
      constructor
      · omega
      · have h1 : s * (i + 1) ≤ s * n := Nat.mul_le_mul_left s i.2
        have := j.2; rw [Nat.mul_add] at h1; omega)]
    congr 1
    omega
  rw [prob_eq_uprob]
  calc uprob (fun t => OptShuffle.output (c ++ (up ++ dn)) t x = y)
      = uprob (fun t : (c ++ (up ++ dn)).Tape =>
          (fun u : c.Tape => readRecs w s n o (Circuit.run c u (loadRecs x)) = y)
            (((tapeAppend c (up ++ dn)).trans (Equiv.prodUnique _ _)) t)) := by
        congr 1; funext t; rw [hout]; rfl
    _ = _ := uprob_equiv _ (fun u : c.Tape => readRecs w s n o (Circuit.run c u (loadRecs x)) = y)
    _ = _ := ho x y

theorem perfect_orp_of_dist (hdist : DistStmt) (w s n : ℕ) (hs : 0 < s) (hn : n < 2 ^ w) :
    ∃ c : Circuit (Word w), c.MaxArity 8 ∧ c.MaxSample (2 ^ w) ∧
      c.cost ≤ 2 ^ 1003 * s * n * (Nat.clog 2 n + 1) ∧
      ∀ (x y : Fin n → Rec w s),
        c.prob (fun t => OptShuffle.output c t x = y) =
          uprob (fun π : Equiv.Perm (Fin n) => x ∘ π = y) :=
  perfect_orp_of_inter (fun w s n₀ n₁ hs hn => intersperse_of_dist hdist w s n₀ n₁ hs hn) w s n hs hn

end OptShuffleAux

-- ===== inlined: MultiA.lean =====
/-! Claim 6.5: the block decomposition of `multiBlockPerm` and cast lemmas. -/

namespace OptShuffleAux

open OblivCircuit Finset

theorem mbp_val {k : ℕ} (ns : Fin k → ℕ) (π : (i : Fin k) → Equiv.Perm (Fin (ns i)))
    (p : (i : Fin k) × Fin (ns i)) :
    OptShuffle.multiBlockPerm ns π (finSigmaFinEquiv p) = finSigmaFinEquiv ⟨p.1, π p.1 p.2⟩ := by
  simp [OptShuffle.multiBlockPerm, Equiv.sigmaCongrRight_apply]

theorem sum_snoc_eq {k : ℕ} (ns : Fin (k + 1) → ℕ) :
    ∑ i, ns i = ∑ i : Fin k, ns i.castSucc + ns (Fin.last k) := Fin.sum_univ_castSucc ns

theorem cast_castAdd_eq {k : ℕ} (ns : Fin (k + 1) → ℕ)
    (q : (i : Fin k) × Fin (ns i.castSucc)) :
    Fin.cast (sum_snoc_eq ns).symm (Fin.castAdd (ns (Fin.last k)) (finSigmaFinEquiv q)) =
      finSigmaFinEquiv (⟨q.1.castSucc, q.2⟩ : (i : Fin (k + 1)) × Fin (ns i)) := by
  apply Fin.ext
  simp only [Fin.val_cast, Fin.coe_castAdd, finSigmaFinEquiv_apply]
  rfl

theorem cast_natAdd_eq {k : ℕ} (ns : Fin (k + 1) → ℕ) (b : Fin (ns (Fin.last k))) :
    Fin.cast (sum_snoc_eq ns).symm (Fin.natAdd (∑ i : Fin k, ns i.castSucc) b) =
      finSigmaFinEquiv (⟨Fin.last k, b⟩ : (i : Fin (k + 1)) × Fin (ns i)) := by
  apply Fin.ext
  simp only [Fin.val_cast, Fin.coe_natAdd, finSigmaFinEquiv_apply]
  rfl

theorem mbp_snoc {k : ℕ} (ns : Fin (k + 1) → ℕ) (π : (i : Fin (k + 1)) → Equiv.Perm (Fin (ns i)))
    (a : Fin (∑ i : Fin k, ns i.castSucc + ns (Fin.last k))) :
    OptShuffle.multiBlockPerm ns π (Fin.cast (sum_snoc_eq ns).symm a) =
      Fin.cast (sum_snoc_eq ns).symm (OptShuffle.blockPerm
        (OptShuffle.multiBlockPerm (fun i => ns i.castSucc) (fun i => π i.castSucc))
        (π (Fin.last k)) a) := by
  refine Fin.addCases (fun a' => ?_) (fun b => ?_) a
  · obtain ⟨q, rfl⟩ := finSigmaFinEquiv.surjective a'
    rw [blockPerm_castAdd, mbp_val, cast_castAdd_eq, mbp_val, cast_castAdd_eq]
  · rw [blockPerm_natAdd, cast_natAdd_eq, mbp_val, cast_natAdd_eq]

theorem output_cast {w s a b : ℕ} (h : a = b) (c : Circuit (Word w)) (t : c.Tape)
    (z : Fin b → Rec w s) :
    OptShuffle.output c t (z ∘ Fin.cast h) = OptShuffle.output c t z ∘ Fin.cast h := by
  subst h; rfl

theorem comp_cast_iff {α : Type*} {a b : ℕ} (h : a = b) (f g : Fin b → α) :
    f ∘ Fin.cast h = g ∘ Fin.cast h ↔ f = g := by
  subst h; rfl

theorem uprob_perm_cast {α : Type*} {a b : ℕ} (h : a = b) (x y : Fin b → α) :
    uprob (fun σ : Equiv.Perm (Fin b) => x ∘ σ = y) =
      uprob (fun σ : Equiv.Perm (Fin a) => (x ∘ Fin.cast h) ∘ σ = y ∘ Fin.cast h) := by
  subst h; rfl

theorem cost_snoc {k : ℕ} (ns : Fin (k + 1) → ℕ) :
    ∑ i : Fin (k + 1), (k + 1 - (i : ℕ)) * ns i =
      ∑ i : Fin k, (k - (i : ℕ)) * ns i.castSucc + (∑ i : Fin k, ns i.castSucc + ns (Fin.last k)) := by
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.coe_castSucc, Fin.val_last, Nat.add_sub_cancel_left, one_mul]
  rw [← add_assoc, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show k + 1 - (i : ℕ) = (k - i) + 1 by have := i.2; omega, add_mul, one_mul]

end OptShuffleAux

-- ===== inlined: Multi.lean =====
/-! Claim 6.5 (intersperse of `k` arrays) from Claim 6.3, by sequential merging. -/

namespace OptShuffleAux

open OblivCircuit Finset

theorem D3_pos {w : ℕ} (s N m : ℕ) (c : Circuit (Word w)) :
    0 < D3 s N m c ([] : Circuit (Word w)) 0 0 := by unfold D3 D2 D1; omega

theorem D3_ge {w : ℕ} (s N m : ℕ) (c : Circuit (Word w)) :
    0 + s * (N + m) ≤ D3 s N m c ([] : Circuit (Word w)) 0 0 := by unfold D3 D2 D1; omega

/-- Merge step: relocate and run `c` on the first `N` records, then intersperse with the last
`m` records using `ci`, then copy the result back to offset `0`. -/
abbrev mstepC {w : ℕ} (c ci : Circuit (Word w)) (s N m : ℕ) : Circuit (Word w) :=
  stepC c [] ci 0 0 s N m ++
    copyC (copyDown (D3 s N m c ([] : Circuit (Word w)) 0 0) 0 (s * (N + m)) (D3_pos s N m c))

theorem mstep_output {w s N m : ℕ} (c ci : Circuit (Word w)) (X : Fin (N + m) → Rec w s)
    (t : (mstepC c ci s N m).Tape) :
    OptShuffle.output (mstepC c ci s N m) t X =
      OptShuffle.output ci
        (stepTape c ([] : Circuit (Word w)) ci 0 0 s N m (tapeAppend _ _ t).1).2.2
        (Fin.append
          (OptShuffle.output c (stepTape c ([] : Circuit (Word w)) ci 0 0 s N m
            (tapeAppend _ _ t).1).1 (X ∘ Fin.castAdd m))
          (X ∘ Fin.natAdd N)) := by
  have key := stepC_output c ([] : Circuit (Word w)) ci 0 0 X (tapeAppend _ _ t).1
  have e2 : ∀ u, readRecs w s m 0 (Circuit.run ([] : Circuit (Word w)) u
      (loadRecs fun i => X (Fin.natAdd N i))) = X ∘ Fin.natAdd N := fun u => readRecs_loadRecs _
  rw [e2] at key
  unfold OptShuffle.output at key ⊢
  rw [run_append]
  funext i j
  rw [readRecs_apply, run_copyDown _ _ _ _ (D3_ge s N m c), if_pos (by
      constructor
      · omega
      · have h1 : s * (i + 1) ≤ s * (N + m) := Nat.mul_le_mul_left s i.2
        have := j.2; rw [Nat.mul_add] at h1; omega)]
  have := congrFun (congrFun key i) j
  rw [readRecs_apply] at this
  rw [show 0 + s * (i : ℕ) + j - 0 + D3 s N m c ([] : Circuit (Word w)) 0 0 =
    D3 s N m c ([] : Circuit (Word w)) 0 0 + s * i + j by omega, this]
  rfl

/-- The conclusion of Claim 6.5 for a given circuit. -/
def MultiP (w s k : ℕ) (ns : Fin k → ℕ) (c : Circuit (Word w)) : Prop :=
  ∀ x y : Fin (∑ i, ns i) → Rec w s,
    uprob (fun ω : ((i : Fin k) → Equiv.Perm (Fin (ns i))) × c.Tape =>
        OptShuffle.output c ω.2 (x ∘ OptShuffle.multiBlockPerm ns ω.1) = y) =
      uprob (fun π : Equiv.Perm (Fin (∑ i, ns i)) => x ∘ π = y)

/-- Regroup `(A × B) × (C × D)` as `(B × C) × (A × D)`. -/
def regroup (A B C D : Type*) : (A × B) × (C × D) ≃ (B × C) × (A × D) where
  toFun p := ((p.1.2, p.2.1), (p.1.1, p.2.2))
  invFun p := ((p.2.1, p.1.1), (p.1.2, p.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

theorem append_castAdd_comp {α : Type*} {a b : ℕ} (u : Fin a → α) (v : Fin b → α) :
    Fin.append u v ∘ Fin.castAdd b = u := funext fun i => Fin.append_left u v i

theorem append_natAdd_comp {α : Type*} {a b : ℕ} (u : Fin a → α) (v : Fin b → α) :
    Fin.append u v ∘ Fin.natAdd a = v := funext fun i => Fin.append_right u v i

theorem mstep_unif {w s k : ℕ} (ns : Fin (k + 1) → ℕ) (c ci : Circuit (Word w))
    (hc : MultiP w s k (fun i => ns i.castSucc) c)
    (hi : IsInter w s (∑ i : Fin k, ns i.castSucc) (ns (Fin.last k)) ci) :
    MultiP w s (k + 1) ns (mstepC c ci s (∑ i : Fin k, ns i.castSucc) (ns (Fin.last k))) := by
  intro x y
  classical
  set N := ∑ i : Fin k, ns i.castSucc with hN
  set m := ns (Fin.last k) with hm
  have h : ∑ i, ns i = N + m := sum_snoc_eq ns
  set X : Fin (N + m) → Rec w s := x ∘ Fin.cast h.symm with hX
  set Y : Fin (N + m) → Rec w s := y ∘ Fin.cast h.symm with hY
  set X₀ : Fin N → Rec w s := X ∘ Fin.castAdd m with hX₀
  set X₁ : Fin m → Rec w s := X ∘ Fin.natAdd N with hX₁
  have hXa : Fin.append X₀ X₁ = X := Fin.append_castAdd_natAdd
  haveI : Unique (copyC (copyDown (D3 s N m c ([] : Circuit (Word w)) 0 0) 0 (s * (N + m))
      (D3_pos s N m c)) : Circuit (Word w)).Tape := uniqueTape _ (copyC_det _)
  haveI : Unique (Circuit.Tape ([] : Circuit (Word w))) := uniqueTape _ (fun g hg => by simp at hg)
  let Φ1 : (mstepC c ci s N m).Tape ≃ c.Tape × ci.Tape :=
    ((tapeAppend _ _).trans (Equiv.prodUnique _ _)).trans
      ((stepTape c ([] : Circuit (Word w)) ci 0 0 s N m).trans
        (Equiv.prodCongr (Equiv.refl _) (Equiv.uniqueProd ci.Tape (Circuit.Tape ([] : Circuit (Word w))))))
  let Φ : ((i : Fin (k + 1)) → Equiv.Perm (Fin (ns i))) × (mstepC c ci s N m).Tape ≃
      (((i : Fin k) → Equiv.Perm (Fin (ns i.castSucc))) × c.Tape) × (Equiv.Perm (Fin m) × ci.Tape) :=
    (Equiv.prodCongr (Fin.snocEquiv (fun i => Equiv.Perm (Fin (ns i)))).symm Φ1).trans
      (regroup _ _ _ _)
  let G : (((i : Fin k) → Equiv.Perm (Fin (ns i.castSucc))) × c.Tape) ×
      (Equiv.Perm (Fin m) × ci.Tape) → Prop := fun q =>
    OptShuffle.output ci q.2.2
      (Fin.append (OptShuffle.output c q.1.2 (X₀ ∘ OptShuffle.multiBlockPerm _ q.1.1))
        (X₁ ∘ q.2.1)) = Y
  have e0 : uprob (fun ω : ((i : Fin (k + 1)) → Equiv.Perm (Fin (ns i))) × (mstepC c ci s N m).Tape =>
        OptShuffle.output (mstepC c ci s N m) ω.2 (x ∘ OptShuffle.multiBlockPerm ns ω.1) = y) =
      uprob (fun ω => G (Φ ω)) := by
    congr 1; funext ω; apply propext
    rw [← comp_cast_iff h.symm, ← output_cast h.symm]
    have hz : (x ∘ OptShuffle.multiBlockPerm ns ω.1) ∘ Fin.cast h.symm =
        X ∘ OptShuffle.blockPerm
          (OptShuffle.multiBlockPerm (fun i => ns i.castSucc) (fun i => ω.1 i.castSucc))
          (ω.1 (Fin.last k)) := by
      funext a; simp only [Function.comp, hX]; rw [mbp_snoc]
    rw [hz, ← hXa, ← append_comp_blockPerm, mstep_output, append_castAdd_comp,
      append_natAdd_comp]
    rfl
  have e2 := uprob_equiv Φ G
  have e3 := uprob_subst (R := Equiv.Perm (Fin m) × ci.Tape)
    (fun p : ((i : Fin k) → Equiv.Perm (Fin (ns i.castSucc))) × c.Tape =>
      OptShuffle.output c p.2 (X₀ ∘ OptShuffle.multiBlockPerm _ p.1))
    (fun σ : Equiv.Perm (Fin N) => X₀ ∘ σ) (fun z => hc X₀ z)
    (fun z r => OptShuffle.output ci r.2 (Fin.append z (X₁ ∘ r.1)) = Y)
  have e4 : uprob (fun q : Equiv.Perm (Fin N) × (Equiv.Perm (Fin m) × ci.Tape) =>
        OptShuffle.output ci q.2.2 (Fin.append (X₀ ∘ q.1) (X₁ ∘ q.2.1)) = Y) =
      uprob (fun q : Equiv.Perm (Fin N) × Equiv.Perm (Fin m) × ci.Tape =>
        OptShuffle.output ci q.2.2 (X ∘ OptShuffle.blockPerm q.1 q.2.1) = Y) := by
    congr 1; funext q; rw [append_comp_blockPerm, hXa]
  rw [e0, e2]
  refine (e3.trans (e4.trans (hi X Y))).trans ?_
  exact (uprob_perm_cast h.symm x y).symm

theorem multi_rec (hI : InterStmt) (w s : ℕ) (hs : 0 < s) : ∀ (k : ℕ) (ns : Fin k → ℕ),
    ∑ i, ns i < 2 ^ w →
    ∃ c : Circuit (Word w), c.MaxArity 8 ∧ c.MaxSample (2 ^ w) ∧
      c.cost ≤ 2 ^ 1003 * s * ∑ i : Fin k, (k - (i : ℕ)) * ns i ∧ MultiP w s k ns c := by
  intro k
  induction k with
  | zero =>
    intro ns _
    refine ⟨[], fun g hg => by simp at hg, fun g hg => by simp at hg, by simp [cost_nil], ?_⟩
    intro x y
    have he : IsEmpty (Fin (∑ i : Fin 0, ns i)) := by
      simp only [Finset.univ_eq_empty, Finset.sum_empty]; infer_instance
    have hxy : ∀ f : Fin (∑ i : Fin 0, ns i) → Rec w s, f = y := fun f => funext fun i => he.elim i
    rw [uprob_true _ (fun _ => hxy _), uprob_true _ (fun _ => hxy _)]
  | succ k ih =>
    intro ns hn
    have h := sum_snoc_eq ns
    obtain ⟨c, a₁, m₁, k₁, h₁⟩ := ih (fun i => ns i.castSucc) (by omega)
    obtain ⟨ci, ai, mi, ki, hi⟩ := hI w s (∑ i : Fin k, ns i.castSucc) (ns (Fin.last k)) hs
      (by omega)
    refine ⟨mstepC c ci s _ _, ?_, ?_, ?_, mstep_unif ns c ci h₁ hi⟩
    · have a0 : Circuit.MaxArity ([] : Circuit (Word w)) 8 := fun g hg => by simp at hg
      refine maxArity_append ?_ (maxArity_mono (copyC_arity _) (by norm_num))
      refine maxArity_append (maxArity_mono (copyC_arity _) (by norm_num)) ?_
      refine maxArity_append (shiftC_arity a₁ _) ?_
      refine maxArity_append (maxArity_mono (copyC_arity _) (by norm_num)) ?_
      refine maxArity_append (shiftC_arity a0 _) ?_
      refine maxArity_append (maxArity_mono (copyC_arity _) (by norm_num)) ?_
      exact maxArity_append (maxArity_mono (copyC_arity _) (by norm_num)) (shiftC_arity ai _)
    · have m0 : Circuit.MaxSample ([] : Circuit (Word w)) (2 ^ w) := fun g hg => by simp at hg
      have hd := fun l => maxSample_of_det (c := (copyC l : Circuit (Word w)))
        (Nat.one_le_two_pow (n := w)) (copyC_det l)
      refine maxSample_append ?_ (hd _)
      refine maxSample_append (hd _) ?_
      refine maxSample_append (shiftC_sample m₁ _) ?_
      refine maxSample_append (hd _) ?_
      refine maxSample_append (shiftC_sample m0 _) ?_
      refine maxSample_append (hd _) ?_
      exact maxSample_append (hd _) (shiftC_sample mi _)
    · rw [cost_append, stepC_cost, copyC_cost, copyDown_length, cost_nil, cost_snoc]
      have h4 : 6 ≤ (2 : ℕ) ^ 1002 :=
        calc 6 ≤ 2 ^ 3 := by norm_num
          _ ≤ 2 ^ 1002 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
      rw [pow_succ] at k₁ ⊢
      generalize ∑ i : Fin k, ns i.castSucc = N at *
      generalize ns (Fin.last k) = m at *
      generalize ∑ i : Fin k, (k - (i : ℕ)) * ns i.castSucc = S at *
      generalize (2 : ℕ) ^ 1002 = K at *
      have k₁' : c.cost ≤ 2 * (K * (s * S)) := by
        rw [show 2 * (K * (s * S)) = K * 2 * s * S by ring]; exact k₁
      have ki' : ci.cost ≤ K * (s * (N + m)) := by
        rw [show K * (s * (N + m)) = K * s * (N + m) by ring]; exact ki
      have h5 : 6 * (s * (N + m)) ≤ K * (s * (N + m)) := Nat.mul_le_mul_right _ h4
      rw [show K * 2 * s * (S + (N + m)) = 2 * (K * (s * S)) + 2 * (K * (s * (N + m))) by ring]
      omega

theorem intersperse_multi_of_inter (hI : InterStmt) (w s k : ℕ) (ns : Fin k → ℕ) (hs : 0 < s)
    (hn : ∑ i, ns i < 2 ^ w) :
    ∃ c : Circuit (Word w), c.MaxArity 8 ∧ c.MaxSample (2 ^ w) ∧
      c.cost ≤ 2 ^ 1003 * s * ∑ i : Fin k, (k - (i : ℕ)) * ns i ∧
      ∀ (x y : Fin (∑ i, ns i) → Rec w s),
        uprob (fun ω : ((i : Fin k) → Equiv.Perm (Fin (ns i))) × c.Tape =>
            OptShuffle.output c ω.2 (x ∘ OptShuffle.multiBlockPerm ns ω.1) = y) =
          uprob (fun π : Equiv.Perm (Fin (∑ i, ns i)) => x ∘ π = y) :=
  multi_rec hI w s hs k ns hn

theorem intersperse_multi_of_dist (hdist : DistStmt) (w s k : ℕ) (ns : Fin k → ℕ) (hs : 0 < s)
    (hn : ∑ i, ns i < 2 ^ w) :
    ∃ c : Circuit (Word w), c.MaxArity 8 ∧ c.MaxSample (2 ^ w) ∧
      c.cost ≤ 2 ^ 1003 * s * ∑ i : Fin k, (k - (i : ℕ)) * ns i ∧
      ∀ (x y : Fin (∑ i, ns i) → Rec w s),
        uprob (fun ω : ((i : Fin k) → Equiv.Perm (Fin (ns i))) × c.Tape =>
            OptShuffle.output c ω.2 (x ∘ OptShuffle.multiBlockPerm ns ω.1) = y) =
          uprob (fun π : Equiv.Perm (Fin (∑ i, ns i)) => x ∘ π = y) :=
  intersperse_multi_of_inter (fun w s n₀ n₁ hs hn => intersperse_of_dist hdist w s n₀ n₁ hs hn)
    w s k ns hs hn

end OptShuffleAux

open OblivCircuit OptShuffle

theorem solution (w s k : ℕ) (ns : Fin k → ℕ) (hs : 0 < s) (hn : ∑ i, ns i < 2 ^ w) :
    ∃ c : Circuit (Word w), c.MaxArity 8 ∧ c.MaxSample (2 ^ w) ∧
      c.cost ≤ 2 ^ 1003 * s * ∑ i : Fin k, (k - (i : ℕ)) * ns i ∧
      ∀ (x y : Fin (∑ i, ns i) → Rec w s),
        uprob (fun ω : ((i : Fin k) → Equiv.Perm (Fin (ns i))) × c.Tape =>
            output c ω.2 (x ∘ multiBlockPerm ns ω.1) = y) =
          uprob (fun π : Equiv.Perm (Fin (∑ i, ns i)) => x ∘ π = y) :=
  OptShuffleAux.intersperse_multi_of_dist OptCompact.distribution w s k ns hs hn
