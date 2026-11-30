-- Prove2me | solution 1 for HypergraphUnreliability.FPRAS.Discrete.sample_unbiased
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T17:20:41.935411+00:00
-- url     : https://prove2.me/submissions/5289ca1e-8fdc-4466-8fd2-8fbcb63ebc20

import Mathlib
import Definitions.hex_91.hex_d9.Def_HypergraphUnreliability_FPRAS_DiscreteSampler

noncomputable section

open scoped BigOperators Classical

namespace HypergraphUnreliability.FPRAS.A1

open HypergraphUnreliability.FPRAS

/-! ### Expectation over a stream of fair bits -/

def bcons (b : Bool) (ν : ℕ → Bool) : ℕ → Bool := fun i => if i = 0 then b else ν (i - 1)

def shift (o : ℕ) (ν : ℕ → Bool) : ℕ → Bool := fun i => ν (o + i)

def prepend (a : ℕ) (ν₁ ν₂ : ℕ → Bool) : ℕ → Bool := fun i => if i < a then ν₁ i else ν₂ (i - a)

def ex : ℕ → ((ℕ → Bool) → ℝ) → ℝ
  | 0, f => f (fun _ => false)
  | k + 1, f => (ex k (fun ν => f (bcons false ν)) + ex k (fun ν => f (bcons true ν))) / 2

lemma ex_succ (k : ℕ) (f : (ℕ → Bool) → ℝ) :
    ex (k + 1) f = (ex k (fun ν => f (bcons false ν)) + ex k (fun ν => f (bcons true ν))) / 2 := rfl

lemma ex_const (k : ℕ) (c : ℝ) : ex k (fun _ => c) = c := by
  induction k with
  | zero => rfl
  | succ k ih => rw [ex_succ, ih]; ring

lemma ex_add (k : ℕ) (f g : (ℕ → Bool) → ℝ) : ex k (fun ν => f ν + g ν) = ex k f + ex k g := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih => rw [ex_succ, ex_succ, ex_succ, ih, ih]; ring

lemma ex_sum {ι : Type} (s : Finset ι) (k : ℕ) (f : ι → (ℕ → Bool) → ℝ) :
    ex k (fun ν => ∑ i ∈ s, f i ν) = ∑ i ∈ s, ex k (f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using ex_const k 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [ex_add, ih]

lemma tapeBit_cons {T : ℕ} (b : Bool) (ω : Fin T → Bool) :
    tapeBit (Fin.cons b ω : Fin (T + 1) → Bool) = bcons b (tapeBit ω) := by
  funext i
  unfold tapeBit bcons
  rcases i with _ | i
  · simp
  · by_cases h : i < T
    · simp [h, Fin.cons]
    · simp [h]

lemma sum_fin_succ_fun (T : ℕ) (F : (Fin (T + 1) → Bool) → ℝ) :
    ∑ ω, F ω = ∑ ω' : Fin T → Bool, F (Fin.cons false ω') + ∑ ω' : Fin T → Bool, F (Fin.cons true ω') := by
  rw [← (Fin.consEquiv (fun _ : Fin (T + 1) => Bool)).sum_comp, Fintype.sum_prod_type,
    Fintype.sum_bool, add_comm]
  rfl

lemma fairExpect_eq_ex (T : ℕ) (f : (ℕ → Bool) → ℝ) :
    fairExpect T (fun ω => f (tapeBit ω)) = ex T f := by
  induction T generalizing f with
  | zero =>
    unfold fairExpect
    simp only [pow_zero, div_one]
    rw [Fintype.sum_unique]
    show _ = f _
    exact congrArg f (funext fun i => by simp [tapeBit])
  | succ T ih =>
    unfold fairExpect at *
    rw [ex_succ, ← ih, ← ih, sum_fin_succ_fun]
    simp only [tapeBit_cons]
    rw [pow_succ]
    ring

lemma shift_bcons (o : ℕ) (b : Bool) (ν : ℕ → Bool) : shift (o + 1) (bcons b ν) = shift o ν := by
  funext i; simp [shift, bcons]

lemma ex_shift (o k : ℕ) (g : (ℕ → Bool) → ℝ) : ex (o + k) (fun ν => g (shift o ν)) = ex k g := by
  induction o generalizing g with
  | zero =>
    simp only [Nat.zero_add]
    congr 1
    funext ν; congr 1
    funext i; simp [shift]
  | succ o ih =>
    rw [show o + 1 + k = (o + k) + 1 by omega, ex_succ]
    simp only [shift_bcons]
    rw [ih]; ring

lemma prepend_bcons (a : ℕ) (b : Bool) (ν₁ ν₂ : ℕ → Bool) :
    prepend (a + 1) (bcons b ν₁) ν₂ = bcons b (prepend a ν₁ ν₂) := by
  funext i
  unfold prepend bcons
  rcases i with _ | i
  · simp
  · simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    by_cases h : i < a
    · simp [h]
    · simp [h, show ¬ i + 1 < a + 1 by omega]

lemma ex_split (a k : ℕ) (f : (ℕ → Bool) → ℝ) :
    ex (a + k) f = ex a (fun ν₁ => ex k (fun ν₂ => f (prepend a ν₁ ν₂))) := by
  induction a generalizing f with
  | zero =>
    simp only [Nat.zero_add]
    show ex k f = ex k (fun ν₂ => f (prepend 0 (fun _ => false) ν₂))
    congr 1
  | succ a ih =>
    rw [show a + 1 + k = (a + k) + 1 by omega, ex_succ, ih, ih, ex_succ]
    simp only [prepend_bcons]

lemma bitsValue_bcons (b : Bool) (ν : ℕ → Bool) (q : ℕ) :
    bitsValue (bcons b ν) 0 (q + 1) = (if b then 2 ^ q else 0) + bitsValue ν 0 q := by
  unfold bitsValue
  rw [Finset.sum_range_succ', add_comm]
  congr 1
  · simp only [bcons, Nat.zero_add, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    exact Finset.sum_congr rfl (fun i _ => by rw [show q - (i + 1) = q - 1 - i by omega])

lemma ex_bitsValue (q : ℕ) (G : ℕ → ℝ) :
    ex q (fun ν => G (bitsValue ν 0 q)) = (∑ J ∈ Finset.range (2 ^ q), G J) / 2 ^ q := by
  induction q generalizing G with
  | zero => simp [ex, bitsValue]
  | succ q ih =>
    rw [ex_succ]
    simp only [bitsValue_bcons, Bool.false_eq_true, ↓reduceIte, zero_add]
    rw [ih, ih (fun J => G (2 ^ q + J))]
    rw [pow_succ, mul_two, Finset.sum_range_add]
    rw [pow_succ]
    field_simp

lemma ex_threshold (Q k : ℕ) (hk : k ≤ 2 ^ Q) (h : Bool → ℝ) :
    ex Q (fun ν => h (decide (k ≤ bitsValue ν 0 Q))) =
      ((k : ℝ) / 2 ^ Q) * h false + (1 - (k : ℝ) / 2 ^ Q) * h true := by
  rw [ex_bitsValue (G := fun J => h (decide (k ≤ J)))]
  obtain ⟨d, hd⟩ : ∃ d, 2 ^ Q = k + d := ⟨2 ^ Q - k, by omega⟩
  rw [hd, Finset.sum_range_add]
  have h1 : ∑ J ∈ Finset.range k, h (decide (k ≤ J)) = k * h false := by
    rw [Finset.sum_congr rfl (g := fun _ => h false)]
    · simp
    · intro J hJ; simp at hJ; simp [show ¬ k ≤ J by omega]
  have h2 : ∑ J ∈ Finset.range d, h (decide (k ≤ k + J)) = d * h true := by
    simp
  rw [h1, h2]
  have hR : (2:ℝ) ^ Q = k + d := by exact_mod_cast hd
  rw [hR]
  have hpos : (0 : ℝ) < ((k + d : ℕ) : ℝ) := by
    have : (0:ℝ) < 2 ^ Q := by positivity
    rw [← hd]; exact_mod_cast this
  push_cast at hpos ⊢
  field_simp
  ring


/-! ### The protected chain as a sequential run -/

lemma shift_prepend (a : ℕ) (ν₁ ν₂ : ℕ → Bool) : shift a (prepend a ν₁ ν₂) = ν₂ := by
  funext i; simp [shift, prepend]

lemma bitsValue_prepend (a : ℕ) (ν₁ ν₂ : ℕ → Bool) :
    bitsValue (prepend a ν₁ ν₂) 0 a = bitsValue ν₁ 0 a := by
  unfold bitsValue
  apply Finset.sum_congr rfl
  intro i hi
  simp at hi
  simp [prepend, hi]

lemma bitsValue_shift (ω : ℕ → Bool) (o j q : ℕ) : bitsValue ω (o + j) q = bitsValue (shift o ω) j q := by
  unfold bitsValue shift
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.add_assoc]

variable (x : RawInstance)

open Discrete LabeledHypergraph

/-- The step with the drawn value replaced by the ring bit. -/
def stepB (w : VertexPair x.n) (st : MarkedState x.n × ℚ) (e : Fin x.edges.length) (c : Bool)
    (ring : Bool) : MarkedState x.n × ℚ :=
  if x.hypergraph.IsKilling w st.1 e c then (st.1, st.2 * y x e)
  else if ring then (x.hypergraph.contract st.1 e c, st.2) else st

lemma stepState_eq (w : VertexPair x.n) (st : MarkedState x.n × ℚ) (e : Fin x.edges.length)
    (c : Bool) (J : ℕ) : stepState x w st e c J = stepB x w st e c (decide (keep x e ≤ J)) := by
  unfold stepState stepB
  by_cases h1 : x.hypergraph.IsKilling w st.1 e c
  · simp [h1]
  · by_cases h2 : keep x e ≤ J <;> simp [h1, h2]

def seqRun (w : VertexPair x.n) : List (Fin x.edges.length × Bool) → (ℕ → Bool) →
    MarkedState x.n × ℚ → MarkedState x.n × ℚ
  | [], _, st => st
  | (e, c) :: evs, ν, st => seqRun w evs (shift (Q x) ν) (stepState x w st e c (bitsValue ν 0 (Q x)))

def yR (e : Fin x.edges.length) : ℝ := ((y x e : ℚ) : ℝ)

def VP (w : VertexPair x.n) (g : MarkedState x.n × ℚ → ℝ) :
    List (Fin x.edges.length × Bool) → MarkedState x.n × ℚ → ℝ
  | [], st => g st
  | (e, c) :: evs, st => yR x e * VP w g evs (stepB x w st e c false) +
      (1 - yR x e) * VP w g evs (stepB x w st e c true)

lemma keep_le (e : Fin x.edges.length) : keep x e ≤ 2 ^ Q x := Nat.findGreatest_le _

lemma ex_seqRun (w : VertexPair x.n) (g : MarkedState x.n × ℚ → ℝ) (r : ℕ) :
    ∀ (evs : List (Fin x.edges.length × Bool)) (st : MarkedState x.n × ℚ),
      ex (evs.length * Q x + r) (fun ν => g (seqRun x w evs ν st)) = VP x w g evs st
  | [], st => by simp [seqRun, VP, ex_const]
  | (e, c) :: evs, st => by
    rw [List.length_cons, show (evs.length + 1) * Q x + r = Q x + (evs.length * Q x + r) by ring,
      ex_split]
    simp only [seqRun, shift_prepend, bitsValue_prepend]
    simp only [ex_seqRun w g r evs, stepState_eq]
    rw [ex_threshold (Q x) (keep x e) (keep_le x e) (fun b => VP x w g evs (stepB x w st e c b))]
    simp only [VP, yR, y]
    push_cast
    ring

/-! ### From the nested folds of `runChain` to one sequential run -/

def evs3 : List (Fin x.edges.length × Bool × ℕ) :=
  (List.range (L x)).flatMap (fun s => (List.finRange x.edges.length).flatMap (fun e =>
    ([false, true] : List Bool).map (fun c => (e, c, s * (2 * m x) + 2 * e.val + c.toNat))))

lemma foldl_flatMap' {α β γ : Type} (l : List α) (f : α → List β) (g : γ → β → γ) (init : γ) :
    (l.flatMap f).foldl g init = l.foldl (fun acc a => (f a).foldl g acc) init := by
  induction l generalizing init with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, List.foldl_append, ih]

lemma runChain_eq (w : VertexPair x.n) (ω : ℕ → Bool) (off : ℕ) :
    runChain x w ω off = (evs3 x).foldl
      (fun st t => stepState x w st t.1 t.2.1 (draw x ω off t.2.2)) (MarkedState.init, 1) := by
  unfold runChain evs3
  rw [foldl_flatMap']
  congr 1
  funext st s
  unfold Discrete.round
  rw [foldl_flatMap']
  simp

lemma range_blocks (a b : ℕ) :
    (List.range a).flatMap (fun s => (List.range b).map (fun t => s * b + t)) = List.range (a * b) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [List.range_succ, List.flatMap_append, ih, Nat.succ_mul, List.range_add]
    simp

lemma finRange_map_val (n : ℕ) : (List.finRange n).map Fin.val = List.range n :=
  List.ext_getElem (by simp) (fun i h1 h2 => by simp)

lemma evs3_idx : (evs3 x).map (fun t => t.2.2) = List.range (L x * (2 * m x)) := by
  rw [← range_blocks]
  unfold evs3
  rw [List.map_flatMap]
  congr 1
  funext s
  rw [List.map_flatMap]
  have h2 := range_blocks (m x) 2
  have : (List.range (2 * m x)).map (fun t => s * (2 * m x) + t) =
      ((List.range (m x)).flatMap (fun e => (List.range 2).map (fun t => e * 2 + t))).map
        (fun t => s * (2 * m x) + t) := by rw [h2, Nat.mul_comm (m x) 2]
  rw [this, List.map_flatMap]
  unfold m
  rw [← finRange_map_val x.edges.length, List.flatMap_map]
  congr 1
  funext e
  simp [List.range_succ]
  constructor <;> ring


lemma foldl_seq (w : VertexPair x.n) (ω : ℕ → Bool) (off : ℕ) :
    ∀ (l : List (Fin x.edges.length × Bool × ℕ)) (p : ℕ) (st : MarkedState x.n × ℚ),
      l.map (fun t => t.2.2) = (List.range l.length).map (fun k => p + k) →
      l.foldl (fun st t => stepState x w st t.1 t.2.1 (draw x ω off t.2.2)) st =
        seqRun x w (l.map (fun t => (t.1, t.2.1))) (shift (off + p * Q x) ω) st
  | [], p, st, _ => rfl
  | (e, c, i) :: l, p, st, h => by
    rw [List.length_cons, List.range_succ_eq_map] at h
    simp only [List.map_cons, List.map_map, List.cons.injEq] at h
    obtain ⟨hi, hl⟩ := h
    have hl' : l.map (fun t => t.2.2) = (List.range l.length).map (fun k => (p + 1) + k) := by
      rw [hl]; congr 1; funext k; simp; omega
    rw [List.foldl_cons, List.map_cons, foldl_seq w ω off l (p + 1) _ hl']
    simp only [seqRun]
    congr 1
    · funext k; simp [shift]; ring_nf
    · congr 1
      rw [draw, hi, Nat.add_zero, ← bitsValue_shift ω (off + p * Q x) 0, Nat.add_zero]

def evs : List (Fin x.edges.length × Bool) := (evs3 x).map (fun t => (t.1, t.2.1))

lemma evs_length : (evs x).length = L x * (2 * m x) := by
  have := congrArg List.length (evs3_idx x)
  simp only [List.length_map, List.length_range] at this
  simp [evs, this]

def gT (st : MarkedState x.n × ℚ) : ℝ := ((st.2 / ((MarkedState.K st.1).choose 2 : ℕ) : ℚ) : ℝ)

lemma pairValue_eq (w : VertexPair x.n) (ω : ℕ → Bool) (o : ℕ) :
    ((pairValue x w ω o : ℚ) : ℝ) = gT x (seqRun x w (evs x) (shift o ω) (MarkedState.init, 1)) := by
  unfold pairValue gT
  rw [runChain_eq, foldl_seq x w ω o (evs3 x) 0]
  · simp [evs]
  · rw [evs3_idx]
    have := congrArg List.length (evs3_idx x)
    simp only [List.length_map, List.length_range] at this
    simp [this]

lemma ex_pair (w : VertexPair x.n) (o r : ℕ) :
    ex (o + (chainBits x + r)) (fun ν => ((pairValue x w ν o : ℚ) : ℝ)) =
      VP x w (gT x) (evs x) (MarkedState.init, 1) := by
  simp only [pairValue_eq]
  rw [ex_shift (g := fun ν => gT x (seqRun x w (evs x) ν (MarkedState.init, 1)))]
  rw [show chainBits x = (evs x).length * Q x by rw [evs_length]; rfl]
  exact ex_seqRun x w (gT x) r (evs x) _


/-! ### The plain chain and the likelihood identity -/

def expP : List (Fin x.edges.length × Bool) → (List Bool → ℝ) → ℝ
  | [], F => F []
  | (e, _) :: evs, F => yR x e * expP evs (fun R => F (false :: R)) +
      (1 - yR x e) * expP evs (fun R => F (true :: R))

def plainRun : List (Fin x.edges.length × Bool) → List Bool → MarkedState x.n → MarkedState x.n
  | [], _, st => st
  | (e, c) :: evs, R, st =>
      plainRun evs R.tail (if R.headD false then x.hypergraph.contract st e c else st)

lemma plainRun_cons_false (e : Fin x.edges.length) (c : Bool) (evs : List (Fin x.edges.length × Bool))
    (R : List Bool) (st : MarkedState x.n) :
    plainRun x ((e, c) :: evs) (false :: R) st = plainRun x evs R st := rfl

lemma plainRun_cons_true (e : Fin x.edges.length) (c : Bool) (evs : List (Fin x.edges.length × Bool))
    (R : List Bool) (st : MarkedState x.n) :
    plainRun x ((e, c) :: evs) (true :: R) st = plainRun x evs R (x.hypergraph.contract st e c) := rfl

lemma expP_congr (evs : List (Fin x.edges.length × Bool)) (F G : List Bool → ℝ)
    (h : ∀ R, F R = G R) : expP x evs F = expP x evs G := by
  have : F = G := funext h
  rw [this]

lemma expP_zero : ∀ (evs : List (Fin x.edges.length × Bool)), expP x evs (fun _ => 0) = 0
  | [] => rfl
  | (e, c) :: evs => by simp [expP, expP_zero evs]

lemma expP_add : ∀ (evs : List (Fin x.edges.length × Bool)) (F G : List Bool → ℝ),
    expP x evs (fun R => F R + G R) = expP x evs F + expP x evs G
  | [], F, G => rfl
  | (e, c) :: evs, F, G => by
    simp only [expP]
    rw [expP_add evs (fun R => F (false :: R)), expP_add evs (fun R => F (true :: R))]
    ring

lemma expP_sum {ι : Type} (s : Finset ι) (evs : List (Fin x.edges.length × Bool))
    (F : ι → List Bool → ℝ) : expP x evs (fun R => ∑ i ∈ s, F i R) = ∑ i ∈ s, expP x evs (F i) := by
  induction s using Finset.induction_on with
  | empty => simpa using expP_zero x evs
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [expP_add, ih]

lemma reps_contract_subset (st : MarkedState x.n) (e : Fin x.edges.length) (c : Bool) :
    MarkedState.reps (x.hypergraph.contract st e c) ⊆ MarkedState.reps st := by
  intro v hv
  obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hv
  simp only [contract]
  split_ifs with h
  · have hm := headOf_mem (x.hypergraph.endpoints st e) ⟨_, h⟩ c
    obtain ⟨z, -, hz⟩ := Finset.mem_image.mp hm
    rw [← hz]
    exact Finset.mem_image.mpr ⟨z, Finset.mem_univ _, rfl⟩
  · exact Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩

lemma reps_plainRun_subset : ∀ (evs : List (Fin x.edges.length × Bool)) (R : List Bool)
    (st : MarkedState x.n), MarkedState.reps (plainRun x evs R st) ⊆ MarkedState.reps st
  | [], R, st => le_rfl
  | (e, c) :: evs, R, st => by
    simp only [plainRun]
    refine (reps_plainRun_subset evs _ _).trans ?_
    split_ifs
    · exact reps_contract_subset x st e c
    · exact le_rfl

lemma contract_of_not_nonloop (st : MarkedState x.n) (e : Fin x.edges.length) (c : Bool)
    (h : ¬ x.hypergraph.IsNonloop st e) : x.hypergraph.contract st e c = st := by
  apply Subtype.ext
  funext v
  simp only [contract]
  split_ifs with hv
  · have hle : (x.hypergraph.endpoints st e).card ≤ 1 := by
      unfold IsNonloop at h; omega
    exact Finset.card_le_one.mp hle _ (headOf_mem _ _ c) _ hv
  · rfl

lemma subset_reps_contract (w : VertexPair x.n) (st : MarkedState x.n) (e : Fin x.edges.length)
    (c : Bool) (hw : w.1 ⊆ MarkedState.reps st) (hk : ¬ x.hypergraph.IsKilling w st e c) :
    w.1 ⊆ MarkedState.reps (x.hypergraph.contract st e c) := by
  by_cases hn : x.hypergraph.IsNonloop st e
  · by_contra hc
    exact hk ⟨hn, hc⟩
  · rw [contract_of_not_nonloop x st e c hn]; exact hw

def phi (s : MarkedState x.n) : ℝ := (((MarkedState.K s).choose 2 : ℕ) : ℝ)⁻¹

def gw (w : VertexPair x.n) (s : MarkedState x.n) : ℝ :=
  if w.1 ⊆ MarkedState.reps s then phi x s else 0

lemma likelihood (w : VertexPair x.n) : ∀ (evs : List (Fin x.edges.length × Bool))
    (st : MarkedState x.n × ℚ), w.1 ⊆ MarkedState.reps st.1 →
      VP x w (gT x) evs st = (st.2 : ℝ) * expP x evs (fun R => gw x w (plainRun x evs R st.1))
  | [], st, hst => by
    simp [VP, expP, plainRun, gT, gw, phi, hst, div_eq_mul_inv]
  | (e, c) :: evs, st, hst => by
    simp only [VP, expP, plainRun_cons_false, plainRun_cons_true]
    by_cases hk : x.hypergraph.IsKilling w st.1 e c
    · have hb : ∀ b, stepB x w st e c b = (st.1, st.2 * y x e) := by
        intro b; simp [stepB, hk]
      rw [hb, hb, likelihood w evs (st.1, st.2 * y x e) hst]
      have hz : expP x evs (fun R => gw x w (plainRun x evs R (x.hypergraph.contract st.1 e c))) = 0 := by
        rw [← expP_zero x evs]
        apply expP_congr
        intro R
        unfold gw
        rw [if_neg]
        intro hsub
        exact hk.2 (hsub.trans (reps_plainRun_subset x evs R _))
      rw [hz, yR]
      push_cast
      ring
    · have hf : stepB x w st e c false = st := by simp [stepB, hk]
      have ht : stepB x w st e c true = (x.hypergraph.contract st.1 e c, st.2) := by
        simp [stepB, hk]
      rw [hf, ht, likelihood w evs _ hst,
        likelihood w evs (x.hypergraph.contract st.1 e c, st.2) (subset_reps_contract x w st.1 e c hst hk)]
      ring

/-! ### Summing over the protected pairs -/

lemma count_pairs (R : Finset (Fin x.n)) :
    ∑ a : Fin x.n, ∑ b : Fin x.n, (if a < b ∧ a ∈ R ∧ b ∈ R then (1 : ℝ) else 0) =
      ((R.card.choose 2 : ℕ) : ℝ) := by
  have h1 : ∀ a : Fin x.n, ∑ b : Fin x.n, (if a < b ∧ a ∈ R ∧ b ∈ R then (1 : ℝ) else 0) =
      if a ∈ R then ∑ b ∈ R, (if a < b then (1 : ℝ) else 0) else 0 := by
    intro a
    by_cases ha : a ∈ R
    · rw [if_pos ha, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ R)]
      rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
      rw [Finset.sum_eq_zero (s := Finset.univ.filter (fun b => b ∉ R)), add_zero]
      · apply Finset.sum_congr rfl
        intro b hb
        by_cases hab : a < b <;> simp [hab, ha, hb]
      · intro b hb
        simp at hb
        simp [hb]
    · rw [if_neg ha]
      apply Finset.sum_eq_zero
      intro b _
      simp [ha]
  simp only [h1]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  set A := ∑ a ∈ R, ∑ b ∈ R, (if a < b then (1 : ℝ) else 0)
  have hB : ∑ a ∈ R, ∑ b ∈ R, (if b < a then (1 : ℝ) else 0) = A := Finset.sum_comm
  have hsum : ∀ a b : Fin x.n, (if a < b then (1 : ℝ) else 0) + (if b < a then 1 else 0) +
      (if a = b then 1 else 0) = 1 := by
    intro a b
    rcases lt_trichotomy a b with h | h | h
    · simp [h, h.ne, not_lt.mpr h.le]
    · simp [h]
    · simp [h, h.ne', not_lt.mpr h.le]
  have htot : A + A + (R.card : ℝ) = (R.card : ℝ) * R.card := by
    have : ∑ a ∈ R, ∑ b ∈ R, ((if a < b then (1 : ℝ) else 0) + (if b < a then 1 else 0) +
        (if a = b then 1 else 0)) = (R.card : ℝ) * R.card := by
      simp only [hsum]; simp
    rw [← this]
    simp only [Finset.sum_add_distrib]
    rw [hB]
    congr 1
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro a ha
    rw [Finset.sum_ite_eq R a]
    simp [ha]
  rw [Nat.cast_choose_two]
  linarith

lemma pair_sum (s : MarkedState x.n) :
    ∑ a : Fin x.n, ∑ b : Fin x.n,
      (if h : a < b then gw x ⟨{a, b}, Finset.card_pair (ne_of_lt h)⟩ s else 0) =
      if 2 ≤ MarkedState.K s then 1 else 0 := by
  have h1 : ∀ a b : Fin x.n, (if h : a < b then gw x ⟨{a, b}, Finset.card_pair (ne_of_lt h)⟩ s else 0) =
      (if a < b ∧ a ∈ MarkedState.reps s ∧ b ∈ MarkedState.reps s then (1 : ℝ) else 0) * phi x s := by
    intro a b
    by_cases hab : a < b
    · simp only [dif_pos hab, gw, Finset.insert_subset_iff, Finset.singleton_subset_iff]
      by_cases hc : a ∈ MarkedState.reps s ∧ b ∈ MarkedState.reps s
      · simp [hc, hab]
      · simp [hc, hab]
    · simp [hab]
  simp only [h1, ← Finset.sum_mul]
  rw [count_pairs]
  unfold phi MarkedState.K
  by_cases hK : 2 ≤ (MarkedState.reps s).card
  · rw [if_pos hK]
    apply mul_inv_cancel₀
    have : (MarkedState.reps s).card.choose 2 ≠ 0 := by
      rw [Ne, Nat.choose_eq_zero_iff]; omega
    exact_mod_cast this
  · rw [if_neg hK]
    have : (MarkedState.reps s).card.choose 2 = 0 := by
      rw [Nat.choose_eq_zero_iff]; omega
    simp [this]


/-! ### The final partition of the plain chain -/

def rungSet : List (Fin x.edges.length × Bool) → List Bool → Finset (Fin x.edges.length)
  | [], _ => ∅
  | (e, _) :: evs, R => if R.headD false then insert e (rungSet evs R.tail) else rungSet evs R.tail

def rel (A : Finset (Fin x.edges.length)) (u v : Fin x.n) : Prop :=
  ∃ e ∈ A, u ∈ x.hypergraph.inc e ∧ v ∈ x.hypergraph.inc e

def Inv (A : Finset (Fin x.edges.length)) (st : MarkedState x.n) : Prop :=
  (∀ e ∈ A, ∀ u ∈ x.hypergraph.inc e, ∀ v ∈ x.hypergraph.inc e, st.1 u = st.1 v) ∧
    (∀ u v, st.1 u = st.1 v → Relation.EqvGen (rel x A) u v)

lemma rel_mono {A B : Finset (Fin x.edges.length)} (h : A ⊆ B) {u v : Fin x.n}
    (huv : Relation.EqvGen (rel x A) u v) : Relation.EqvGen (rel x B) u v := by
  induction huv with
  | rel a b hr =>
    obtain ⟨e, he, ha, hb⟩ := hr
    exact Relation.EqvGen.rel _ _ ⟨e, h he, ha, hb⟩
  | refl a => exact Relation.EqvGen.refl a
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih1 ih2 => exact ih1.trans _ _ _ ih2

lemma inv_init : Inv x ∅ MarkedState.init := by
  refine ⟨fun e he => by simp at he, fun u v h => ?_⟩
  have : u = v := h
  subst this
  exact Relation.EqvGen.refl u

lemma contract_apply (st : MarkedState x.n) (e : Fin x.edges.length) (c : Bool) (v : Fin x.n) :
    (x.hypergraph.contract st e c).1 v =
      if hv : st.1 v ∈ x.hypergraph.endpoints st e then
        headOf (x.hypergraph.endpoints st e) ⟨_, hv⟩ c else st.1 v := rfl

lemma contract_congr (st : MarkedState x.n) (e : Fin x.edges.length) (c : Bool) {u v : Fin x.n}
    (h : st.1 u = st.1 v) : (x.hypergraph.contract st e c).1 u = (x.hypergraph.contract st e c).1 v := by
  rw [contract_apply, contract_apply]
  simp only [h]

lemma inv_contract {A : Finset (Fin x.edges.length)} {st : MarkedState x.n} (hI : Inv x A st)
    (e : Fin x.edges.length) (c : Bool) : Inv x (insert e A) (x.hypergraph.contract st e c) := by
  obtain ⟨h1, h2⟩ := hI
  have hsub : A ⊆ insert e A := Finset.subset_insert e A
  refine ⟨fun e' he' u hu v hv => ?_, fun u v huv => ?_⟩
  · rcases Finset.mem_insert.mp he' with rfl | he'
    · have hu' : st.1 u ∈ x.hypergraph.endpoints st e' := Finset.mem_image_of_mem _ hu
      have hv' : st.1 v ∈ x.hypergraph.endpoints st e' := Finset.mem_image_of_mem _ hv
      rw [contract_apply, contract_apply, dif_pos hu', dif_pos hv']
    · exact contract_congr x st e c (h1 e' he' u hu v hv)
  · rw [contract_apply, contract_apply] at huv
    by_cases hu : st.1 u ∈ x.hypergraph.endpoints st e <;>
      by_cases hv : st.1 v ∈ x.hypergraph.endpoints st e
    · obtain ⟨a, ha, hau⟩ := Finset.mem_image.mp hu
      obtain ⟨b, hb, hbv⟩ := Finset.mem_image.mp hv
      have hua : Relation.EqvGen (rel x (insert e A)) u a :=
        rel_mono x hsub (h2 u a hau.symm)
      have hbv' : Relation.EqvGen (rel x (insert e A)) b v := rel_mono x hsub (h2 b v hbv)
      have hab : Relation.EqvGen (rel x (insert e A)) a b :=
        Relation.EqvGen.rel _ _ ⟨e, Finset.mem_insert_self e A, ha, hb⟩
      exact (hua.trans _ _ _ hab).trans _ _ _ hbv'
    · rw [dif_pos hu, dif_neg hv] at huv
      exact absurd (huv ▸ headOf_mem _ _ c) hv
    · rw [dif_neg hu, dif_pos hv] at huv
      exact absurd (huv.symm ▸ headOf_mem _ _ c) hu
    · rw [dif_neg hu, dif_neg hv] at huv
      exact rel_mono x hsub (h2 u v huv)

lemma inv_plainRun : ∀ (evs : List (Fin x.edges.length × Bool)) (R : List Bool)
    (A : Finset (Fin x.edges.length)) (st : MarkedState x.n), Inv x A st →
      Inv x (A ∪ rungSet x evs R) (plainRun x evs R st)
  | [], R, A, st, h => by simpa [rungSet, plainRun] using h
  | (e, c) :: evs, R, A, st, h => by
    simp only [plainRun, rungSet]
    by_cases hr : R.headD false = true
    · simp only [hr, if_true]
      have := inv_plainRun evs R.tail (insert e A) _ (inv_contract x h e c)
      have heq : insert e A ∪ rungSet x evs R.tail = A ∪ insert e (rungSet x evs R.tail) := by
        ext z; simp only [Finset.mem_union, Finset.mem_insert]; tauto
      rwa [heq] at this
    · simp only [hr]
      exact inv_plainRun evs R.tail A st h

lemma rep_fix' {st : MarkedState x.n} {a : Fin x.n} (ha : a ∈ MarkedState.reps st) : st.1 a = a := by
  obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp ha
  exact st.2 v

lemma K_iff {A : Finset (Fin x.edges.length)} {st : MarkedState x.n} (hI : Inv x A st) :
    2 ≤ MarkedState.K st ↔ x.hypergraph.Disconnected Aᶜ := by
  obtain ⟨h1, h2⟩ := hI
  constructor
  · intro hK
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (show 1 < (MarkedState.reps st).card by
      unfold MarkedState.K at hK; omega)
    refine ⟨MarkedState.block st a, ⟨⟨a, ?_⟩, fun hS => ?_⟩, fun e he hcr => ?_⟩
    · simp [MarkedState.block, rep_fix' x ha]
    · have : b ∈ MarkedState.block st a := hS ▸ Finset.mem_univ b
      simp [MarkedState.block, rep_fix' x hb] at this
      exact hab this.symm
    · have heA : e ∈ A := by simpa using he
      obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := hcr
      rw [Finset.mem_inter] at hu
      rw [Finset.mem_sdiff] at hv
      have := h1 e heA u hu.1 v hv.1
      simp [MarkedState.block] at hu hv
      exact hv.2 (this ▸ hu.2)
  · rintro ⟨S, ⟨⟨u, hu⟩, hS⟩, hno⟩
    by_contra hK
    obtain ⟨v, hv⟩ : ∃ v, v ∉ S := by
      by_contra hall
      push Not at hall
      exact hS (Finset.eq_univ_of_forall hall)
    have hle : (MarkedState.reps st).card ≤ 1 := by unfold MarkedState.K at hK; omega
    have huv : st.1 u = st.1 v :=
      Finset.card_le_one.mp hle _ (Finset.mem_image_of_mem _ (Finset.mem_univ u)) _
        (Finset.mem_image_of_mem _ (Finset.mem_univ v))
    have key : ∀ a b, Relation.EqvGen (rel x A) a b → (a ∈ S ↔ b ∈ S) := by
      intro a b hab
      induction hab with
      | rel a b hr =>
        obtain ⟨e, he, ha, hb⟩ := hr
        have hnc := hno e (by simpa using he)
        constructor
        · intro haS; by_contra hbS
          exact hnc ⟨⟨a, Finset.mem_inter.mpr ⟨ha, haS⟩⟩, ⟨b, Finset.mem_sdiff.mpr ⟨hb, hbS⟩⟩⟩
        · intro hbS; by_contra haS
          exact hnc ⟨⟨b, Finset.mem_inter.mpr ⟨hb, hbS⟩⟩, ⟨a, Finset.mem_sdiff.mpr ⟨ha, haS⟩⟩⟩
      | refl => exact Iff.rfl
      | symm a b _ ih => exact ih.symm
      | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2
    exact hv ((key u v (h2 u v huv)).mp hu)

lemma K_plainRun_iff (evs : List (Fin x.edges.length × Bool)) (R : List Bool) :
    2 ≤ MarkedState.K (plainRun x evs R MarkedState.init) ↔
      x.hypergraph.Disconnected (rungSet x evs R)ᶜ := by
  have := inv_plainRun x evs R ∅ _ (inv_init x)
  rw [Finset.empty_union] at this
  exact K_iff x this


/-! ### The law of the set of edges that never ring -/

def cnt (evs : List (Fin x.edges.length × Bool)) (e : Fin x.edges.length) : ℕ :=
  evs.countP (fun t => t.1 = e)

def Mw (evs : List (Fin x.edges.length × Bool)) (D : Finset (Fin x.edges.length)) : ℝ :=
  ∏ e, (if e ∈ D then yR x e ^ cnt x evs e else 1 - yR x e ^ cnt x evs e)

lemma sum_split (e : Fin x.edges.length) (F : Finset (Fin x.edges.length) → ℝ) :
    ∑ D, F D = ∑ D, (if e ∈ D then 0 else F D + F (insert e D)) := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun D => e ∈ D), Finset.sum_ite,
    Finset.sum_const_zero, zero_add, Finset.sum_add_distrib, add_comm]
  congr 1
  apply Finset.sum_nbij' (fun D => D.erase e) (fun D => insert e D)
  · intro D hD; simp at hD ⊢
  · intro D hD; simp at hD ⊢
  · intro D hD; simp at hD; exact Finset.insert_erase hD
  · intro D hD; simp at hD; exact Finset.erase_insert hD
  · intro D hD; simp at hD; rw [Finset.insert_erase hD]

lemma cnt_cons_self (e : Fin x.edges.length) (c : Bool) (evs : List (Fin x.edges.length × Bool)) :
    cnt x ((e, c) :: evs) e = cnt x evs e + 1 := by
  simp [cnt]

lemma cnt_cons_ne (e e' : Fin x.edges.length) (c : Bool) (evs : List (Fin x.edges.length × Bool))
    (h : e' ≠ e) : cnt x ((e, c) :: evs) e' = cnt x evs e' := by
  simp [cnt, Ne.symm h]

def rest (evs : List (Fin x.edges.length × Bool)) (e : Fin x.edges.length)
    (D : Finset (Fin x.edges.length)) : ℝ :=
  ∏ e' ∈ Finset.univ.erase e, (if e' ∈ D then yR x e' ^ cnt x evs e' else 1 - yR x e' ^ cnt x evs e')

lemma Mw_factor (evs : List (Fin x.edges.length × Bool)) (e : Fin x.edges.length)
    (D : Finset (Fin x.edges.length)) :
    Mw x evs D = (if e ∈ D then yR x e ^ cnt x evs e else 1 - yR x e ^ cnt x evs e) * rest x evs e D :=
  (Finset.mul_prod_erase _ _ (Finset.mem_univ e)).symm

lemma rest_insert (evs : List (Fin x.edges.length × Bool)) (e : Fin x.edges.length)
    (D : Finset (Fin x.edges.length)) : rest x evs e (insert e D) = rest x evs e D := by
  unfold rest
  apply Finset.prod_congr rfl
  intro e' he'
  have hne : e' ≠ e := Finset.ne_of_mem_erase he'
  simp [Finset.mem_insert, hne]

lemma rest_cons (evs : List (Fin x.edges.length × Bool)) (e : Fin x.edges.length) (c : Bool)
    (D : Finset (Fin x.edges.length)) : rest x ((e, c) :: evs) e D = rest x evs e D := by
  unfold rest
  apply Finset.prod_congr rfl
  intro e' he'
  rw [cnt_cons_ne x e e' c evs (Finset.ne_of_mem_erase he')]

lemma d2 : ∀ (evs : List (Fin x.edges.length × Bool)) (G : Finset (Fin x.edges.length) → ℝ),
    expP x evs (fun R => G (rungSet x evs R)ᶜ) = ∑ D, Mw x evs D * G D
  | [], G => by
    simp only [expP, rungSet, Finset.compl_empty]
    rw [Finset.sum_eq_single Finset.univ]
    · simp [Mw, cnt]
    · intro D _ hD
      obtain ⟨e, he⟩ : ∃ e, e ∉ D := by
        by_contra h; push Not at h; exact hD (Finset.eq_univ_of_forall h)
      rw [Mw, Finset.prod_eq_zero (Finset.mem_univ e)]
      · ring
      · simp [he, cnt]
    · simp
  | (e, c) :: evs, G => by
    simp only [expP]
    have h0 : ∀ R, rungSet x ((e, c) :: evs) (false :: R) = rungSet x evs R := fun R => rfl
    have h1 : ∀ R, (rungSet x ((e, c) :: evs) (true :: R))ᶜ = (rungSet x evs R)ᶜ.erase e := by
      intro R; show (insert e (rungSet x evs R))ᶜ = _; rw [Finset.compl_insert]
    simp only [h0, h1]
    rw [d2 evs G, d2 evs (fun D => G (D.erase e)), Finset.mul_sum, Finset.mul_sum]
    rw [sum_split x e (fun D => yR x e * (Mw x evs D * G D)),
      sum_split x e (fun D => (1 - yR x e) * (Mw x evs D * G (D.erase e))),
      sum_split x e (fun D => Mw x ((e, c) :: evs) D * G D), ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro D _
    by_cases he : e ∈ D
    · simp [he]
    · simp only [he, if_false]
      rw [Finset.erase_eq_of_notMem he, Finset.erase_insert he]
      rw [Mw_factor x evs e D, Mw_factor x evs e (insert e D), Mw_factor x _ e D,
        Mw_factor x _ e (insert e D), rest_insert, rest_insert, rest_cons, cnt_cons_self]
      simp only [he, if_false, Finset.mem_insert_self, if_true]
      ring

/-! ### Counting the copies of each edge -/

lemma countP_pairs (e : Fin x.edges.length) (s : ℕ) :
    ∀ l : List (Fin x.edges.length),
      ((l.flatMap (fun e' => ([false, true] : List Bool).map
        (fun c => (e', c, s * (2 * m x) + 2 * e'.val + c.toNat)))).countP (fun t => t.1 = e)) =
        2 * l.count e
  | [] => by simp
  | e' :: l => by
    rw [List.flatMap_cons, List.countP_append, countP_pairs e s l, List.count_cons]
    by_cases h : e' = e
    · subst h; simp; ring
    · simp [h]

lemma cnt_evs (e : Fin x.edges.length) : cnt x (evs x) e = 2 * L x := by
  unfold cnt evs
  rw [List.countP_map]
  unfold evs3
  have : ∀ k : ℕ, ((List.range k).flatMap (fun s => (List.finRange x.edges.length).flatMap
      (fun e' => ([false, true] : List Bool).map
        (fun c => (e', c, s * (2 * m x) + 2 * e'.val + c.toNat))))).countP
        ((fun t => decide (t.1 = e)) ∘ (fun t => (t.1, t.2.1))) = 2 * k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.flatMap_append, List.countP_append, ih]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      have := countP_pairs x e k (List.finRange x.edges.length)
      simp only [Function.comp_def]
      rw [this, List.count_eq_one_of_mem (List.nodup_finRange _) (List.mem_finRange e)]
      ring
  exact this (L x)

lemma Mw_evs (D : Finset (Fin x.edges.length)) :
    Mw x (evs x) D = failureMass (compProb x) D := by
  unfold Mw failureMass
  simp only [cnt_evs]
  rw [Finset.prod_ite]
  congr 1
  · congr 1; ext e; simp
  · congr 1; ext e; simp


/-! ### Assembly -/

lemma ex_dite {P : Prop} [Decidable P] (k : ℕ) (F : P → (ℕ → Bool) → ℝ) :
    ex k (fun ν => if h : P then F h ν else 0) = if h : P then ex k (F h) else 0 := by
  by_cases h : P
  · simp [h]
  · simp [h, ex_const]

lemma expP_dite {P : Prop} [Decidable P] (evs : List (Fin x.edges.length × Bool))
    (F : P → List Bool → ℝ) :
    expP x evs (fun R => if h : P then F h R else 0) = if h : P then expP x evs (F h) else 0 := by
  by_cases h : P
  · simp [h]
  · simp [h, expP_zero]

lemma pair_expect (a b : Fin x.n) (h : a < b) :
    ex (sampleBits x) (fun ν => ((pairValue x ⟨{a, b}, Finset.card_pair (ne_of_lt h)⟩ ν
        (0 + (a.val * x.n + b.val) * chainBits x) : ℚ) : ℝ)) =
      expP x (evs x) (fun R => gw x ⟨{a, b}, Finset.card_pair (ne_of_lt h)⟩
        (plainRun x (evs x) R MarkedState.init)) := by
  have hab : a.val * x.n + b.val + 1 ≤ x.n * x.n := by
    have ha := a.isLt; have hb := b.isLt
    nlinarith
  have hT : sampleBits x = (0 + (a.val * x.n + b.val) * chainBits x) +
      (chainBits x + (sampleBits x - (a.val * x.n + b.val + 1) * chainBits x)) := by
    have h2 : (a.val * x.n + b.val) * chainBits x + chainBits x ≤ sampleBits x := by
      rw [← Nat.succ_mul]; unfold sampleBits; exact Nat.mul_le_mul_right _ hab
    rw [show (a.val * x.n + b.val + 1) * chainBits x =
      (a.val * x.n + b.val) * chainBits x + chainBits x by ring]
    omega
  rw [hT, ex_pair, likelihood]
  · simp
  · simp [MarkedState.reps, MarkedState.init]

end HypergraphUnreliability.FPRAS.A1

open HypergraphUnreliability.FPRAS HypergraphUnreliability.FPRAS.A1 in
theorem solution (x : RawInstance) :
    fairExpect (Discrete.sampleBits x) (fun ω => ((Discrete.sampleValue x (tapeBit ω) 0 : ℚ) : ℝ)) =
      Discrete.compTarget x := by
  rw [fairExpect_eq_ex (Discrete.sampleBits x) (fun ν => ((Discrete.sampleValue x ν 0 : ℚ) : ℝ))]
  have hf : (fun ν => ((Discrete.sampleValue x ν 0 : ℚ) : ℝ)) = fun ν =>
      ∑ a : Fin x.n, ∑ b : Fin x.n, if h : a < b then
        ((Discrete.pairValue x ⟨{a, b}, Finset.card_pair (ne_of_lt h)⟩ ν
          (0 + (a.val * x.n + b.val) * Discrete.chainBits x) : ℚ) : ℝ) else 0 := by
    funext ν
    unfold Discrete.sampleValue
    push_cast
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    split_ifs <;> simp
  rw [hf, ex_sum]
  simp only [ex_sum, ex_dite]
  have hp : ∀ a b : Fin x.n, (if h : a < b then ex (Discrete.sampleBits x) (fun ν =>
      ((Discrete.pairValue x ⟨{a, b}, Finset.card_pair (ne_of_lt h)⟩ ν
          (0 + (a.val * x.n + b.val) * Discrete.chainBits x) : ℚ) : ℝ)) else 0) =
      expP x (evs x) (fun R => if h : a < b then gw x ⟨{a, b}, Finset.card_pair (ne_of_lt h)⟩
        (plainRun x (evs x) R MarkedState.init) else 0) := by
    intro a b
    rw [expP_dite]
    split_ifs with h
    · exact pair_expect x a b h
    · rfl
  simp only [hp]
  rw [Finset.sum_congr rfl (fun a _ => (expP_sum x Finset.univ (evs x) _).symm),
    ← expP_sum]
  simp only [pair_sum]
  rw [expP_congr x (evs x) _ (fun R => if x.hypergraph.Disconnected (rungSet x (evs x) R)ᶜ then 1 else 0)
    (fun R => by simp only [K_plainRun_iff])]
  rw [d2 x (evs x) (fun D => if x.hypergraph.Disconnected D then 1 else 0)]
  unfold Discrete.compTarget LabeledHypergraph.unreliability LabeledHypergraph.prodProb
  apply Finset.sum_congr rfl
  intro D _
  rw [Mw_evs]
  split_ifs <;> simp
