-- Prove2me | solution 1 for Prove2MeCubeCovering.strict_cube_covering
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T05:37:02.092252+00:00
-- url     : https://prove2.me/submissions/e2fc8efd-107a-4244-8ff4-f1001d0f8453

import Definitions.hex_05.hex_f3.Def_Prove2MeCubeCovering

open Prove2MeCubeCovering MeasureTheory Finset Filter Topology
open scoped BigOperators ENNReal

namespace CubeProof

structure Box (d : ℕ) where
  a : Point d
  s : ℕ

variable {d : ℕ} {I : Type}

def Meet (p q : Box d) : Prop := ∀ i, p.a i ≤ q.a i + q.s ∧ q.a i ≤ p.a i + p.s

def Apart (b : I → Box d) (A : Finset I) : Prop :=
  ∀ i ∈ A, ∀ j ∈ A, (∀ r, (b i).a r < (b j).a r + (b j).s ∧
    (b j).a r < (b i).a r + (b i).s) → i = j

def Pack (b : I → Box d) (S : Finset I) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, Meet (b i) (b j) → i = j

def Cap (b : I → Box d) (A : Finset I) (w : ℕ → ℕ) (M : ℕ) : Prop :=
  ∀ S ⊆ A, Pack b S → ∑ i ∈ S, w (b i).s ≤ M

def big (s : ℕ) := if s = 12 then 1 else 0

def charge (k s : ℕ) := if s = 12 then 7^k else s^(k+2)

def sides (s : ℕ) := s = 1 ∨ s = 2 ∨ s = 12

structure Good (k n : ℕ) (b : I → Box (k+2)) (A : Finset I) : Prop where
  valid : ∀ i ∈ A, sides (b i).s
  apart : Apart b A
  total : ∑ i ∈ A, (b i).s^(k+2) = 880 * (24*n)^k
  small : Cap b A (charge k) (76 * (12*n+1)^k)
  large : Cap b A big (n^k)

abbrev Tile := ℕ × ℕ × ℕ

def tiles : List Tile :=
  [(0,0,12),(0,12,1),(0,13,1),(0,14,1),(0,15,1),(1,12,1),(1,13,2),(1,15,1),
   (2,12,1),(2,15,1),(2,16,1),(2,17,1),(3,12,1),(3,13,1),(3,14,1),(3,15,2),
   (3,17,1),(4,12,1),(4,13,1),(4,14,1),(4,17,1),(5,12,1),(5,13,2),(5,15,2),
   (5,17,1),(6,12,1),(6,17,1),(7,12,1),(7,13,2),(7,15,2),(7,17,1),(8,12,1),
   (8,17,1),(9,12,1),(9,13,1),(9,14,1),(9,15,2),(9,17,1),(10,12,1),(10,13,1),
   (10,14,1),(10,17,1),(11,12,1),(11,13,2),(11,15,1),(11,16,1),(11,17,1),
   (12,12,1),(12,15,1),(13,12,1),(13,13,1),(13,14,1),(13,15,1)]

def touch (a b : Tile) : Bool := decide (a.1 ≤ b.1+b.2.2 ∧ b.1 ≤ a.1+a.2.2 ∧
    a.2.1 ≤ b.2.1+b.2.2 ∧ b.2.1 ≤ a.2.1+a.2.2)

def mask : List Tile → (Tile → Bool) → ℕ
  | [], _ => 0
  | a::l, p => Nat.bit (p a) (mask l p)

theorem mask_and (l : List Tile) (p q : Tile → Bool) :
    mask l (fun a => p a && q a) = mask l p &&& mask l q := by
  induction l with
  | nil => simp [mask]
  | cons a l ih =>
    simp only [mask, ih]
    apply Nat.eq_of_testBit_eq
    intro i
    cases i <;> simp only [Nat.testBit_and, Nat.testBit_bit_zero, Nat.testBit_bit_succ]

def forceNat (m : ℕ) (f : ℕ → ℕ) : ℕ :=
  match m with
  | 0 => f 0
  | n+1 => f n.succ

theorem forced (m : ℕ) (f : ℕ → ℕ) : forceNat m f = f m := by cases m <;> rfl

def best : List Tile → ℕ → ℕ
  | [], _ => 0
  | a::l, m => forceNat m fun r =>
    if r.testBit 0 then max (best l (r >>> 1))
      (charge 0 a.2.2 + best l ((r >>> 1) &&& mask l (fun b => !touch a b)))
    else best l (r >>> 1)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 10000 in
theorem optimal : best tiles (mask tiles (fun _ => true)) ≤ 19 := by decide +kernel

theorem bound (l : List Tile) (p : Tile → Bool) (S : Finset Tile)
    (hs : ∀ a ∈ S, a ∈ l ∧ p a = true) (hp : ∀ a ∈ S, ∀ b ∈ S, touch a b → a = b) :
    ∑ a ∈ S, charge 0 a.2.2 ≤ best l (mask l p) := by
  induction l generalizing p S with
  | nil =>
    have : S = ∅ := eq_empty_iff_forall_notMem.mpr fun a ha => List.not_mem_nil (hs a ha).1
    simp [this]
  | cons a l ih =>
    rw [mask, best, forced, Nat.testBit_bit_zero, Nat.bit_shiftRight_one]
    by_cases ha : a ∈ S
    · rw [if_pos (hs a ha).2]
      refine le_trans ?_ (le_max_right _ _)
      rw [← Finset.add_sum_erase S _ ha, ← mask_and]
      apply Nat.add_le_add_left
      apply ih
      · intro b hb
        obtain ⟨hne,hb⟩ := mem_erase.mp hb
        exact ⟨(List.mem_cons.mp (hs b hb).1).resolve_left hne,
          by simp [(hs b hb).2, show ¬ touch a b = true from fun h => hne (hp a ha b hb h).symm]⟩
      · exact fun b hb c hc => hp b (mem_of_mem_erase hb) c (mem_of_mem_erase hc)
    · refine le_trans (ih p S ?_ hp) (by split; exact le_max_left _ _; exact le_rfl)
      exact fun b hb => ⟨(List.mem_cons.mp (hs b hb).1).resolve_left
        (by rintro rfl; contradiction), (hs b hb).2⟩

set_option maxHeartbeats 3000000 in
theorem tileFacts : (∀ a ∈ tiles, (a.2.2 = 1 ∨ a.2.2 = 2 ∨ a.2.2 = 12) ∧
    (a.2.2 = 12 → a.1 = 0 ∧ a.2.1 = 0)) ∧
    (∀ a ∈ tiles, ∀ b ∈ tiles, a.1 < b.1+b.2.2 → b.1 < a.1+a.2.2 →
      a.2.1 < b.2.1+b.2.2 → b.2.1 < a.2.1+a.2.2 → a = b) ∧
    tiles.Nodup ∧ (tiles.map (fun a => a.2.2^2)).sum = 220 := by decide +kernel

def pos (u : Bool) (x s : ℕ) : ℝ := if u then x else -(x : ℝ)-s

abbrev Q := Bool × Bool

def plane (i : Q × Tile) : Box 2 :=
  ⟨![pos i.1.1 i.2.1 i.2.2.2, pos i.1.2 i.2.2.1 i.2.2.2], i.2.2.2⟩

def base := (univ : Finset Q) ×ˢ tiles.toFinset

theorem cross {u v : Bool} {x y s t : ℕ} (h : pos u x s < pos v y t + t ∧
    pos v y t < pos u x s + s) : u = v ∧ x < y+t ∧ y < x+s := by
  have hx : 0 ≤ (x : ℝ) := by positivity
  have hy : 0 ≤ (y : ℝ) := by positivity
  cases u <;> cases v <;> simp [pos] at h ⊢ <;> try (exfalso; linarith)
  all_goals constructor <;> apply Nat.cast_lt (α := ℝ) |>.mp <;> push_cast <;> linarith

theorem same (u : Bool) {x y s t : ℕ} (h : x ≤ y+t) (h' : y ≤ x+s) :
    pos u x s ≤ pos u y t + t ∧ pos u y t ≤ pos u x s + s := by
  have a : (x:ℝ) ≤ y+(t:ℝ) := by exact_mod_cast h
  have b : (y:ℝ) ≤ x+(s:ℝ) := by exact_mod_cast h'
  cases u <;> simp [pos] <;> constructor <;> linarith

theorem start (n : ℕ) : Good 0 n plane base := by
  classical
  obtain ⟨hv,hd,hn,ht⟩ := tileFacts
  constructor
  · exact fun i hi => (hv i.2 (List.mem_toFinset.mp (mem_product.mp hi).2)).1
  · intro i hi j hj h
    have e := cross (u := i.1.1) (v := j.1.1) (x := i.2.1) (y := j.2.1)
      (s := i.2.2.2) (t := j.2.2.2) (h 0)
    have f := cross (u := i.1.2) (v := j.1.2) (x := i.2.2.1) (y := j.2.2.1)
      (s := i.2.2.2) (t := j.2.2.2) (h 1)
    exact Prod.ext (Prod.ext e.1 f.1) (hd _ (List.mem_toFinset.mp (mem_product.mp hi).2)
      _ (List.mem_toFinset.mp (mem_product.mp hj).2) e.2.1 e.2.2 f.2.1 f.2.2)
  · unfold base
    rw [sum_product]
    simp only [plane, List.sum_toFinset _ hn, ht]
    simp [Q, Fintype.card_prod]
  · intro S hS hP
    have one (q : Q) : ∑ a ∈ tiles.toFinset, (if (q,a) ∈ S then charge 0 a.2.2 else 0) ≤ 19 := by
      rw [← sum_filter]
      refine le_trans (bound tiles (fun _ => true) _ (fun a ha => ⟨List.mem_toFinset.mp
        (mem_filter.mp ha).1,rfl⟩) ?_) optimal
      intro a ha b hb hab
      simp only [touch, decide_eq_true_eq] at hab
      apply congrArg Prod.snd (hP (q,a) (mem_filter.mp ha).2 (q,b) (mem_filter.mp hb).2 ?_)
      intro r
      fin_cases r
      · exact same q.1 hab.1 hab.2.1
      · exact same q.2 hab.2.2.1 hab.2.2.2
    calc
      _ = ∑ i ∈ base, if i ∈ S then charge 0 (plane i).s else 0 := by
        rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hS]
      _ ≤ ∑ _q : Q, 19 := by rw [base, sum_product]; exact sum_le_sum fun q _ => one q
      _ = _ := by simp [Q, Fintype.card_prod]
  · intro S hS hP
    simp only [big, ← sum_filter, sum_const, smul_eq_mul, mul_one, pow_zero]
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨hi,ei⟩ := mem_filter.mp hi
    obtain ⟨hj,ej⟩ := mem_filter.mp hj
    have center (l : Q × Tile) (hl : l ∈ S) (el : (plane l).s = 12) (r : Fin 2) :
        (plane l).a r ≤ 0 ∧ 0 ≤ (plane l).a r + (plane l).s := by
      obtain ⟨ex,ey⟩ := (hv _ (List.mem_toFinset.mp (mem_product.mp (hS hl)).2)).2 el
      change l.2.2.2 = 12 at el
      fin_cases r <;> simp [plane, pos, ex, ey, el] <;> split <;> norm_num
    apply hP i hi j hj
    exact fun r => ⟨(center i hi ei r).1.trans (center j hj ej r).2,
      (center j hj ej r).1.trans (center i hi ei r).2⟩

abbrev Lift (J : Type) := Σ _ : J, ℕ

def stack (b : I → Box d) (i : Lift I) : Box (d+1) :=
  ⟨Fin.cons ((i.2 * (b i.1).s : ℕ) : ℝ) (b i.1).a, (b i.1).s⟩

def grid (b : I → Box d) (A : Finset I) (n : ℕ) : Finset (Lift I) :=
  A.sigma fun i => range (24*n / (b i).s)

theorem slice {b : I → Box d} {A : Finset I} {n M : ℕ} {w : ℕ → ℕ}
    (hc : Cap b A w M) (T : Finset ℕ) (atoms : ℕ → ℕ → Finset ℕ) (f : ℕ → ℕ)
    (ha : ∀ i ∈ grid b A n, atoms (b i.1).s i.2 ⊆ T ∧
      (atoms (b i.1).s i.2).card * w (b i.1).s = f (b i.1).s)
    (ht : ∀ i ∈ grid b A n, ∀ t ∈ atoms (b i.1).s i.2,
      i.2 * (b i.1).s ≤ 2*t ∧ 2*t ≤ i.2 * (b i.1).s + (b i.1).s) :
    Cap (stack b) (grid b A n) f (T.card*M) := by
  classical
  intro S hS hp
  let F (t : ℕ) := S.filter fun i => t ∈ atoms (b i.1).s i.2
  have one (t : ℕ) : ∑ i ∈ F t, w (b i.1).s ≤ M := by
    have inj (i : Lift I) (hi : i ∈ F t) (j : Lift I) (hj : j ∈ F t)
        (e : Meet (b i.1) (b j.1)) : i = j := by
      obtain ⟨hi,h1⟩ := mem_filter.mp hi
      obtain ⟨hj,h2⟩ := mem_filter.mp hj
      obtain ⟨l,r⟩ := ht i (hS hi) t h1
      obtain ⟨l',r'⟩ := ht j (hS hj) t h2
      apply hp i hi j hj
      intro u
      cases u using Fin.cases with
      | zero =>
        simp only [stack, Fin.cons_zero]
        exact ⟨by exact_mod_cast l.trans r', by exact_mod_cast l'.trans r⟩
      | succ u => simpa only [stack, Fin.cons_succ] using e u
    have sub : (F t).image Sigma.fst ⊆ A := by
      intro i hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      exact (mem_sigma.mp (hS (mem_filter.mp hj).1)).1
    have pack : Pack b ((F t).image Sigma.fst) := by
      intro i hi j hj e
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
      obtain ⟨c,hc,rfl⟩ := mem_image.mp hj
      exact congrArg Sigma.fst (inj a ha c hc e)
    have h := hc _ sub pack
    rw [sum_image] at h
    · exact h
    · intro i hi j hj e
      apply inj i hi j hj
      rw [e]
      exact fun u => ⟨by simp, by simp⟩
  calc
    _ = ∑ i ∈ S, ∑ t ∈ T, if t ∈ atoms (b i.1).s i.2 then w (b i.1).s else 0 := by
      apply sum_congr rfl
      intro i hi
      obtain ⟨sub,eq⟩ := ha i (hS hi)
      rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr sub, sum_const, smul_eq_mul]
      exact eq.symm
    _ ≤ ∑ _ ∈ T, M := by
      rw [sum_comm]
      apply sum_le_sum
      intro t _
      rw [← sum_filter]
      exact one t
    _ = _ := by simp

def dots (s j : ℕ) := Ico ((j*s+1)/2) ((j*s+1)/2 + if s = 12 then 7 else s)

def middle (s j : ℕ) : Finset ℕ := if s = 12 then {12*(j/2)+6} else ∅

theorem step {k n : ℕ} {b : I → Box (k+2)} {A : Finset I} (h : Good k n b A) :
    Good (k+1) n (stack b) (grid b A n) := by
  classical
  have sizes (i : Lift I) (hi : i ∈ grid b A n) :
      sides (b i.1).s ∧ i.2 < 24*n / (b i.1).s :=
    ⟨h.valid _ (mem_sigma.mp hi).1, mem_range.mp (mem_sigma.mp hi).2⟩
  constructor
  · exact fun i hi => (sizes i hi).1
  · rintro ⟨i,x⟩ hi ⟨j,y⟩ hj e
    have ij := h.apart i (mem_sigma.mp hi).1 j (mem_sigma.mp hj).1
      (fun u => by simpa [stack] using e u.succ)
    subst j
    have e0 := e 0
    simp only [stack, Fin.cons_zero] at e0
    have ex : x*(b i).s < y*(b i).s+(b i).s := by exact_mod_cast e0.1
    have ey : y*(b i).s < x*(b i).s+(b i).s := by exact_mod_cast e0.2
    have xy : x = y := by
      rcases h.valid i (mem_sigma.mp hi).1 with h'|h'|h' <;> rw [h'] at ex ey <;> omega
    rw [xy]
  · rw [grid, sum_sigma, pow_succ (24*n), ← mul_assoc, ← h.total, sum_mul]
    apply sum_congr rfl
    intro i hi
    simp only [stack, sum_const, card_range, smul_eq_mul]
    have hd : 24*n / (b i).s * (b i).s = 24*n := by
      rcases h.valid i hi with e|e|e <;> rw [e] <;> omega
    rw [show k+1+2 = k+2+1 by omega, pow_succ]
    calc
      _ = (b i).s^(k+2) * (24*n / (b i).s * (b i).s) := by ring
      _ = _ := by rw [hd]
  · rw [pow_succ, show 76 * ((12*n+1)^k*(12*n+1)) = (range (12*n+1)).card *
        (76*(12*n+1)^k) by rw [card_range]; ring]
    apply slice h.small _ dots
    · intro i hi
      obtain ⟨hs,hj⟩ := sizes i hi
      constructor
      · intro t ht
        simp only [dots, mem_Ico, mem_range] at ht ⊢
        rcases hs with e|e|e <;> simp [e] at ht hj <;> omega
      · simp only [dots, Nat.card_Ico, Nat.add_sub_cancel_left, charge]
        rcases hs with e|e|e <;> simp [e, pow_succ] <;> ring
    · intro i hi t ht
      simp only [dots, mem_Ico] at ht
      rcases (sizes i hi).1 with e|e|e <;> simp [e] at ht ⊢ <;> omega
  · have hc : ((range n).image (fun j => 12*j+6)).card = n := by
      rw [card_image_of_injective _ (by intro x y hxy; dsimp at hxy; omega), card_range]
    rw [pow_succ', show n*n^k = ((range n).image (fun j => 12*j+6)).card * n^k by rw [hc]]
    apply slice h.large _ middle
    · intro i hi
      obtain ⟨hs,hj⟩ := sizes i hi
      by_cases e : (b i.1).s = 12
      · rw [e] at hj ⊢
        simp only [middle, ↓reduceIte, singleton_subset_iff, card_singleton, one_mul, and_true]
        exact mem_image.mpr ⟨i.2/2, mem_range.mpr (by omega), rfl⟩
      · simp [middle, big, e]
    · intro i hi t ht
      by_cases e : (b i.1).s = 12
      · simp [middle, e] at ht
        rw [e]; omega
      · simp [middle, e] at ht

noncomputable def ratio (k : ℕ) : ℝ := 1 / (2:ℝ)^(k+2) - 1/1088 * (2/7:ℝ)^k

theorem chooseHeight (k : ℕ) : ∃ n : ℕ, 0 < n ∧
    76 * (12*(n:ℝ)+1)^k + (12^(k+2)-7^k) * (n:ℝ)^k ≤
      ratio k * (880 * (24*(n:ℝ))^k) := by
  have gap : (880/1088:ℝ) * (48/7:ℝ)^k < 7^k := by
    have le : (48/7:ℝ)^k ≤ 7^k := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    linarith [show (0:ℝ) < 7^k by positivity]
  have eq : ratio k * (880 * 24^k) = 220 * (12:ℝ)^k - (880/1088:ℝ) * (48/7:ℝ)^k := by
    unfold ratio
    rw [show (48/7:ℝ)^k = (2/7:ℝ)^k*24^k by rw [← mul_pow]; norm_num,
      show (12:ℝ)^k = 24^k/2^k by rw [← div_pow]; norm_num, pow_add]
    field_simp
    <;> ring
  have strict : 76 * (12:ℝ)^k + (12^(k+2)-7^k) < ratio k * (880 * 24^k) := by
    rw [eq, pow_add]; linarith
  have lim : Tendsto (fun n : ℕ => 76 * (12 + 1/(n:ℝ))^k + (12^(k+2)-7^k))
      atTop (𝓝 (76 * (12:ℝ)^k + (12^(k+2)-7^k))) := by
    have h : Tendsto (fun n : ℕ => 12 + 1/(n:ℝ)) atTop (𝓝 12) := by
      simpa using (tendsto_const_nhds (x := (12:ℝ))).add
        (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact (tendsto_const_nhds.mul (h.pow k)).add tendsto_const_nhds
  obtain ⟨n,hn,h⟩ := ((eventually_gt_atTop 0).and (lim.eventually (gt_mem_nhds strict))).exists
  refine ⟨n,hn,?_⟩
  have hh := mul_le_mul_of_nonneg_right (le_of_lt h) (show 0 ≤ (n:ℝ)^k by positivity)
  rw [add_mul, mul_assoc 76, ← mul_pow, add_mul, one_div, inv_mul_cancel₀ (by positivity : (n:ℝ) ≠ 0)] at hh
  rw [mul_pow (24:ℝ)]
  simpa only [mul_assoc] using hh

theorem estimate {k n : ℕ} {b : I → Box (k+2)} {A : Finset I} (h : Good k n b A)
    (S : Finset I) (hs : S ⊆ A) (hp : Pack b S) :
    ((∑ i ∈ S, (b i).s^(k+2) : ℕ) : ℝ) ≤
      76 * (12*(n:ℝ)+1)^k + (12^(k+2)-7^k) * (n:ℝ)^k := by
  have sm := h.small S hs hp
  have lg := h.large S hs hp
  have pos : (7:ℝ)^k ≤ 12^(k+2) := by
    calc
      _ ≤ (12:ℝ)^k := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  calc
    _ = ((∑ i ∈ S, charge k (b i).s : ℕ) : ℝ) + (12^(k+2)-7^k) *
        ((∑ i ∈ S, big (b i).s : ℕ) : ℝ) := by
      simp only [Nat.cast_sum, mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      by_cases e : (b i).s = 12 <;> simp [charge, big, e]
    _ ≤ _ := add_le_add (by exact_mod_cast sm)
      (mul_le_mul_of_nonneg_left (by exact_mod_cast lg) (sub_nonneg.mpr pos))

def innerBox (p : Box d) := Set.pi Set.univ fun r => Set.Ioo (p.a r) (p.a r + p.s)

theorem measureBoxes {m : ℕ} (b : Fin m → Box d) (S : Finset (Fin m))
    (ha : Apart b S) :
    volume (⋃ i ∈ S, cube (b i).a (b i).s) = ((∑ i ∈ S, (b i).s^d : ℕ) : ℝ≥0∞) := by
  have dis : Set.PairwiseDisjoint (↑S) (fun i => innerBox (b i)) := by
    intro i hi j hj hne
    apply Set.disjoint_left.mpr
    intro x hx hy
    apply hne
    apply ha i hi j hj
    intro r
    exact ⟨(hx r (Set.mem_univ _)).1.trans (hy r (Set.mem_univ _)).2,
      (hy r (Set.mem_univ _)).1.trans (hx r (Set.mem_univ _)).2⟩
  apply le_antisymm
  · refine (measure_biUnion_finset_le S (fun i => cube (b i).a (b i).s)).trans ?_
    simp [cube, Real.volume_Icc_pi]
  · have sub : (⋃ i ∈ S, innerBox (b i)) ⊆ ⋃ i ∈ S, cube (b i).a (b i).s := by
      refine Set.iUnion₂_mono fun i _ x hx => ?_
      exact ⟨fun r => (hx r (Set.mem_univ _)).1.le, fun r => (hx r (Set.mem_univ _)).2.le⟩
    refine le_trans ?_ (measure_mono sub)
    rw [measure_biUnion_finset dis (fun i _ => MeasurableSet.univ_pi fun _ => measurableSet_Ioo)]
    simp [innerBox, Real.volume_pi_Ioo]

theorem make (k n : ℕ) : ∃ (J : Type) (b : J → Box (k+2)) (A : Finset J), Good k n b A := by
  induction k with
  | zero => exact ⟨_,_,_,start n⟩
  | succ k ih =>
    obtain ⟨J,b,A,h⟩ := ih
    exact ⟨_,_,_,step h⟩

end CubeProof

open CubeProof

theorem solution (d : ℕ) (hd : 3 ≤ d) :
    ∃ (m : ℕ) (corner : Fin m → Point d) (side : Fin m → ℝ),
      0 < m ∧ (∀ i, 0 < side i) ∧
      let allCubes := ⋃ i, cube (corner i) (side i)
      0 < MeasureTheory.volume allCubes ∧ MeasureTheory.volume allCubes < ⊤ ∧
      ∀ S : Finset (Fin m),
        (∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (cube (corner i) (side i))
          (cube (corner j) (side j))) →
        MeasureTheory.volume (⋃ i ∈ S, cube (corner i) (side i)) ≤
          ENNReal.ofReal (1 / (2 : ℝ)^d - 1/1088 * (2/7 : ℝ)^(d-2)) *
            MeasureTheory.volume allCubes := by
  classical
  obtain ⟨k,rfl⟩ : ∃ k, d = k+2 := ⟨d-2, by omega⟩
  obtain ⟨n,hn,hcost⟩ := chooseHeight k
  obtain ⟨J,b,A,h⟩ := make k n
  let e : Fin A.card ≃ A := (Finset.equivFin A).symm
  let u (i : Fin A.card) : J := e i
  have ui : Function.Injective u := fun i j he => e.injective (Subtype.ext he)
  have um (i) : u i ∈ A := (e i).property
  let B := b ∘ u
  have ha (S : Finset (Fin A.card)) : Apart B S :=
    fun i _ j _ hij => ui (h.apart _ (um i) _ (um j) hij)
  have total : ∑ i, (B i).s^(k+2) = 880 * (24*n)^k := by
    rw [← h.total, Finset.sum_subtype A (p := fun i => i ∈ A) (fun _ => Iff.rfl)]
    exact e.sum_comp (fun i => (b i.val).s^(k+2))
  have hpos : 0 < 880 * (24*n)^k := by positivity
  have hm : 0 < A.card := by
    by_contra! h0
    have he := card_eq_zero.mp (Nat.eq_zero_of_le_zero h0)
    have ht := h.total
    rw [he, sum_empty] at ht
    omega
  have allvol : volume (⋃ i, cube (B i).a (B i).s) = ((880 * (24*n)^k : ℕ) : ℝ≥0∞) := by
    simpa only [mem_univ, Set.iUnion_true, total] using measureBoxes B univ (ha univ)
  refine ⟨A.card, fun i => (B i).a, fun i => (B i).s, hm, ?_, ?_⟩
  · intro i
    have hs : sides (B i).s := h.valid _ (um i)
    change 0 < ((B i).s : ℝ)
    rcases hs with hs|hs|hs <;> rw [hs] <;> norm_num
  dsimp only
  rw [allvol]
  refine ⟨by exact_mod_cast hpos, ENNReal.natCast_lt_top _, ?_⟩
  intro S hp
  have pack : Pack b (S.image u) := by
    intro i hi j hj hmeet
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
    by_contra hne
    refine Set.disjoint_left.mp (hp x hx y hy (fun he => hne (congrArg u he)))
      (show (B x).a ⊔ (B y).a ∈ cube (B x).a (B x).s from ?_) ?_
    · exact ⟨le_sup_left, fun r => max_le (by simp) (hmeet r).2⟩
    · exact ⟨le_sup_right, fun r => max_le (hmeet r).1 (by simp)⟩
  have est := (estimate h (S.image u) (by
    intro i hi; obtain ⟨j,_,rfl⟩ := mem_image.mp hi; exact um j) pack).trans hcost
  rw [sum_image ui.injOn] at est
  rw [measureBoxes B S (ha S)]
  have hr : 0 ≤ ratio k := by
    by_contra! hneg
    exact (not_lt_of_ge ((Nat.cast_nonneg _).trans est)) (mul_neg_of_neg_of_pos hneg (by positivity))
  have he := ENNReal.ofReal_le_ofReal est
  rw [ENNReal.ofReal_mul hr, ENNReal.ofReal_natCast] at he
  simpa [ratio, B, ENNReal.ofReal_mul, ENNReal.ofReal_pow] using he
