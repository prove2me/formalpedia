-- Prove2me | solution 1 for SymQStab.Nine.lowBandSmallTopSectionPointwise
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-14T13:14:28.969924+00:00
-- url     : https://prove2.me/submissions/c5b17c42-79d0-466b-a7b7-e264a89a9b94

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

open SymQStab.Spec (F9)

namespace SmallTopSecCert



/-! ## Dense list polynomials over an arbitrary coefficient type -/

section Generic
variable {α : Type}

def padd (add : α → α → α) : List α → List α → List α
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => add a b :: padd add p q

def pmul (zero : α) (add mul : α → α → α) : List α → List α → List α
  | [], _ => []
  | _ :: _, [] => []
  | a :: p, b :: q => padd add ((b :: q).map (mul a)) (zero :: pmul zero add mul p (b :: q))

def peval (e : α → ℝ) : List α → ℝ → ℝ
  | [], _ => 0
  | a :: p, x => e a + x * peval e p x

/-- Horner composition `p(ℓ(x))`. -/
def pcomp (zero : α) (add mul : α → α → α) (ℓ : List α) : List α → List α
  | [] => []
  | a :: p => padd add [a] (pmul zero add mul ℓ (pcomp zero add mul ℓ p))

variable (e : α → ℝ) (zero : α) (add mul : α → α → α)

theorem peval_padd (hadd : ∀ a b, e (add a b) = e a + e b) :
    ∀ (p q : List α) (x : ℝ), peval e (padd add p q) x = peval e p x + peval e q x
  | [], q, x => by simp [padd, peval]
  | a :: p, [], x => by simp [padd, peval]
  | a :: p, b :: q, x => by
    simp only [padd, peval, hadd, peval_padd hadd p q x]; ring

theorem peval_map_mul (hmul : ∀ a b, e (mul a b) = e a * e b) (a : α) :
    ∀ (q : List α) (x : ℝ), peval e (q.map (mul a)) x = e a * peval e q x
  | [], x => by simp [peval]
  | b :: q, x => by simp only [List.map, peval, hmul, peval_map_mul hmul a q x]; ring

theorem peval_pmul (hzero : e zero = 0) (hadd : ∀ a b, e (add a b) = e a + e b)
    (hmul : ∀ a b, e (mul a b) = e a * e b) :
    ∀ (p q : List α) (x : ℝ), peval e (pmul zero add mul p q) x = peval e p x * peval e q x
  | [], q, x => by simp [pmul, peval]
  | a :: p, [], x => by simp [pmul, peval]
  | a :: p, b :: q, x => by
    simp only [pmul, peval_padd e add hadd, peval_map_mul e mul hmul, peval, hzero,
      peval_pmul hzero hadd hmul p (b :: q) x]
    ring

theorem peval_pcomp (hzero : e zero = 0) (hadd : ∀ a b, e (add a b) = e a + e b)
    (hmul : ∀ a b, e (mul a b) = e a * e b) (ℓ : List α) :
    ∀ (p : List α) (x : ℝ), peval e (pcomp zero add mul ℓ p) x = peval e p (peval e ℓ x)
  | [], x => by simp [pcomp, peval]
  | a :: p, x => by
    simp only [pcomp, peval_padd e add hadd, peval_pmul e zero add mul hzero hadd hmul,
      peval_pcomp hzero hadd hmul ℓ p x, peval]
    ring

end Generic

theorem peval_map {α β : Type} (e : β → ℝ) (f : α → β) :
    ∀ (p : List α) (x : ℝ), peval e (p.map f) x = peval (fun a => e (f a)) p x
  | [], x => rfl
  | a :: p, x => by simp [peval, peval_map e f p x]

theorem peval_congr {α : Type} (e e' : α → ℝ) :
    ∀ (p : List α), (∀ a ∈ p, e a = e' a) → ∀ x, peval e p x = peval e' p x
  | [], _, x => rfl
  | a :: p, h, x => by
    simp only [peval, h a (by simp), peval_congr e e' p (fun b hb => h b (List.mem_cons_of_mem _ hb)) x]

theorem peval_cmul {α : Type} (e : α → ℝ) (k : ℝ) :
    ∀ (p : List α) (x : ℝ), peval (fun a => k * e a) p x = k * peval e p x
  | [], x => by simp [peval]
  | a :: p, x => by simp only [peval, peval_cmul e k p x]; ring

/-- Dilation: coefficient `j` is scaled by `m^(n-j)`. -/
def dil {α : Type} (sm : ℤ → α → α) (m : ℤ) : ℕ → List α → List α
  | _, [] => []
  | n, a :: p => sm (m ^ n) a :: dil sm m (n - 1) p

theorem peval_dil {α : Type} (e : α → ℝ) (sm : ℤ → α → α) (hsm : ∀ k a, e (sm k a) = k * e a)
    (m : ℤ) (hm : (m : ℝ) ≠ 0) :
    ∀ (p : List α) (n : ℕ) (x : ℝ), p.length ≤ n + 1 →
      peval e (dil sm m n p) x = (m : ℝ) ^ n * peval e p (x / m)
  | [], n, x, _ => by simp [dil, peval]
  | a :: p, 0, x, h => by
    have : p = [] := by simpa using h
    subst this
    simp [dil, peval, hsm]
  | a :: p, n + 1, x, h => by
    have h' : p.length ≤ n + 1 := by simp at h; omega
    simp only [dil, peval, hsm, Nat.add_sub_cancel, peval_dil e sm hsm m hm p n x h']
    push_cast
    field_simp
    ring

/-! ## Three levels over `ℤ` -/

abbrev P1 := List ℤ
abbrev P2 := List P1
abbrev P3 := List P2

def add0 : ℤ → ℤ → ℤ := fun a b => a + b
def mul0 : ℤ → ℤ → ℤ := fun a b => a * b
def e0 : ℤ → ℝ := fun a => (a : ℝ)

def add1 : P1 → P1 → P1 := padd add0
def mul1 : P1 → P1 → P1 := pmul 0 add0 mul0
def ev1 (z : ℝ) : P1 → ℝ := fun p => peval e0 p z

def add2 : P2 → P2 → P2 := padd add1
def mul2 : P2 → P2 → P2 := pmul [] add1 mul1
def ev2 (y z : ℝ) : P2 → ℝ := fun p => peval (ev1 z) p y

def add3 : P3 → P3 → P3 := padd add2
def mul3 : P3 → P3 → P3 := pmul [] add2 mul2
def ev3 (x y z : ℝ) : P3 → ℝ := fun p => peval (ev2 y z) p x

theorem e0_add (a b : ℤ) : e0 (add0 a b) = e0 a + e0 b := by simp [e0, add0]
theorem e0_mul (a b : ℤ) : e0 (mul0 a b) = e0 a * e0 b := by simp [e0, mul0]
theorem e0_zero : e0 0 = 0 := by simp [e0]

theorem ev1_add (z : ℝ) (a b : P1) : ev1 z (add1 a b) = ev1 z a + ev1 z b :=
  peval_padd e0 add0 e0_add a b z
theorem ev1_mul (z : ℝ) (a b : P1) : ev1 z (mul1 a b) = ev1 z a * ev1 z b :=
  peval_pmul e0 0 add0 mul0 e0_zero e0_add e0_mul a b z
theorem ev1_zero (z : ℝ) : ev1 z [] = 0 := rfl

theorem ev2_add (y z : ℝ) (a b : P2) : ev2 y z (add2 a b) = ev2 y z a + ev2 y z b :=
  peval_padd (ev1 z) add1 (ev1_add z) a b y
theorem ev2_mul (y z : ℝ) (a b : P2) : ev2 y z (mul2 a b) = ev2 y z a * ev2 y z b :=
  peval_pmul (ev1 z) [] add1 mul1 (ev1_zero z) (ev1_add z) (ev1_mul z) a b y
theorem ev2_zero (y z : ℝ) : ev2 y z [] = 0 := rfl

theorem ev3_add (x y z : ℝ) (a b : P3) : ev3 x y z (add3 a b) = ev3 x y z a + ev3 x y z b :=
  peval_padd (ev2 y z) add2 (ev2_add y z) a b x

/-! ### Scalar multiples -/

def sm0 (k : ℤ) (c : ℤ) : ℤ := k * c
def sm1 (k : ℤ) (p : P1) : P1 := p.map (sm0 k)
def sm2 (k : ℤ) (p : P2) : P2 := p.map (sm1 k)
def sm3 (k : ℤ) (p : P3) : P3 := p.map (sm2 k)

theorem e0_sm0 (k c : ℤ) : e0 (sm0 k c) = k * e0 c := by simp [e0, sm0]

theorem ev1_sm1 (k : ℤ) (p : P1) (z : ℝ) : ev1 z (sm1 k p) = k * ev1 z p := by
  unfold ev1 sm1; rw [peval_map]
  simp only [e0_sm0]; exact peval_cmul e0 _ p z

theorem ev2_sm2 (k : ℤ) (p : P2) (y z : ℝ) : ev2 y z (sm2 k p) = k * ev2 y z p := by
  unfold ev2 sm2; rw [peval_map]
  simp only [ev1_sm1]; exact peval_cmul (ev1 z) _ p y

theorem ev3_sm3 (k : ℤ) (p : P3) (x y z : ℝ) : ev3 x y z (sm3 k p) = k * ev3 x y z p := by
  unfold ev3 sm3; rw [peval_map]
  simp only [ev2_sm2]; exact peval_cmul (ev2 y z) _ p x

/-! ### Shifts `t ↦ a + t` -/

def comp1 (a : ℤ) : P1 → P1 := pcomp 0 add0 mul0 [a, 1]
def comp2 (a : ℤ) : P2 → P2 := pcomp [] add1 mul1 [[a], [1]]
def comp3 (a : ℤ) : P3 → P3 := pcomp [] add2 mul2 [[[a]], [[1]]]

theorem ev1_comp1 (a : ℤ) (p : P1) (z : ℝ) : ev1 z (comp1 a p) = ev1 ((a : ℝ) + z) p := by
  unfold ev1 comp1
  rw [peval_pcomp e0 0 add0 mul0 e0_zero e0_add e0_mul]
  congr 1; simp [peval, e0]

theorem ev2_comp2 (a : ℤ) (p : P2) (y z : ℝ) : ev2 y z (comp2 a p) = ev2 ((a : ℝ) + y) z p := by
  unfold ev2 comp2
  rw [peval_pcomp (ev1 z) [] add1 mul1 (ev1_zero z) (ev1_add z) (ev1_mul z)]
  congr 1; simp [peval, ev1, e0]

theorem ev3_comp3 (a : ℤ) (p : P3) (x y z : ℝ) :
    ev3 x y z (comp3 a p) = ev3 ((a : ℝ) + x) y z p := by
  unfold ev3 comp3
  rw [peval_pcomp (ev2 y z) [] add2 mul2 (ev2_zero y z) (ev2_add y z) (ev2_mul y z)]
  congr 1; simp [peval, ev2, ev1, e0]

/-! ### Well-formedness (all degrees at most 8) -/

def wf1 (p : P1) : Bool := decide (p.length ≤ 9)
def wf2 (p : P2) : Bool := decide (p.length ≤ 9) && p.all wf1
def wf3 (p : P3) : Bool := decide (p.length ≤ 9) && p.all wf2

theorem ev1_dil (k : ℕ) (p : P1) (hp : wf1 p = true) (z : ℝ) :
    ev1 z (dil sm0 (2 ^ k) 8 p) = (2 : ℝ) ^ (8 * k) * ev1 (z / 2 ^ k) p := by
  unfold ev1
  have hl : p.length ≤ 8 + 1 := by simpa [wf1] using hp
  rw [peval_dil e0 sm0 e0_sm0 (2 ^ k) (by positivity) p 8 z hl]
  push_cast; rw [pow_mul']

theorem ev2_dil (ky kz : ℕ) (p : P2) (hp : wf2 p = true) (y z : ℝ) :
    ev2 y z (dil sm1 (2 ^ ky) 8 (p.map (dil sm0 (2 ^ kz) 8))) =
      (2 : ℝ) ^ (8 * ky) * (2 : ℝ) ^ (8 * kz) * ev2 (y / 2 ^ ky) (z / 2 ^ kz) p := by
  unfold wf2 at hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
  unfold ev2
  rw [peval_dil (ev1 z) sm1 (fun k a => ev1_sm1 k a z) (2 ^ ky) (by positivity) _ 8 y
    (by simpa using hp.1)]
  rw [peval_map]
  rw [peval_congr (fun a => ev1 z (dil sm0 (2 ^ kz) 8 a))
    (fun a => (2 : ℝ) ^ (8 * kz) * ev1 (z / 2 ^ kz) a) p
    (fun a ha => ev1_dil kz a (List.all_eq_true.mp hp.2 a ha) z)]
  rw [peval_cmul]
  push_cast; rw [← pow_mul]; ring

/-- `transform` maps `p` to `2^(8(kx+ky+kz)) p((ax+u)/2^kx, (ay+v)/2^ky, (az+w)/2^kz)`. -/
def transform (ax kx ay ky az kz : ℕ) (p : P3) : P3 :=
  (comp3 ax (dil sm2 (2 ^ kx) 8 (p.map fun c2 => dil sm1 (2 ^ ky) 8 (c2.map (dil sm0 (2 ^ kz) 8))))).map
    fun c2 => (comp2 ay c2).map (comp1 az)

theorem ev3_transform (ax kx ay ky az kz : ℕ) (p : P3) (hp : wf3 p = true) (u v w : ℝ) :
    ev3 u v w (transform ax kx ay ky az kz p) =
      (2 : ℝ) ^ (8 * kx) * (2 : ℝ) ^ (8 * ky) * (2 : ℝ) ^ (8 * kz) *
        ev3 ((ax + u) / 2 ^ kx) ((ay + v) / 2 ^ ky) ((az + w) / 2 ^ kz) p := by
  unfold wf3 at hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
  have step1 : ev3 u v w (transform ax kx ay ky az kz p) =
      ev3 u ((ay : ℝ) + v) ((az : ℝ) + w)
        (comp3 ax (dil sm2 (2 ^ kx) 8 (p.map fun c2 => dil sm1 (2 ^ ky) 8 (c2.map (dil sm0 (2 ^ kz) 8))))) := by
    unfold transform ev3
    rw [peval_map]
    congr 1
    funext c2
    unfold ev2
    rw [peval_map]
    have : (fun a => ev1 w (comp1 az a)) = ev1 ((az : ℝ) + w) := by
      funext a; exact ev1_comp1 az a w
    rw [this]
    exact ev2_comp2 ay c2 v ((az : ℝ) + w)
  rw [step1, ev3_comp3]
  unfold ev3
  rw [peval_dil (ev2 ((ay : ℝ) + v) ((az : ℝ) + w)) sm2 (fun k a => ev2_sm2 k a _ _) (2 ^ kx)
    (by positivity) _ 8 _ (by simpa using hp.1)]
  rw [peval_map]
  rw [peval_congr _ (fun c2 => (2 : ℝ) ^ (8 * ky) * (2 : ℝ) ^ (8 * kz) *
    ev2 (((ay : ℝ) + v) / 2 ^ ky) (((az : ℝ) + w) / 2 ^ kz) c2) p
    (fun a ha => ev2_dil ky kz a (List.all_eq_true.mp hp.2 a ha) _ _)]
  rw [peval_cmul]
  push_cast; rw [← pow_mul]; ring

/-! ### Degree-8 Bernstein tensors -/

/-- Power-form coefficients of `C(8,i) t^i (1-t)^(8-i)`. -/
def basis : List P1 := [[1, -8, 28, -56, 70, -56, 28, -8, 1], [0, 8, -56, 168, -280, 280, -168, 56, -8], [0, 0, 28, -168, 420, -560, 420, -168, 28], [0, 0, 0, 56, -280, 560, -560, 280, -56], [0, 0, 0, 0, 70, -280, 420, -280, 70], [0, 0, 0, 0, 0, 56, -168, 168, -56], [0, 0, 0, 0, 0, 0, 28, -56, 28], [0, 0, 0, 0, 0, 0, 0, 8, -8], [0, 0, 0, 0, 0, 0, 0, 0, 1]]

theorem basis_nonneg (B : P1) (hB : B ∈ basis) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    0 ≤ ev1 t B := by
  have h1' : 0 ≤ 1 - t := by linarith
  simp only [basis, List.mem_cons, List.not_mem_nil, or_false] at hB
  rcases hB with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have : ev1 t [1, -8, 28, -56, 70, -56, 28, -8, 1] = 1 * t ^ 0 * (1 - t) ^ 8 := by simp only [ev1, peval, e0]; push_cast; ring
    rw [this]; positivity
  · have : ev1 t [0, 8, -56, 168, -280, 280, -168, 56, -8] = 8 * t ^ 1 * (1 - t) ^ 7 := by simp only [ev1, peval, e0]; push_cast; ring
    rw [this]; positivity
  · have : ev1 t [0, 0, 28, -168, 420, -560, 420, -168, 28] = 28 * t ^ 2 * (1 - t) ^ 6 := by simp only [ev1, peval, e0]; push_cast; ring
    rw [this]; positivity
  · have : ev1 t [0, 0, 0, 56, -280, 560, -560, 280, -56] = 56 * t ^ 3 * (1 - t) ^ 5 := by simp only [ev1, peval, e0]; push_cast; ring
    rw [this]; positivity
  · have : ev1 t [0, 0, 0, 0, 70, -280, 420, -280, 70] = 70 * t ^ 4 * (1 - t) ^ 4 := by simp only [ev1, peval, e0]; push_cast; ring
    rw [this]; positivity
  · have : ev1 t [0, 0, 0, 0, 0, 56, -168, 168, -56] = 56 * t ^ 5 * (1 - t) ^ 3 := by simp only [ev1, peval, e0]; push_cast; ring
    rw [this]; positivity
  · have : ev1 t [0, 0, 0, 0, 0, 0, 28, -56, 28] = 28 * t ^ 6 * (1 - t) ^ 2 := by simp only [ev1, peval, e0]; push_cast; ring
    rw [this]; positivity
  · have : ev1 t [0, 0, 0, 0, 0, 0, 0, 8, -8] = 8 * t ^ 7 * (1 - t) ^ 1 := by simp only [ev1, peval, e0]; push_cast; ring
    rw [this]; positivity
  · have : ev1 t [0, 0, 0, 0, 0, 0, 0, 0, 1] = 1 * t ^ 8 * (1 - t) ^ 0 := by simp only [ev1, peval, e0]; push_cast; ring
    rw [this]; positivity


def term1 (c : ℤ) (B : P1) : P1 := B.map fun β => c * β
def term2 (c : P1) (B : P1) : P2 := B.map fun β => sm1 β c
def term3 (c : P2) (B : P1) : P3 := B.map fun β => sm2 β c

def lin1 (b : List ℤ) : P1 := (List.zipWith term1 b basis).foldr add1 []
def lin2 (b : List P1) : P2 := (List.zipWith term2 b basis).foldr add2 []
def lin3 (b : List P2) : P3 := (List.zipWith term3 b basis).foldr add3 []

def bern2 (b : List (List ℤ)) : P2 := lin2 (b.map lin1)
def bern3 (b : List (List (List ℤ))) : P3 := lin3 (b.map fun bi => lin2 (bi.map lin1))

theorem ev1_term1 (c : ℤ) (B : P1) (z : ℝ) : ev1 z (term1 c B) = (c : ℝ) * ev1 z B := by
  unfold term1 ev1
  induction B with
  | nil => simp [peval]
  | cons β B ih => simp only [List.map_cons, peval, ih, e0, Int.cast_mul]; ring

theorem ev2_term2 (c : P1) (B : P1) (y z : ℝ) : ev2 y z (term2 c B) = ev1 z c * ev1 y B := by
  unfold term2 ev2
  induction B with
  | nil => simp [peval, ev1]
  | cons β B ih =>
    simp only [List.map_cons, peval, ih, ev1_sm1]
    simp only [ev1, peval, e0]; ring

theorem ev3_term3 (c : P2) (B : P1) (x y z : ℝ) : ev3 x y z (term3 c B) = ev2 y z c * ev1 x B := by
  unfold term3 ev3
  induction B with
  | nil => simp [peval, ev1]
  | cons β B ih =>
    simp only [List.map_cons, peval, ih, ev2_sm2]
    simp only [ev1, peval, e0]; ring

theorem foldr_nonneg {γ : Type} (e : γ → ℝ) (add : γ → γ → γ) (zero : γ)
    (hadd : ∀ a b, e (add a b) = e a + e b) (hzero : e zero = 0) :
    ∀ (l : List γ), (∀ a ∈ l, 0 ≤ e a) → 0 ≤ e (l.foldr add zero)
  | [], _ => by simp [hzero]
  | a :: l, h => by
    simp only [List.foldr_cons, hadd]
    have := foldr_nonneg e add zero hadd hzero l (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have := h a (by simp)
    linarith

theorem zipWith_mem {α β γ : Type} (f : α → β → γ) :
    ∀ (l1 : List α) (l2 : List β) (x : γ), x ∈ List.zipWith f l1 l2 → ∃ a ∈ l1, ∃ b ∈ l2, x = f a b
  | [], _, x, h => by simp at h
  | _ :: _, [], x, h => by simp at h
  | a :: l1, b :: l2, x, h => by
    simp only [List.zipWith_cons_cons, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨a, by simp, b, by simp, rfl⟩
    · obtain ⟨a', ha', b', hb', rfl⟩ := zipWith_mem f l1 l2 x h
      exact ⟨a', List.mem_cons_of_mem _ ha', b', List.mem_cons_of_mem _ hb', rfl⟩

theorem lin1_nonneg (b : List ℤ) (hb : ∀ c ∈ b, 0 ≤ c) (z : ℝ) (h0 : 0 ≤ z) (h1 : z ≤ 1) :
    0 ≤ ev1 z (lin1 b) := by
  unfold lin1
  apply foldr_nonneg (ev1 z) add1 [] (ev1_add z) (ev1_zero z)
  intro a ha
  obtain ⟨c, hc, B, hB, rfl⟩ := zipWith_mem _ _ _ _ ha
  rw [ev1_term1]
  have : (0 : ℝ) ≤ c := by exact_mod_cast hb c hc
  have := basis_nonneg B hB z h0 h1
  positivity

theorem lin2_nonneg (b : List P1) (y z : ℝ) (hb : ∀ c ∈ b, 0 ≤ ev1 z c) (h0 : 0 ≤ y) (h1 : y ≤ 1) :
    0 ≤ ev2 y z (lin2 b) := by
  unfold lin2
  apply foldr_nonneg (ev2 y z) add2 [] (ev2_add y z) (ev2_zero y z)
  intro a ha
  obtain ⟨c, hc, B, hB, rfl⟩ := zipWith_mem _ _ _ _ ha
  rw [ev2_term2]
  have := hb c hc
  have := basis_nonneg B hB y h0 h1
  positivity

theorem lin3_nonneg (b : List P2) (x y z : ℝ) (hb : ∀ c ∈ b, 0 ≤ ev2 y z c) (h0 : 0 ≤ x)
    (h1 : x ≤ 1) : 0 ≤ ev3 x y z (lin3 b) := by
  unfold lin3
  apply foldr_nonneg (ev3 x y z) add3 [] (ev3_add x y z) rfl
  intro a ha
  obtain ⟨c, hc, B, hB, rfl⟩ := zipWith_mem _ _ _ _ ha
  rw [ev3_term3]
  have := hb c hc
  have := basis_nonneg B hB x h0 h1
  positivity

def allNonneg1 (b : List ℤ) : Bool := b.all fun c => decide (0 ≤ c)
def allNonneg2 (b : List (List ℤ)) : Bool := b.all allNonneg1
def allNonneg3 (b : List (List (List ℤ))) : Bool := b.all allNonneg2

theorem lin1_nonneg' (b : List ℤ) (hb : allNonneg1 b = true) (z : ℝ) (h0 : 0 ≤ z) (h1 : z ≤ 1) :
    0 ≤ ev1 z (lin1 b) := by
  apply lin1_nonneg b _ z h0 h1
  intro c hc
  have := List.all_eq_true.mp hb c hc
  simpa using this

theorem bern2_nonneg (b : List (List ℤ)) (hb : allNonneg2 b = true) {y z : ℝ}
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) : 0 ≤ ev2 y z (bern2 b) := by
  apply lin2_nonneg _ y z _ hy0 hy1
  intro c hc
  simp only [List.mem_map] at hc
  obtain ⟨bij, hbij, rfl⟩ := hc
  exact lin1_nonneg' bij (List.all_eq_true.mp hb bij hbij) z hz0 hz1

theorem bern3_nonneg (b : List (List (List ℤ))) (hb : allNonneg3 b = true) {x y z : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    0 ≤ ev3 x y z (bern3 b) := by
  apply lin3_nonneg _ x y z _ hx0 hx1
  intro c hc
  simp only [List.mem_map] at hc
  obtain ⟨bi, hbi, rfl⟩ := hc
  exact bern2_nonneg bi (List.all_eq_true.mp hb bi hbi) hy0 hy1 hz0 hz1

/-! ### Zero test -/

def isZero1 (p : P1) : Bool := p.all fun c => decide (c = 0)
def isZero2 (p : P2) : Bool := p.all isZero1
def isZero3 (p : P3) : Bool := p.all isZero2

theorem peval_zero_of_all {α : Type} (e : α → ℝ) (P : α → Bool) (hP : ∀ a, P a = true → e a = 0) :
    ∀ (p : List α), p.all P = true → ∀ x, peval e p x = 0
  | [], _, x => rfl
  | a :: p, h, x => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp [peval, hP a h.1, peval_zero_of_all e P hP p h.2 x]

theorem ev1_isZero (p : P1) (h : isZero1 p = true) (z : ℝ) : ev1 z p = 0 := by
  unfold ev1
  refine peval_zero_of_all _ (fun c => decide (c = 0)) (fun c hc => ?_) p h z
  simp only [decide_eq_true_eq] at hc
  simp [e0, hc]

theorem ev2_isZero (p : P2) (h : isZero2 p = true) (y z : ℝ) : ev2 y z p = 0 := by
  unfold ev2
  exact peval_zero_of_all _ isZero1 (fun b hb => ev1_isZero b hb z) p h y

theorem ev3_isZero (p : P3) (h : isZero3 p = true) (x y z : ℝ) : ev3 x y z p = 0 := by
  unfold ev3
  exact peval_zero_of_all _ isZero2 (fun b hb => ev2_isZero b hb y z) p h x

/-! ### The box checker -/

/-- `D · 2^(8(kx+ky+kz)) · p((ax+u)/2^kx, (ay+v)/2^ky, (az+w)/2^kz)` has Bernstein coefficients `b`. -/
def checkBox (p : P3) (D : ℕ) (ax kx ay ky az kz : ℕ) (b : List (List (List ℤ))) : Bool :=
  wf3 p && allNonneg3 b &&
    isZero3 (add3 (sm3 D (transform ax kx ay ky az kz p)) (sm3 (-1) (bern3 b)))

theorem checkBox_sound (p : P3) (D : ℕ) (ax kx ay ky az kz : ℕ) (b : List (List (List ℤ)))
    (hD : 0 < D) (hc : checkBox p D ax kx ay ky az kz b = true) (x y z : ℝ)
    (hx0 : (ax : ℝ) / 2 ^ kx ≤ x) (hx1 : x ≤ ((ax : ℝ) + 1) / 2 ^ kx)
    (hy0 : (ay : ℝ) / 2 ^ ky ≤ y) (hy1 : y ≤ ((ay : ℝ) + 1) / 2 ^ ky)
    (hz0 : (az : ℝ) / 2 ^ kz ≤ z) (hz1 : z ≤ ((az : ℝ) + 1) / 2 ^ kz) : 0 ≤ ev3 x y z p := by
  unfold checkBox at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨hwf, hnn⟩, hzero⟩ := hc
  have h0 := ev3_isZero _ hzero (2 ^ kx * x - ax) (2 ^ ky * y - ay) (2 ^ kz * z - az)
  rw [ev3_add, ev3_sm3, ev3_sm3, ev3_transform _ _ _ _ _ _ _ hwf] at h0
  have ex : ((ax : ℝ) + (2 ^ kx * x - ax)) / 2 ^ kx = x := by field_simp; ring
  have ey : ((ay : ℝ) + (2 ^ ky * y - ay)) / 2 ^ ky = y := by field_simp; ring
  have ez : ((az : ℝ) + (2 ^ kz * z - az)) / 2 ^ kz = z := by field_simp; ring
  rw [ex, ey, ez] at h0
  have px : (0 : ℝ) < 2 ^ kx := by positivity
  have py : (0 : ℝ) < 2 ^ ky := by positivity
  have pz : (0 : ℝ) < 2 ^ kz := by positivity
  rw [div_le_iff₀ px] at hx0; rw [le_div_iff₀ px] at hx1
  rw [div_le_iff₀ py] at hy0; rw [le_div_iff₀ py] at hy1
  rw [div_le_iff₀ pz] at hz0; rw [le_div_iff₀ pz] at hz1
  have hb := bern3_nonneg b hnn (x := 2 ^ kx * x - ax) (y := 2 ^ ky * y - ay) (z := 2 ^ kz * z - az)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  have hDpos : (0 : ℝ) < ((D : ℤ) : ℝ) := by exact_mod_cast hD
  have hM : (0 : ℝ) < (2 : ℝ) ^ (8 * kx) * (2 : ℝ) ^ (8 * ky) * (2 : ℝ) ^ (8 * kz) := by positivity
  push_cast at h0 hDpos
  by_contra hneg
  have hneg := not_le.mp hneg
  have : (D : ℝ) * ((2 : ℝ) ^ (8 * kx) * (2 : ℝ) ^ (8 * ky) * (2 : ℝ) ^ (8 * kz) * ev3 x y z p) < 0 :=
    mul_neg_of_pos_of_neg hDpos (mul_neg_of_pos_of_neg hM hneg)
  linarith

/-! ### Two-variable boxes -/

def transform2 (ax kx az kz : ℕ) (p : P2) : P2 :=
  (comp2 ax (dil sm1 (2 ^ kx) 8 (p.map (dil sm0 (2 ^ kz) 8)))).map (comp1 az)

theorem ev2_transform2 (ax kx az kz : ℕ) (p : P2) (hp : wf2 p = true) (u w : ℝ) :
    ev2 u w (transform2 ax kx az kz p) =
      (2 : ℝ) ^ (8 * kx) * (2 : ℝ) ^ (8 * kz) * ev2 ((ax + u) / 2 ^ kx) ((az + w) / 2 ^ kz) p := by
  have step1 : ev2 u w (transform2 ax kx az kz p) =
      ev2 u ((az : ℝ) + w) (comp2 ax (dil sm1 (2 ^ kx) 8 (p.map (dil sm0 (2 ^ kz) 8)))) := by
    unfold transform2 ev2
    rw [peval_map]
    have : (fun a => ev1 w (comp1 az a)) = ev1 ((az : ℝ) + w) := by
      funext a; exact ev1_comp1 az a w
    rw [this]
  rw [step1, ev2_comp2, ev2_dil kx kz p hp]
  push_cast; ring

def checkBox2 (p : P2) (D : ℕ) (ax kx az kz : ℕ) (b : List (List ℤ)) : Bool :=
  wf2 p && allNonneg2 b && isZero2 (add2 (sm2 D (transform2 ax kx az kz p)) (sm2 (-1) (bern2 b)))

theorem checkBox2_sound (p : P2) (D : ℕ) (ax kx az kz : ℕ) (b : List (List ℤ))
    (hD : 0 < D) (hc : checkBox2 p D ax kx az kz b = true) (x z : ℝ)
    (hx0 : (ax : ℝ) / 2 ^ kx ≤ x) (hx1 : x ≤ ((ax : ℝ) + 1) / 2 ^ kx)
    (hz0 : (az : ℝ) / 2 ^ kz ≤ z) (hz1 : z ≤ ((az : ℝ) + 1) / 2 ^ kz) : 0 ≤ ev2 x z p := by
  unfold checkBox2 at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨hwf, hnn⟩, hzero⟩ := hc
  have h0 := ev2_isZero _ hzero (2 ^ kx * x - ax) (2 ^ kz * z - az)
  rw [ev2_add, ev2_sm2, ev2_sm2, ev2_transform2 _ _ _ _ _ hwf] at h0
  have ex : ((ax : ℝ) + (2 ^ kx * x - ax)) / 2 ^ kx = x := by field_simp; ring
  have ez : ((az : ℝ) + (2 ^ kz * z - az)) / 2 ^ kz = z := by field_simp; ring
  rw [ex, ez] at h0
  have px : (0 : ℝ) < 2 ^ kx := by positivity
  have pz : (0 : ℝ) < 2 ^ kz := by positivity
  rw [div_le_iff₀ px] at hx0; rw [le_div_iff₀ px] at hx1
  rw [div_le_iff₀ pz] at hz0; rw [le_div_iff₀ pz] at hz1
  have hb := bern2_nonneg b hnn (y := 2 ^ kx * x - ax) (z := 2 ^ kz * z - az)
    (by linarith) (by linarith) (by linarith) (by linarith)
  have hDpos : (0 : ℝ) < ((D : ℤ) : ℝ) := by exact_mod_cast hD
  have hM : (0 : ℝ) < (2 : ℝ) ^ (8 * kx) * (2 : ℝ) ^ (8 * kz) := by positivity
  push_cast at h0 hDpos
  by_contra hneg
  have hneg := not_le.mp hneg
  have : (D : ℝ) * ((2 : ℝ) ^ (8 * kx) * (2 : ℝ) ^ (8 * kz) * ev2 x z p) < 0 :=
    mul_neg_of_pos_of_neg hDpos (mul_neg_of_pos_of_neg hM hneg)
  linarith

/-! ### Bernstein witnesses computed in the kernel

`toBern*` produces `280^d` times the degree-8 Bernstein coefficients of a polynomial on `[0,1]^d`.
Its correctness is not needed: `checkBox` re-verifies the witness. -/

def bmat : List (List ℤ) := [[280, 0, 0, 0, 0, 0, 0, 0, 0], [280, 35, 0, 0, 0, 0, 0, 0, 0], [280, 70, 10, 0, 0, 0, 0, 0, 0], [280, 105, 30, 5, 0, 0, 0, 0, 0], [280, 140, 60, 20, 4, 0, 0, 0, 0], [280, 175, 100, 50, 20, 5, 0, 0, 0], [280, 210, 150, 100, 60, 30, 10, 0, 0], [280, 245, 210, 175, 140, 105, 70, 35, 0], [280, 280, 280, 280, 280, 280, 280, 280, 280]]

def pad9 {β : Type} (zero : β) (a : List β) : List β := a ++ List.replicate (9 - a.length) zero

def toBernG {β : Type} (zero : β) (add : β → β → β) (smul : ℤ → β → β) (a : List β) : List β :=
  bmat.map fun row => (List.zipWith smul row (pad9 zero a)).foldr add zero

def toBern1 (a : P1) : List ℤ := toBernG 0 add0 sm0 a
def toBern2 (a : P2) : List (List ℤ) := toBernG [] add1 sm1 (a.map toBern1)
def toBern3 (a : P3) : List (List (List ℤ)) := toBernG [] add2 sm2 (a.map toBern2)

/-! ### Correctness of the Bernstein conversion -/

/-- Degree-8 Bernstein evaluation `∑ φ(bᵢ) Bᵢ(x)` of a coefficient list (missing entries count as 0). -/
noncomputable def LbG {β : Type} (φ : β → ℝ) (x : ℝ) (b : List β) (Bs : List P1) : ℝ :=
  (List.zipWith (fun c B => φ c * ev1 x B) b Bs).sum

noncomputable def Lb {β : Type} (φ : β → ℝ) (x : ℝ) (b : List β) : ℝ := LbG φ x b basis

theorem LbG_nil {β : Type} (φ : β → ℝ) (x : ℝ) (Bs : List P1) : LbG φ x [] Bs = 0 := by
  simp [LbG]

theorem LbG_padd {β : Type} (φ : β → ℝ) (add : β → β → β) (hadd : ∀ u v, φ (add u v) = φ u + φ v)
    (x : ℝ) : ∀ (u v : List β) (Bs : List P1), LbG φ x (padd add u v) Bs = LbG φ x u Bs + LbG φ x v Bs
  | [], v, Bs => by simp [padd, LbG]
  | a :: u, [], Bs => by simp [padd, LbG]
  | a :: u, b :: v, [] => by simp [padd, LbG]
  | a :: u, b :: v, B :: Bs => by
    have ih := LbG_padd φ add hadd x u v Bs
    simp only [LbG, padd, List.zipWith_cons_cons, List.sum_cons, hadd] at ih ⊢
    rw [ih]; ring

theorem LbG_map {β : Type} (φ : β → ℝ) (f : β → β) (k : ℝ) (hf : ∀ u, φ (f u) = k * φ u) (x : ℝ) :
    ∀ (u : List β) (Bs : List P1), LbG φ x (u.map f) Bs = k * LbG φ x u Bs
  | [], Bs => by simp [LbG]
  | a :: u, [] => by simp [LbG]
  | a :: u, B :: Bs => by
    have ih := LbG_map φ f k hf x u Bs
    simp only [LbG, List.map_cons, List.zipWith_cons_cons, List.sum_cons, hf] at ih ⊢
    rw [ih]; ring

theorem Lb_nonneg {β : Type} (φ : β → ℝ) (x : ℝ) (b : List β) (hb : ∀ c ∈ b, 0 ≤ φ c)
    (h0 : 0 ≤ x) (h1 : x ≤ 1) : 0 ≤ Lb φ x b := by
  unfold Lb LbG
  apply List.sum_nonneg
  intro t ht
  obtain ⟨c, hc, B, hB, rfl⟩ := zipWith_mem _ _ _ _ ht
  exact mul_nonneg (hb c hc) (basis_nonneg B hB x h0 h1)

theorem peval_append_zero {β : Type} (φ : β → ℝ) (zero : β) (hz : φ zero = 0) (x : ℝ) (n : ℕ) :
    ∀ (a : List β), peval φ (a ++ List.replicate n zero) x = peval φ a x
  | [] => by
    induction n with
    | zero => rfl
    | succ n ih => simp only [List.nil_append, List.replicate_succ, peval, hz] at ih ⊢; rw [ih]; ring
  | a :: l => by simp only [List.cons_append, peval, peval_append_zero φ zero hz x n l]

theorem list9 {β : Type} (l : List β) (h : l.length = 9) :
    ∃ c0 c1 c2 c3 c4 c5 c6 c7 c8, l = [c0, c1, c2, c3, c4, c5, c6, c7, c8] := by
  match l, h with
  | [c0, c1, c2, c3, c4, c5, c6, c7, c8], _ => exact ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, rfl⟩

theorem Lb_toBernG {β : Type} (zero : β) (add : β → β → β) (smul : ℤ → β → β) (φ : β → ℝ)
    (hz : φ zero = 0) (hadd : ∀ u v, φ (add u v) = φ u + φ v) (hsm : ∀ k u, φ (smul k u) = k * φ u)
    (a : List β) (ha : a.length ≤ 9) (x : ℝ) :
    Lb φ x (toBernG zero add smul a) = 280 * peval φ a x := by
  have hlen : (pad9 zero a).length = 9 := by simp [pad9]; omega
  rw [← peval_append_zero φ zero hz x (9 - a.length) a]
  unfold toBernG
  change Lb φ x (bmat.map fun row => (List.zipWith smul row (pad9 zero a)).foldr add zero) =
    280 * peval φ (pad9 zero a) x
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, h⟩ := list9 _ hlen
  rw [h]
  simp only [bmat, basis, Lb, LbG, List.map_cons, List.map_nil, List.zipWith_cons_cons,
    List.zipWith_nil_left, List.foldr_cons, List.foldr_nil, List.sum_cons, List.sum_nil, hadd, hsm,
    hz, peval, ev1, e0]
  push_cast
  ring

theorem Lb_toBern1 (a : P1) (ha : wf1 a = true) (z : ℝ) : Lb e0 z (toBern1 a) = 280 * ev1 z a :=
  Lb_toBernG 0 add0 sm0 e0 e0_zero e0_add e0_sm0 a (by simpa [wf1] using ha) z

theorem L1_add (z : ℝ) (u v : List ℤ) : Lb e0 z (add1 u v) = Lb e0 z u + Lb e0 z v :=
  LbG_padd e0 add0 e0_add z u v basis

theorem L1_sm (z : ℝ) (k : ℤ) (u : List ℤ) : Lb e0 z (sm1 k u) = k * Lb e0 z u :=
  LbG_map e0 (sm0 k) k (e0_sm0 k) z u basis

theorem Lb_toBern2 (a : P2) (ha : wf2 a = true) (y z : ℝ) :
    Lb (Lb e0 z) y (toBern2 a) = 280 ^ 2 * ev2 y z a := by
  unfold wf2 at ha
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ha
  unfold toBern2
  rw [Lb_toBernG [] add1 sm1 (Lb e0 z) (LbG_nil _ _ _) (L1_add z) (L1_sm z) _ (by simpa using ha.1) y,
    peval_map, peval_congr _ (fun c => 280 * ev1 z c) a
      (fun c hc => Lb_toBern1 c (List.all_eq_true.mp ha.2 c hc) z), peval_cmul]
  unfold ev2; ring

theorem L2_add (y z : ℝ) (u v : List (List ℤ)) :
    Lb (Lb e0 z) y (add2 u v) = Lb (Lb e0 z) y u + Lb (Lb e0 z) y v :=
  LbG_padd _ add1 (L1_add z) y u v basis

theorem L2_sm (y z : ℝ) (k : ℤ) (u : List (List ℤ)) :
    Lb (Lb e0 z) y (sm2 k u) = k * Lb (Lb e0 z) y u :=
  LbG_map _ (sm1 k) k (L1_sm z k) y u basis

theorem Lb_toBern3 (a : P3) (ha : wf3 a = true) (x y z : ℝ) :
    Lb (Lb (Lb e0 z) y) x (toBern3 a) = 280 ^ 3 * ev3 x y z a := by
  unfold wf3 at ha
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ha
  unfold toBern3
  rw [Lb_toBernG [] add2 sm2 (Lb (Lb e0 z) y) (LbG_nil _ _ _) (L2_add y z) (L2_sm y z) _
      (by simpa using ha.1) x,
    peval_map, peval_congr _ (fun c => 280 ^ 2 * ev2 y z c) a
      (fun c hc => Lb_toBern2 c (List.all_eq_true.mp ha.2 c hc) y z), peval_cmul]
  unfold ev3; ring

theorem L1_nonneg (b : List ℤ) (hb : allNonneg1 b = true) {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1) :
    0 ≤ Lb e0 z b :=
  Lb_nonneg _ _ _ (fun c hc => by
    have := List.all_eq_true.mp hb c hc
    simp only [decide_eq_true_eq] at this
    simp [e0, this]) h0 h1

theorem L2_nonneg (b : List (List ℤ)) (hb : allNonneg2 b = true) {y z : ℝ}
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) : 0 ≤ Lb (Lb e0 z) y b :=
  Lb_nonneg _ _ _ (fun c hc => L1_nonneg c (List.all_eq_true.mp hb c hc) hz0 hz1) hy0 hy1

theorem L3_nonneg (b : List (List (List ℤ))) (hb : allNonneg3 b = true) {x y z : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    0 ≤ Lb (Lb (Lb e0 z) y) x b :=
  Lb_nonneg _ _ _ (fun c hc => L2_nonneg c (List.all_eq_true.mp hb c hc) hy0 hy1 hz0 hz1) hx0 hx1

def checkFast3 (T : P3) : Bool := wf3 T && allNonneg3 (toBern3 T)

theorem checkFast3_sound (T : P3) (hc : checkFast3 T = true) {x y z : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    0 ≤ ev3 x y z T := by
  unfold checkFast3 at hc
  simp only [Bool.and_eq_true] at hc
  have h := L3_nonneg _ hc.2 hx0 hx1 hy0 hy1 hz0 hz1
  rw [Lb_toBern3 T hc.1] at h
  nlinarith

def checkFast2 (T : P2) : Bool := wf2 T && allNonneg2 (toBern2 T)

theorem checkFast2_sound (T : P2) (hc : checkFast2 T = true) {y z : ℝ}
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) : 0 ≤ ev2 y z T := by
  unfold checkFast2 at hc
  simp only [Bool.and_eq_true] at hc
  have h := L2_nonneg _ hc.2 hy0 hy1 hz0 hz1
  rw [Lb_toBern2 T hc.1] at h
  nlinarith

/-- `p ≥ 0` on the dyadic box `∏ [a/2^k, (a+1)/2^k]`. -/
def checkAuto (p : P3) (ax kx ay ky az kz : ℕ) : Bool :=
  wf3 p && checkFast3 (transform ax kx ay ky az kz p)

theorem checkAuto_sound (p : P3) (ax kx ay ky az kz : ℕ)
    (hc : checkAuto p ax kx ay ky az kz = true) (x y z : ℝ)
    (hx0 : (ax : ℝ) / 2 ^ kx ≤ x) (hx1 : x ≤ ((ax : ℝ) + 1) / 2 ^ kx)
    (hy0 : (ay : ℝ) / 2 ^ ky ≤ y) (hy1 : y ≤ ((ay : ℝ) + 1) / 2 ^ ky)
    (hz0 : (az : ℝ) / 2 ^ kz ≤ z) (hz1 : z ≤ ((az : ℝ) + 1) / 2 ^ kz) : 0 ≤ ev3 x y z p := by
  unfold checkAuto at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨hwf, hT⟩ := hc
  have px : (0 : ℝ) < 2 ^ kx := by positivity
  have py : (0 : ℝ) < 2 ^ ky := by positivity
  have pz : (0 : ℝ) < 2 ^ kz := by positivity
  rw [div_le_iff₀ px] at hx0; rw [le_div_iff₀ px] at hx1
  rw [div_le_iff₀ py] at hy0; rw [le_div_iff₀ py] at hy1
  rw [div_le_iff₀ pz] at hz0; rw [le_div_iff₀ pz] at hz1
  have h := checkFast3_sound _ hT (x := 2 ^ kx * x - ax) (y := 2 ^ ky * y - ay) (z := 2 ^ kz * z - az)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  rw [ev3_transform _ _ _ _ _ _ _ hwf] at h
  have ex : ((ax : ℝ) + (2 ^ kx * x - ax)) / 2 ^ kx = x := by field_simp; ring
  have ey : ((ay : ℝ) + (2 ^ ky * y - ay)) / 2 ^ ky = y := by field_simp; ring
  have ez : ((az : ℝ) + (2 ^ kz * z - az)) / 2 ^ kz = z := by field_simp; ring
  rw [ex, ey, ez] at h
  have hM : (0 : ℝ) < (2 : ℝ) ^ (8 * kx) * (2 : ℝ) ^ (8 * ky) * (2 : ℝ) ^ (8 * kz) := by positivity
  exact (mul_nonneg_iff_of_pos_left hM).mp h

def checkAuto2 (p : P2) (ax kx az kz : ℕ) : Bool :=
  wf2 p && checkFast2 (transform2 ax kx az kz p)

theorem checkAuto2_sound (p : P2) (ax kx az kz : ℕ)
    (hc : checkAuto2 p ax kx az kz = true) (x z : ℝ)
    (hx0 : (ax : ℝ) / 2 ^ kx ≤ x) (hx1 : x ≤ ((ax : ℝ) + 1) / 2 ^ kx)
    (hz0 : (az : ℝ) / 2 ^ kz ≤ z) (hz1 : z ≤ ((az : ℝ) + 1) / 2 ^ kz) : 0 ≤ ev2 x z p := by
  unfold checkAuto2 at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨hwf, hT⟩ := hc
  have px : (0 : ℝ) < 2 ^ kx := by positivity
  have pz : (0 : ℝ) < 2 ^ kz := by positivity
  rw [div_le_iff₀ px] at hx0; rw [le_div_iff₀ px] at hx1
  rw [div_le_iff₀ pz] at hz0; rw [le_div_iff₀ pz] at hz1
  have h := checkFast2_sound _ hT (y := 2 ^ kx * x - ax) (z := 2 ^ kz * z - az)
    (by linarith) (by linarith) (by linarith) (by linarith)
  rw [ev2_transform2 _ _ _ _ _ hwf] at h
  have ex : ((ax : ℝ) + (2 ^ kx * x - ax)) / 2 ^ kx = x := by field_simp; ring
  have ez : ((az : ℝ) + (2 ^ kz * z - az)) / 2 ^ kz = z := by field_simp; ring
  rw [ex, ez] at h
  have hM : (0 : ℝ) < (2 : ℝ) ^ (8 * kx) * (2 : ℝ) ^ (8 * kz) := by positivity
  exact (mul_nonneg_iff_of_pos_left hM).mp h


/-! ## The certificate polynomials -/

noncomputable def Hr (r p q : ℝ) : ℝ :=
  (F9 (r * (1 - p - q) + (p - q)) + F9 (-(r * (1 - p - q)) + (p - q))) / 2 - F9 r

noncomputable def mCp (s : ℝ) : ℝ := (314135 / 512 + 27323 / 128 * s + 19795 / 512 * s ^ 2)
noncomputable def mL (s : ℝ) : ℝ := ((-326453 / 512) + (-52923 / 256) * s + (-14119 / 512) * s ^ 2)
noncomputable def mal (s : ℝ) : ℝ := ((-1350033 / 1024) + (-188127 / 512) * s + (-64637 / 1024) * s ^ 2)
noncomputable def mga (s : ℝ) : ℝ := (126437 / 512 + (-152299 / 1024) * s + (-49587 / 1024) * s ^ 2)
noncomputable def mU (s : ℝ) : ℝ := (719927 / 512 + 80413 / 256 * s + 47405 / 1024 * s ^ 2)
noncomputable def mX (s : ℝ) : ℝ := ((-539579 / 1024) + 89169 / 256 * s + 39949 / 512 * s ^ 2)

noncomputable def g0 (r L U X p q : ℝ) : ℝ :=
  L * (p + q) + U * (p ^ 2 + q ^ 2) + X * (p * q) - Hr r p q

noncomputable def f0 (s p q : ℝ) : ℝ := g0 (15 / 16 + 21 / 400 * s) (mL s) (mU s) (mX s) p q

noncomputable def fP (s p q : ℝ) : ℝ :=
  mCp s + (mL s + mal s) * p + (mL s + mga s) * q + mU s * (p ^ 2 + q ^ 2) + mX s * (p * q) -
    Hr (15 / 16 + 21 / 400 * s) p q

def Pdiag : P2 := [[], [131171847042236328125000, 14278795669921875000000, -120115045695312500000, 1243789257178125000000, 54974015984868750000, 1609401260565000000, 31230875300940000, 389035124856000, 2723245873992], [-688221334960327148437500, -160578288469726562500000, -14338606151566406250000, -3207146970923437500000, -154309294538240625000, -4891885126537500000, -102391883555850000, -1361622936996000, -9531360558972], [1199757067108154296875000, 396616472314453125000000, 57270481623632812500000, 4743079812646875000000, 248464682267681250000, 8548738110675000000, 193256800449300000, 2723245873992000, 19062721117944], [-870791451072692871093750, -313035349768066406250000, -49205769942041015625000, -4436869326208593750000, -252936217680201562500, -9450890495943750000, -230044033899225000, -3404057342490000, -23828401397430], [421350231170654296875000, 163648575439453125000000, 27855577661132812500000, 2726000673046875000000, 168765901713281250000, 6819693111315000000, 177119047121940000, 2723245873992000, 19062721117944], [-135924139022827148437500, -56707959594726562500000, -10411502893066406250000, -1100450986523437500000, -73355878156640625000, -3162840127177500000, -86254130228490000, -1361622936996000, -9531360558972], [28156757354736328125000, 12614227294921875000000, 2472388549804687500000, 276907517578125000000, 19383526230468750000, 868381975125000000, 24314695303500000, 389035124856000, 2723245873992], [-3519594669342041015625, -1576778411865234375000, -309048568725585937500, -34613439697265625000, -2422940778808593750, -108547746890625000, -3039336912937500, -48629390607000, -340405734249]]

theorem Pdiag_box0 : checkAuto2 Pdiag 0 2 0 0 = true := by decide +kernel

theorem Pdiag_leaf0 (S s : ℝ) (h0 : 0 ≤ S) (h0' : S ≤ 1 / 4) (h1 : 0 ≤ s) (h1' : s ≤ 1) :
    0 ≤ ev2 S s Pdiag :=
  checkAuto2_sound Pdiag 0 2 0 0 Pdiag_box0 S s ((by norm_num : ((0 : ℕ) : ℝ) / 2 ^ 2 = 0).trans_le h0) (h0'.trans_eq (by norm_num : (1 / 4 : ℝ) = (((0 : ℕ) : ℝ) + 1) / 2 ^ 2)) ((by norm_num : ((0 : ℕ) : ℝ) / 2 ^ 0 = 0).trans_le h1) (h1'.trans_eq (by norm_num : (1 : ℝ) = (((0 : ℕ) : ℝ) + 1) / 2 ^ 0))

theorem Pdiag_box1 : checkAuto2 Pdiag 2 3 0 0 = true := by decide +kernel

theorem Pdiag_leaf1 (S s : ℝ) (h0 : 1 / 4 ≤ S) (h0' : S ≤ 3 / 8) (h1 : 0 ≤ s) (h1' : s ≤ 1) :
    0 ≤ ev2 S s Pdiag :=
  checkAuto2_sound Pdiag 2 3 0 0 Pdiag_box1 S s ((by norm_num : ((2 : ℕ) : ℝ) / 2 ^ 3 = 1 / 4).trans_le h0) (h0'.trans_eq (by norm_num : (3 / 8 : ℝ) = (((2 : ℕ) : ℝ) + 1) / 2 ^ 3)) ((by norm_num : ((0 : ℕ) : ℝ) / 2 ^ 0 = 0).trans_le h1) (h1'.trans_eq (by norm_num : (1 : ℝ) = (((0 : ℕ) : ℝ) + 1) / 2 ^ 0))

theorem Pdiag_box2 : checkAuto2 Pdiag 12 5 0 1 = true := by decide +kernel

theorem Pdiag_leaf2 (S s : ℝ) (h0 : 3 / 8 ≤ S) (h0' : S ≤ 13 / 32) (h1 : 0 ≤ s) (h1' : s ≤ 1 / 2) :
    0 ≤ ev2 S s Pdiag :=
  checkAuto2_sound Pdiag 12 5 0 1 Pdiag_box2 S s ((by norm_num : ((12 : ℕ) : ℝ) / 2 ^ 5 = 3 / 8).trans_le h0) (h0'.trans_eq (by norm_num : (13 / 32 : ℝ) = (((12 : ℕ) : ℝ) + 1) / 2 ^ 5)) ((by norm_num : ((0 : ℕ) : ℝ) / 2 ^ 1 = 0).trans_le h1) (h1'.trans_eq (by norm_num : (1 / 2 : ℝ) = (((0 : ℕ) : ℝ) + 1) / 2 ^ 1))

theorem Pdiag_box3 : checkAuto2 Pdiag 12 5 1 1 = true := by decide +kernel

theorem Pdiag_leaf3 (S s : ℝ) (h0 : 3 / 8 ≤ S) (h0' : S ≤ 13 / 32) (h1 : 1 / 2 ≤ s) (h1' : s ≤ 1) :
    0 ≤ ev2 S s Pdiag :=
  checkAuto2_sound Pdiag 12 5 1 1 Pdiag_box3 S s ((by norm_num : ((12 : ℕ) : ℝ) / 2 ^ 5 = 3 / 8).trans_le h0) (h0'.trans_eq (by norm_num : (13 / 32 : ℝ) = (((12 : ℕ) : ℝ) + 1) / 2 ^ 5)) ((by norm_num : ((1 : ℕ) : ℝ) / 2 ^ 1 = 1 / 2).trans_le h1) (h1'.trans_eq (by norm_num : (1 : ℝ) = (((1 : ℕ) : ℝ) + 1) / 2 ^ 1))

theorem Pdiag_box4 : checkAuto2 Pdiag 13 5 0 1 = true := by decide +kernel

theorem Pdiag_leaf4 (S s : ℝ) (h0 : 13 / 32 ≤ S) (h0' : S ≤ 7 / 16) (h1 : 0 ≤ s) (h1' : s ≤ 1 / 2) :
    0 ≤ ev2 S s Pdiag :=
  checkAuto2_sound Pdiag 13 5 0 1 Pdiag_box4 S s ((by norm_num : ((13 : ℕ) : ℝ) / 2 ^ 5 = 13 / 32).trans_le h0) (h0'.trans_eq (by norm_num : (7 / 16 : ℝ) = (((13 : ℕ) : ℝ) + 1) / 2 ^ 5)) ((by norm_num : ((0 : ℕ) : ℝ) / 2 ^ 1 = 0).trans_le h1) (h1'.trans_eq (by norm_num : (1 / 2 : ℝ) = (((0 : ℕ) : ℝ) + 1) / 2 ^ 1))

theorem Pdiag_box5 : checkAuto2 Pdiag 26 6 2 2 = true := by decide +kernel

theorem Pdiag_leaf5 (S s : ℝ) (h0 : 13 / 32 ≤ S) (h0' : S ≤ 27 / 64) (h1 : 1 / 2 ≤ s) (h1' : s ≤ 3 / 4) :
    0 ≤ ev2 S s Pdiag :=
  checkAuto2_sound Pdiag 26 6 2 2 Pdiag_box5 S s ((by norm_num : ((26 : ℕ) : ℝ) / 2 ^ 6 = 13 / 32).trans_le h0) (h0'.trans_eq (by norm_num : (27 / 64 : ℝ) = (((26 : ℕ) : ℝ) + 1) / 2 ^ 6)) ((by norm_num : ((2 : ℕ) : ℝ) / 2 ^ 2 = 1 / 2).trans_le h1) (h1'.trans_eq (by norm_num : (3 / 4 : ℝ) = (((2 : ℕ) : ℝ) + 1) / 2 ^ 2))

theorem Pdiag_box6 : checkAuto2 Pdiag 26 6 3 2 = true := by decide +kernel

theorem Pdiag_leaf6 (S s : ℝ) (h0 : 13 / 32 ≤ S) (h0' : S ≤ 27 / 64) (h1 : 3 / 4 ≤ s) (h1' : s ≤ 1) :
    0 ≤ ev2 S s Pdiag :=
  checkAuto2_sound Pdiag 26 6 3 2 Pdiag_box6 S s ((by norm_num : ((26 : ℕ) : ℝ) / 2 ^ 6 = 13 / 32).trans_le h0) (h0'.trans_eq (by norm_num : (27 / 64 : ℝ) = (((26 : ℕ) : ℝ) + 1) / 2 ^ 6)) ((by norm_num : ((3 : ℕ) : ℝ) / 2 ^ 2 = 3 / 4).trans_le h1) (h1'.trans_eq (by norm_num : (1 : ℝ) = (((3 : ℕ) : ℝ) + 1) / 2 ^ 2))

theorem Pdiag_box7 : checkAuto2 Pdiag 27 6 1 1 = true := by decide +kernel

theorem Pdiag_leaf7 (S s : ℝ) (h0 : 27 / 64 ≤ S) (h0' : S ≤ 7 / 16) (h1 : 1 / 2 ≤ s) (h1' : s ≤ 1) :
    0 ≤ ev2 S s Pdiag :=
  checkAuto2_sound Pdiag 27 6 1 1 Pdiag_box7 S s ((by norm_num : ((27 : ℕ) : ℝ) / 2 ^ 6 = 27 / 64).trans_le h0) (h0'.trans_eq (by norm_num : (7 / 16 : ℝ) = (((27 : ℕ) : ℝ) + 1) / 2 ^ 6)) ((by norm_num : ((1 : ℕ) : ℝ) / 2 ^ 1 = 1 / 2).trans_le h1) (h1'.trans_eq (by norm_num : (1 : ℝ) = (((1 : ℕ) : ℝ) + 1) / 2 ^ 1))

theorem Pdiag_box8 : checkAuto2 Pdiag 14 5 0 1 = true := by decide +kernel

theorem Pdiag_leaf8 (S s : ℝ) (h0 : 7 / 16 ≤ S) (h0' : S ≤ 15 / 32) (h1 : 0 ≤ s) (h1' : s ≤ 1 / 2) :
    0 ≤ ev2 S s Pdiag :=
  checkAuto2_sound Pdiag 14 5 0 1 Pdiag_box8 S s ((by norm_num : ((14 : ℕ) : ℝ) / 2 ^ 5 = 7 / 16).trans_le h0) (h0'.trans_eq (by norm_num : (15 / 32 : ℝ) = (((14 : ℕ) : ℝ) + 1) / 2 ^ 5)) ((by norm_num : ((0 : ℕ) : ℝ) / 2 ^ 1 = 0).trans_le h1) (h1'.trans_eq (by norm_num : (1 / 2 : ℝ) = (((0 : ℕ) : ℝ) + 1) / 2 ^ 1))

theorem Pdiag_box9 : checkAuto2 Pdiag 14 5 1 1 = true := by decide +kernel

theorem Pdiag_leaf9 (S s : ℝ) (h0 : 7 / 16 ≤ S) (h0' : S ≤ 15 / 32) (h1 : 1 / 2 ≤ s) (h1' : s ≤ 1) :
    0 ≤ ev2 S s Pdiag :=
  checkAuto2_sound Pdiag 14 5 1 1 Pdiag_box9 S s ((by norm_num : ((14 : ℕ) : ℝ) / 2 ^ 5 = 7 / 16).trans_le h0) (h0'.trans_eq (by norm_num : (15 / 32 : ℝ) = (((14 : ℕ) : ℝ) + 1) / 2 ^ 5)) ((by norm_num : ((1 : ℕ) : ℝ) / 2 ^ 1 = 1 / 2).trans_le h1) (h1'.trans_eq (by norm_num : (1 : ℝ) = (((1 : ℕ) : ℝ) + 1) / 2 ^ 1))

theorem Pdiag_box10 : checkAuto2 Pdiag 15 5 0 0 = true := by decide +kernel

theorem Pdiag_leaf10 (S s : ℝ) (h0 : 15 / 32 ≤ S) (h0' : S ≤ 1 / 2) (h1 : 0 ≤ s) (h1' : s ≤ 1) :
    0 ≤ ev2 S s Pdiag :=
  checkAuto2_sound Pdiag 15 5 0 0 Pdiag_box10 S s ((by norm_num : ((15 : ℕ) : ℝ) / 2 ^ 5 = 15 / 32).trans_le h0) (h0'.trans_eq (by norm_num : (1 / 2 : ℝ) = (((15 : ℕ) : ℝ) + 1) / 2 ^ 5)) ((by norm_num : ((0 : ℕ) : ℝ) / 2 ^ 0 = 0).trans_le h1) (h1'.trans_eq (by norm_num : (1 : ℝ) = (((0 : ℕ) : ℝ) + 1) / 2 ^ 0))

theorem Pdiag_box11 : checkAuto2 Pdiag 1 1 0 0 = true := by decide +kernel

theorem Pdiag_leaf11 (S s : ℝ) (h0 : 1 / 2 ≤ S) (h0' : S ≤ 1) (h1 : 0 ≤ s) (h1' : s ≤ 1) :
    0 ≤ ev2 S s Pdiag :=
  checkAuto2_sound Pdiag 1 1 0 0 Pdiag_box11 S s ((by norm_num : ((1 : ℕ) : ℝ) / 2 ^ 1 = 1 / 2).trans_le h0) (h0'.trans_eq (by norm_num : (1 : ℝ) = (((1 : ℕ) : ℝ) + 1) / 2 ^ 1)) ((by norm_num : ((0 : ℕ) : ℝ) / 2 ^ 0 = 0).trans_le h1) (h1'.trans_eq (by norm_num : (1 : ℝ) = (((0 : ℕ) : ℝ) + 1) / 2 ^ 0))

theorem Pdiag_leaf_sub0 (S s : ℝ) (h0 : 3 / 8 ≤ S) (h0' : S ≤ 7 / 16) (h1 : 0 ≤ s) (h1' : s ≤ 1) :
    0 ≤ ev2 S s Pdiag := by
  rcases le_total S (13 / 32) with c2 | c2
  · rcases le_total s (1 / 2) with c4 | c4
    · exact Pdiag_leaf2 S s (by linarith) (by linarith) (by linarith) (by linarith)
    · exact Pdiag_leaf3 S s (by linarith) (by linarith) (by linarith) (by linarith)
  · rcases le_total s (1 / 2) with c4 | c4
    · exact Pdiag_leaf4 S s (by linarith) (by linarith) (by linarith) (by linarith)
    · rcases le_total S (27 / 64) with c6 | c6
      · rcases le_total s (3 / 4) with c8 | c8
        · exact Pdiag_leaf5 S s (by linarith) (by linarith) (by linarith) (by linarith)
        · exact Pdiag_leaf6 S s (by linarith) (by linarith) (by linarith) (by linarith)
      · exact Pdiag_leaf7 S s (by linarith) (by linarith) (by linarith) (by linarith)

theorem Pdiag_leaf_sub1 (S s : ℝ) (h0 : 7 / 16 ≤ S) (h0' : S ≤ 1 / 2) (h1 : 0 ≤ s) (h1' : s ≤ 1) :
    0 ≤ ev2 S s Pdiag := by
  rcases le_total S (15 / 32) with c2 | c2
  · rcases le_total s (1 / 2) with c4 | c4
    · exact Pdiag_leaf8 S s (by linarith) (by linarith) (by linarith) (by linarith)
    · exact Pdiag_leaf9 S s (by linarith) (by linarith) (by linarith) (by linarith)
  · exact Pdiag_leaf10 S s (by linarith) (by linarith) (by linarith) (by linarith)

theorem Pdiag_nonneg (S s : ℝ) (h0 : 0 ≤ S) (h0' : S ≤ 1) (h1 : 0 ≤ s) (h1' : s ≤ 1) :
    0 ≤ ev2 S s Pdiag := by
  rcases le_total S (1 / 2) with c2 | c2
  · rcases le_total S (1 / 4) with c4 | c4
    · exact Pdiag_leaf0 S s (by linarith) (by linarith) (by linarith) (by linarith)
    · rcases le_total S (3 / 8) with c6 | c6
      · exact Pdiag_leaf1 S s (by linarith) (by linarith) (by linarith) (by linarith)
      · rcases le_total S (7 / 16) with c8 | c8
        · exact Pdiag_leaf_sub0 S s (by linarith) (by linarith) (by linarith) (by linarith)
        · exact Pdiag_leaf_sub1 S s (by linarith) (by linarith) (by linarith) (by linarith)
  · exact Pdiag_leaf11 S s (by linarith) (by linarith) (by linarith) (by linarith)

def Pedge : P2 := [[], [131171847042236328125000, 14278795669921875000000, -120115045695312500000, 1243789257178125000000, 54974015984868750000, 1609401260565000000, 31230875300940000, 389035124856000, 2723245873992], [-1350185839804077148437500, -344047372657226562500000, -30594961073816406250000, -4049055219923437500000, -177123082724240625000, -5262394769257500000, -105849973554570000, -1361622936996000, -9531360558972], [5294927856170654296875000, 1291741569439453125000000, 139657259093132812500000, 8898360858646875000000, 372801053111681250000, 10771795966995000000, 214005340441620000, 2723245873992000, 19062721117944], [-7942667283728942871093750, -1936954924580566406250000, -209978440911791015625000, -13256777157208593750000, -541821017814201562500, -15008535136743750000, -281915383880025000, -3404057342490000, -23828401397430], [7942649528045654296875000, 1937012659189453125000000, 209909658506132812500000, 13290986517046875000000, 537217157529281250000, 14229885965715000000, 246280847096340000, 2723245873992000, 19062721117944], [-5295283351679077148437500, -1290903486407226562500000, -140268140518816406250000, -8800148257523437500000, -346557730450640625000, -8720484767977500000, -138125480209290000, -1361622936996000, -9531360558972], [2266969546417236328125000, 556943228419921875000000, 59033867331304687500000, 3536020115578125000000, 131173538802468750000, 3091439831445000000, 45063235295820000, 389035124856000, 2723245873992], [-585633799513092041015625, -126950294599365234375000, -12039802146975585937500, -652479576697265625000, -22100139396808593750, -479057389610625000, -6497426911657500, -48629390607000, -340405734249]]

theorem Pedge_box0 : checkAuto2 Pedge 0 3 0 0 = true := by decide +kernel

theorem Pedge_leaf0 (p s : ℝ) (h0 : 0 ≤ p) (h0' : p ≤ 1 / 8) (h1 : 0 ≤ s) (h1' : s ≤ 1) :
    0 ≤ ev2 p s Pedge :=
  checkAuto2_sound Pedge 0 3 0 0 Pedge_box0 p s ((by norm_num : ((0 : ℕ) : ℝ) / 2 ^ 3 = 0).trans_le h0) (h0'.trans_eq (by norm_num : (1 / 8 : ℝ) = (((0 : ℕ) : ℝ) + 1) / 2 ^ 3)) ((by norm_num : ((0 : ℕ) : ℝ) / 2 ^ 0 = 0).trans_le h1) (h1'.trans_eq (by norm_num : (1 : ℝ) = (((0 : ℕ) : ℝ) + 1) / 2 ^ 0))

theorem Pedge_box1 : checkAuto2 Pedge 1 3 0 0 = true := by decide +kernel

theorem Pedge_leaf1 (p s : ℝ) (h0 : 1 / 8 ≤ p) (h0' : p ≤ 1 / 4) (h1 : 0 ≤ s) (h1' : s ≤ 1) :
    0 ≤ ev2 p s Pedge :=
  checkAuto2_sound Pedge 1 3 0 0 Pedge_box1 p s ((by norm_num : ((1 : ℕ) : ℝ) / 2 ^ 3 = 1 / 8).trans_le h0) (h0'.trans_eq (by norm_num : (1 / 4 : ℝ) = (((1 : ℕ) : ℝ) + 1) / 2 ^ 3)) ((by norm_num : ((0 : ℕ) : ℝ) / 2 ^ 0 = 0).trans_le h1) (h1'.trans_eq (by norm_num : (1 : ℝ) = (((0 : ℕ) : ℝ) + 1) / 2 ^ 0))

theorem Pedge_box2 : checkAuto2 Pedge 1 2 0 0 = true := by decide +kernel

theorem Pedge_leaf2 (p s : ℝ) (h0 : 1 / 4 ≤ p) (h0' : p ≤ 1 / 2) (h1 : 0 ≤ s) (h1' : s ≤ 1) :
    0 ≤ ev2 p s Pedge :=
  checkAuto2_sound Pedge 1 2 0 0 Pedge_box2 p s ((by norm_num : ((1 : ℕ) : ℝ) / 2 ^ 2 = 1 / 4).trans_le h0) (h0'.trans_eq (by norm_num : (1 / 2 : ℝ) = (((1 : ℕ) : ℝ) + 1) / 2 ^ 2)) ((by norm_num : ((0 : ℕ) : ℝ) / 2 ^ 0 = 0).trans_le h1) (h1'.trans_eq (by norm_num : (1 : ℝ) = (((0 : ℕ) : ℝ) + 1) / 2 ^ 0))

theorem Pedge_box3 : checkAuto2 Pedge 1 1 0 0 = true := by decide +kernel

theorem Pedge_leaf3 (p s : ℝ) (h0 : 1 / 2 ≤ p) (h0' : p ≤ 1) (h1 : 0 ≤ s) (h1' : s ≤ 1) :
    0 ≤ ev2 p s Pedge :=
  checkAuto2_sound Pedge 1 1 0 0 Pedge_box3 p s ((by norm_num : ((1 : ℕ) : ℝ) / 2 ^ 1 = 1 / 2).trans_le h0) (h0'.trans_eq (by norm_num : (1 : ℝ) = (((1 : ℕ) : ℝ) + 1) / 2 ^ 1)) ((by norm_num : ((0 : ℕ) : ℝ) / 2 ^ 0 = 0).trans_le h1) (h1'.trans_eq (by norm_num : (1 : ℝ) = (((0 : ℕ) : ℝ) + 1) / 2 ^ 0))

theorem Pedge_leaf_sub0 (p s : ℝ) (h0 : 0 ≤ p) (h0' : p ≤ 1 / 2) (h1 : 0 ≤ s) (h1' : s ≤ 1) :
    0 ≤ ev2 p s Pedge := by
  rcases le_total p (1 / 4) with c2 | c2
  · rcases le_total p (1 / 8) with c4 | c4
    · exact Pedge_leaf0 p s (by linarith) (by linarith) (by linarith) (by linarith)
    · exact Pedge_leaf1 p s (by linarith) (by linarith) (by linarith) (by linarith)
  · exact Pedge_leaf2 p s (by linarith) (by linarith) (by linarith) (by linarith)

theorem Pedge_nonneg (p s : ℝ) (h0 : 0 ≤ p) (h0' : p ≤ 1) (h1 : 0 ≤ s) (h1' : s ≤ 1) :
    0 ≤ ev2 p s Pedge := by
  rcases le_total p (1 / 2) with c2 | c2
  · exact Pedge_leaf_sub0 p s (by linarith) (by linarith) (by linarith) (by linarith)
  · exact Pedge_leaf3 p s (by linarith) (by linarith) (by linarith) (by linarith)

def Pplus : P3 := [[[402092800000000000000000, 139893760000000000000000, 25337600000000000000000]], [[-219919032957763671875000, -154858164330078125000000, -36671795045695312500000, 1243789257178125000000, 54974015984868750000, 1609401260565000000, 31230875300940000, 389035124856000, 2723245873992], [-512930240000000000000000, -71665600000000000000000, -4816000000000000000000]], [[-688221334960327148437500, -160578288469726562500000, -14338606151566406250000, -3207146970923437500000, -154309294538240625000, -4891885126537500000, -102391883555850000, -1361622936996000, -9531360558972], [], [-661964504843750000000000, -183469084187500000000000, -16256354922250000000000, -841908249000000000000, -22813788186000000000, -370509642720000000, -3458089998720000]], [[1199757067108154296875000, 396616472314453125000000, 57270481623632812500000, 4743079812646875000000, 248464682267681250000, 8548738110675000000, 193256800449300000, 2723245873992000, 19062721117944], [], [4095170789062500000000000, 895125097125000000000000, 82386777469500000000000, 4155281046000000000000, 124336370844000000000, 2223057856320000000, 20748539992320000]], [[-870791451072692871093750, -313035349768066406250000, -49205769942041015625000, -4436869326208593750000, -252936217680201562500, -9450890495943750000, -230044033899225000, -3404057342490000, -23828401397430], [], [-5944602972656250000000000, -1471192454812500000000000, -152495559609750000000000, -8595865719000000000000, -285748210566000000000, -5557644640800000000, -51871349980800000], [], [-1127272860000000000000000, -152727120000000000000000, -8277111360000000000000, -224042112000000000000, -3136589568000000000]], [[421350231170654296875000, 163648575439453125000000, 27855577661132812500000, 2726000673046875000000, 168765901713281250000, 6819693111315000000, 177119047121940000, 2723245873992000, 19062721117944], [], [4794029296875000000000000, 1325025843750000000000000, 153497602125000000000000, 9668817396000000000000, 355904897544000000000, 7410192854400000000, 69161799974400000], [], [2727270000000000000000000, 448338240000000000000000, 28556478720000000000000, 896168448000000000000, 12546358272000000000]], [[-135924139022827148437500, -56707959594726562500000, -10411502893066406250000, -1100450986523437500000, -73355878156640625000, -3162840127177500000, -86254130228490000, -1361622936996000, -9531360558972], [], [-2319771972656250000000000, -708001382812500000000000, -91118689593750000000000, -6355444599000000000000, -254382314886000000000, -5557644640800000000, -51871349980800000], [], [-2639385000000000000000000, -509937120000000000000000, -38282751360000000000000, -1344252672000000000000, -18819537408000000000], [], [-200202240000000000000000, -16257024000000000000000, -455196672000000000000]], [[28156757354736328125000, 12614227294921875000000, 2472388549804687500000, 276907517578125000000, 19383526230468750000, 868381975125000000, 24314695303500000, 389035124856000, 2723245873992], [], [672758789062500000000000, 226046953125000000000000, 31646573437500000000000, 2362944150000000000000, 99243654300000000000, 2223057856320000000, 20748539992320000], [], [1275750000000000000000000, 285768000000000000000000, 24004512000000000000000, 896168448000000000000, 12546358272000000000], [], [290304000000000000000000, 32514048000000000000000, 910393344000000000000]], [[-3519594669342041015625, -1576778411865234375000, -309048568725585937500, -34613439697265625000, -2422940778808593750, -108547746890625000, -3039336912937500, -48629390607000, -340405734249], [], [-112126464843750000000000, -37674492187500000000000, -5274428906250000000000, -393824025000000000000, -16540609050000000000, -370509642720000000, -3458089998720000], [], [-318937500000000000000000, -71442000000000000000000, -6001128000000000000000, -224042112000000000000, -3136589568000000000], [], [-145152000000000000000000, -16257024000000000000000, -455196672000000000000], [], [-5898240000000000000000]]]

theorem Pplus_box0 : checkAuto Pplus 0 1 0 0 0 0 = true := by decide +kernel

theorem Pplus_leaf0 (S l s : ℝ) (h0 : 0 ≤ S) (h0' : S ≤ 1 / 2) (h1 : 0 ≤ l) (h1' : l ≤ 1) (h2 : 0 ≤ s) (h2' : s ≤ 1) :
    0 ≤ ev3 S l s Pplus :=
  checkAuto_sound Pplus 0 1 0 0 0 0 Pplus_box0 S l s ((by norm_num : ((0 : ℕ) : ℝ) / 2 ^ 1 = 0).trans_le h0) (h0'.trans_eq (by norm_num : (1 / 2 : ℝ) = (((0 : ℕ) : ℝ) + 1) / 2 ^ 1)) ((by norm_num : ((0 : ℕ) : ℝ) / 2 ^ 0 = 0).trans_le h1) (h1'.trans_eq (by norm_num : (1 : ℝ) = (((0 : ℕ) : ℝ) + 1) / 2 ^ 0)) ((by norm_num : ((0 : ℕ) : ℝ) / 2 ^ 0 = 0).trans_le h2) (h2'.trans_eq (by norm_num : (1 : ℝ) = (((0 : ℕ) : ℝ) + 1) / 2 ^ 0))

theorem Pplus_box1 : checkAuto Pplus 1 1 0 1 0 0 = true := by decide +kernel

theorem Pplus_leaf1 (S l s : ℝ) (h0 : 1 / 2 ≤ S) (h0' : S ≤ 1) (h1 : 0 ≤ l) (h1' : l ≤ 1 / 2) (h2 : 0 ≤ s) (h2' : s ≤ 1) :
    0 ≤ ev3 S l s Pplus :=
  checkAuto_sound Pplus 1 1 0 1 0 0 Pplus_box1 S l s ((by norm_num : ((1 : ℕ) : ℝ) / 2 ^ 1 = 1 / 2).trans_le h0) (h0'.trans_eq (by norm_num : (1 : ℝ) = (((1 : ℕ) : ℝ) + 1) / 2 ^ 1)) ((by norm_num : ((0 : ℕ) : ℝ) / 2 ^ 1 = 0).trans_le h1) (h1'.trans_eq (by norm_num : (1 / 2 : ℝ) = (((0 : ℕ) : ℝ) + 1) / 2 ^ 1)) ((by norm_num : ((0 : ℕ) : ℝ) / 2 ^ 0 = 0).trans_le h2) (h2'.trans_eq (by norm_num : (1 : ℝ) = (((0 : ℕ) : ℝ) + 1) / 2 ^ 0))

theorem Pplus_box2 : checkAuto Pplus 2 2 1 1 0 0 = true := by decide +kernel

theorem Pplus_leaf2 (S l s : ℝ) (h0 : 1 / 2 ≤ S) (h0' : S ≤ 3 / 4) (h1 : 1 / 2 ≤ l) (h1' : l ≤ 1) (h2 : 0 ≤ s) (h2' : s ≤ 1) :
    0 ≤ ev3 S l s Pplus :=
  checkAuto_sound Pplus 2 2 1 1 0 0 Pplus_box2 S l s ((by norm_num : ((2 : ℕ) : ℝ) / 2 ^ 2 = 1 / 2).trans_le h0) (h0'.trans_eq (by norm_num : (3 / 4 : ℝ) = (((2 : ℕ) : ℝ) + 1) / 2 ^ 2)) ((by norm_num : ((1 : ℕ) : ℝ) / 2 ^ 1 = 1 / 2).trans_le h1) (h1'.trans_eq (by norm_num : (1 : ℝ) = (((1 : ℕ) : ℝ) + 1) / 2 ^ 1)) ((by norm_num : ((0 : ℕ) : ℝ) / 2 ^ 0 = 0).trans_le h2) (h2'.trans_eq (by norm_num : (1 : ℝ) = (((0 : ℕ) : ℝ) + 1) / 2 ^ 0))

theorem Pplus_box3 : checkAuto Pplus 6 3 2 2 0 0 = true := by decide +kernel

theorem Pplus_leaf3 (S l s : ℝ) (h0 : 3 / 4 ≤ S) (h0' : S ≤ 7 / 8) (h1 : 1 / 2 ≤ l) (h1' : l ≤ 3 / 4) (h2 : 0 ≤ s) (h2' : s ≤ 1) :
    0 ≤ ev3 S l s Pplus :=
  checkAuto_sound Pplus 6 3 2 2 0 0 Pplus_box3 S l s ((by norm_num : ((6 : ℕ) : ℝ) / 2 ^ 3 = 3 / 4).trans_le h0) (h0'.trans_eq (by norm_num : (7 / 8 : ℝ) = (((6 : ℕ) : ℝ) + 1) / 2 ^ 3)) ((by norm_num : ((2 : ℕ) : ℝ) / 2 ^ 2 = 1 / 2).trans_le h1) (h1'.trans_eq (by norm_num : (3 / 4 : ℝ) = (((2 : ℕ) : ℝ) + 1) / 2 ^ 2)) ((by norm_num : ((0 : ℕ) : ℝ) / 2 ^ 0 = 0).trans_le h2) (h2'.trans_eq (by norm_num : (1 : ℝ) = (((0 : ℕ) : ℝ) + 1) / 2 ^ 0))

theorem Pplus_box4 : checkAuto Pplus 14 4 4 3 0 0 = true := by decide +kernel

theorem Pplus_leaf4 (S l s : ℝ) (h0 : 7 / 8 ≤ S) (h0' : S ≤ 15 / 16) (h1 : 1 / 2 ≤ l) (h1' : l ≤ 5 / 8) (h2 : 0 ≤ s) (h2' : s ≤ 1) :
    0 ≤ ev3 S l s Pplus :=
  checkAuto_sound Pplus 14 4 4 3 0 0 Pplus_box4 S l s ((by norm_num : ((14 : ℕ) : ℝ) / 2 ^ 4 = 7 / 8).trans_le h0) (h0'.trans_eq (by norm_num : (15 / 16 : ℝ) = (((14 : ℕ) : ℝ) + 1) / 2 ^ 4)) ((by norm_num : ((4 : ℕ) : ℝ) / 2 ^ 3 = 1 / 2).trans_le h1) (h1'.trans_eq (by norm_num : (5 / 8 : ℝ) = (((4 : ℕ) : ℝ) + 1) / 2 ^ 3)) ((by norm_num : ((0 : ℕ) : ℝ) / 2 ^ 0 = 0).trans_le h2) (h2'.trans_eq (by norm_num : (1 : ℝ) = (((0 : ℕ) : ℝ) + 1) / 2 ^ 0))

theorem Pplus_box5 : checkAuto Pplus 15 4 8 4 0 0 = true := by decide +kernel

theorem Pplus_leaf5 (S l s : ℝ) (h0 : 15 / 16 ≤ S) (h0' : S ≤ 1) (h1 : 1 / 2 ≤ l) (h1' : l ≤ 9 / 16) (h2 : 0 ≤ s) (h2' : s ≤ 1) :
    0 ≤ ev3 S l s Pplus :=
  checkAuto_sound Pplus 15 4 8 4 0 0 Pplus_box5 S l s ((by norm_num : ((15 : ℕ) : ℝ) / 2 ^ 4 = 15 / 16).trans_le h0) (h0'.trans_eq (by norm_num : (1 : ℝ) = (((15 : ℕ) : ℝ) + 1) / 2 ^ 4)) ((by norm_num : ((8 : ℕ) : ℝ) / 2 ^ 4 = 1 / 2).trans_le h1) (h1'.trans_eq (by norm_num : (9 / 16 : ℝ) = (((8 : ℕ) : ℝ) + 1) / 2 ^ 4)) ((by norm_num : ((0 : ℕ) : ℝ) / 2 ^ 0 = 0).trans_le h2) (h2'.trans_eq (by norm_num : (1 : ℝ) = (((0 : ℕ) : ℝ) + 1) / 2 ^ 0))

theorem Pplus_box6 : checkAuto Pplus 30 5 9 4 0 0 = true := by decide +kernel

theorem Pplus_leaf6 (S l s : ℝ) (h0 : 15 / 16 ≤ S) (h0' : S ≤ 31 / 32) (h1 : 9 / 16 ≤ l) (h1' : l ≤ 5 / 8) (h2 : 0 ≤ s) (h2' : s ≤ 1) :
    0 ≤ ev3 S l s Pplus :=
  checkAuto_sound Pplus 30 5 9 4 0 0 Pplus_box6 S l s ((by norm_num : ((30 : ℕ) : ℝ) / 2 ^ 5 = 15 / 16).trans_le h0) (h0'.trans_eq (by norm_num : (31 / 32 : ℝ) = (((30 : ℕ) : ℝ) + 1) / 2 ^ 5)) ((by norm_num : ((9 : ℕ) : ℝ) / 2 ^ 4 = 9 / 16).trans_le h1) (h1'.trans_eq (by norm_num : (5 / 8 : ℝ) = (((9 : ℕ) : ℝ) + 1) / 2 ^ 4)) ((by norm_num : ((0 : ℕ) : ℝ) / 2 ^ 0 = 0).trans_le h2) (h2'.trans_eq (by norm_num : (1 : ℝ) = (((0 : ℕ) : ℝ) + 1) / 2 ^ 0))

theorem Pplus_box7 : checkAuto Pplus 31 5 18 5 0 0 = true := by decide +kernel

theorem Pplus_leaf7 (S l s : ℝ) (h0 : 31 / 32 ≤ S) (h0' : S ≤ 1) (h1 : 9 / 16 ≤ l) (h1' : l ≤ 19 / 32) (h2 : 0 ≤ s) (h2' : s ≤ 1) :
    0 ≤ ev3 S l s Pplus :=
  checkAuto_sound Pplus 31 5 18 5 0 0 Pplus_box7 S l s ((by norm_num : ((31 : ℕ) : ℝ) / 2 ^ 5 = 31 / 32).trans_le h0) (h0'.trans_eq (by norm_num : (1 : ℝ) = (((31 : ℕ) : ℝ) + 1) / 2 ^ 5)) ((by norm_num : ((18 : ℕ) : ℝ) / 2 ^ 5 = 9 / 16).trans_le h1) (h1'.trans_eq (by norm_num : (19 / 32 : ℝ) = (((18 : ℕ) : ℝ) + 1) / 2 ^ 5)) ((by norm_num : ((0 : ℕ) : ℝ) / 2 ^ 0 = 0).trans_le h2) (h2'.trans_eq (by norm_num : (1 : ℝ) = (((0 : ℕ) : ℝ) + 1) / 2 ^ 0))

theorem Pplus_box8 : checkAuto Pplus 31 5 19 5 0 0 = true := by decide +kernel

theorem Pplus_leaf8 (S l s : ℝ) (h0 : 31 / 32 ≤ S) (h0' : S ≤ 1) (h1 : 19 / 32 ≤ l) (h1' : l ≤ 5 / 8) (h2 : 0 ≤ s) (h2' : s ≤ 1) :
    0 ≤ ev3 S l s Pplus :=
  checkAuto_sound Pplus 31 5 19 5 0 0 Pplus_box8 S l s ((by norm_num : ((31 : ℕ) : ℝ) / 2 ^ 5 = 31 / 32).trans_le h0) (h0'.trans_eq (by norm_num : (1 : ℝ) = (((31 : ℕ) : ℝ) + 1) / 2 ^ 5)) ((by norm_num : ((19 : ℕ) : ℝ) / 2 ^ 5 = 19 / 32).trans_le h1) (h1'.trans_eq (by norm_num : (5 / 8 : ℝ) = (((19 : ℕ) : ℝ) + 1) / 2 ^ 5)) ((by norm_num : ((0 : ℕ) : ℝ) / 2 ^ 0 = 0).trans_le h2) (h2'.trans_eq (by norm_num : (1 : ℝ) = (((0 : ℕ) : ℝ) + 1) / 2 ^ 0))

theorem Pplus_box9 : checkAuto Pplus 7 3 5 3 0 0 = true := by decide +kernel

theorem Pplus_leaf9 (S l s : ℝ) (h0 : 7 / 8 ≤ S) (h0' : S ≤ 1) (h1 : 5 / 8 ≤ l) (h1' : l ≤ 3 / 4) (h2 : 0 ≤ s) (h2' : s ≤ 1) :
    0 ≤ ev3 S l s Pplus :=
  checkAuto_sound Pplus 7 3 5 3 0 0 Pplus_box9 S l s ((by norm_num : ((7 : ℕ) : ℝ) / 2 ^ 3 = 7 / 8).trans_le h0) (h0'.trans_eq (by norm_num : (1 : ℝ) = (((7 : ℕ) : ℝ) + 1) / 2 ^ 3)) ((by norm_num : ((5 : ℕ) : ℝ) / 2 ^ 3 = 5 / 8).trans_le h1) (h1'.trans_eq (by norm_num : (3 / 4 : ℝ) = (((5 : ℕ) : ℝ) + 1) / 2 ^ 3)) ((by norm_num : ((0 : ℕ) : ℝ) / 2 ^ 0 = 0).trans_le h2) (h2'.trans_eq (by norm_num : (1 : ℝ) = (((0 : ℕ) : ℝ) + 1) / 2 ^ 0))

theorem Pplus_box10 : checkAuto Pplus 6 3 6 3 0 0 = true := by decide +kernel

theorem Pplus_leaf10 (S l s : ℝ) (h0 : 3 / 4 ≤ S) (h0' : S ≤ 7 / 8) (h1 : 3 / 4 ≤ l) (h1' : l ≤ 7 / 8) (h2 : 0 ≤ s) (h2' : s ≤ 1) :
    0 ≤ ev3 S l s Pplus :=
  checkAuto_sound Pplus 6 3 6 3 0 0 Pplus_box10 S l s ((by norm_num : ((6 : ℕ) : ℝ) / 2 ^ 3 = 3 / 4).trans_le h0) (h0'.trans_eq (by norm_num : (7 / 8 : ℝ) = (((6 : ℕ) : ℝ) + 1) / 2 ^ 3)) ((by norm_num : ((6 : ℕ) : ℝ) / 2 ^ 3 = 3 / 4).trans_le h1) (h1'.trans_eq (by norm_num : (7 / 8 : ℝ) = (((6 : ℕ) : ℝ) + 1) / 2 ^ 3)) ((by norm_num : ((0 : ℕ) : ℝ) / 2 ^ 0 = 0).trans_le h2) (h2'.trans_eq (by norm_num : (1 : ℝ) = (((0 : ℕ) : ℝ) + 1) / 2 ^ 0))

theorem Pplus_box11 : checkAuto Pplus 12 4 14 4 0 0 = true := by decide +kernel

theorem Pplus_leaf11 (S l s : ℝ) (h0 : 3 / 4 ≤ S) (h0' : S ≤ 13 / 16) (h1 : 7 / 8 ≤ l) (h1' : l ≤ 15 / 16) (h2 : 0 ≤ s) (h2' : s ≤ 1) :
    0 ≤ ev3 S l s Pplus :=
  checkAuto_sound Pplus 12 4 14 4 0 0 Pplus_box11 S l s ((by norm_num : ((12 : ℕ) : ℝ) / 2 ^ 4 = 3 / 4).trans_le h0) (h0'.trans_eq (by norm_num : (13 / 16 : ℝ) = (((12 : ℕ) : ℝ) + 1) / 2 ^ 4)) ((by norm_num : ((14 : ℕ) : ℝ) / 2 ^ 4 = 7 / 8).trans_le h1) (h1'.trans_eq (by norm_num : (15 / 16 : ℝ) = (((14 : ℕ) : ℝ) + 1) / 2 ^ 4)) ((by norm_num : ((0 : ℕ) : ℝ) / 2 ^ 0 = 0).trans_le h2) (h2'.trans_eq (by norm_num : (1 : ℝ) = (((0 : ℕ) : ℝ) + 1) / 2 ^ 0))

theorem Pplus_box12 : checkAuto Pplus 24 5 30 5 0 0 = true := by decide +kernel

theorem Pplus_leaf12 (S l s : ℝ) (h0 : 3 / 4 ≤ S) (h0' : S ≤ 25 / 32) (h1 : 15 / 16 ≤ l) (h1' : l ≤ 31 / 32) (h2 : 0 ≤ s) (h2' : s ≤ 1) :
    0 ≤ ev3 S l s Pplus :=
  checkAuto_sound Pplus 24 5 30 5 0 0 Pplus_box12 S l s ((by norm_num : ((24 : ℕ) : ℝ) / 2 ^ 5 = 3 / 4).trans_le h0) (h0'.trans_eq (by norm_num : (25 / 32 : ℝ) = (((24 : ℕ) : ℝ) + 1) / 2 ^ 5)) ((by norm_num : ((30 : ℕ) : ℝ) / 2 ^ 5 = 15 / 16).trans_le h1) (h1'.trans_eq (by norm_num : (31 / 32 : ℝ) = (((30 : ℕ) : ℝ) + 1) / 2 ^ 5)) ((by norm_num : ((0 : ℕ) : ℝ) / 2 ^ 0 = 0).trans_le h2) (h2'.trans_eq (by norm_num : (1 : ℝ) = (((0 : ℕ) : ℝ) + 1) / 2 ^ 0))

theorem Pplus_box13 : checkAuto Pplus 24 5 31 5 0 1 = true := by decide +kernel

theorem Pplus_leaf13 (S l s : ℝ) (h0 : 3 / 4 ≤ S) (h0' : S ≤ 25 / 32) (h1 : 31 / 32 ≤ l) (h1' : l ≤ 1) (h2 : 0 ≤ s) (h2' : s ≤ 1 / 2) :
    0 ≤ ev3 S l s Pplus :=
  checkAuto_sound Pplus 24 5 31 5 0 1 Pplus_box13 S l s ((by norm_num : ((24 : ℕ) : ℝ) / 2 ^ 5 = 3 / 4).trans_le h0) (h0'.trans_eq (by norm_num : (25 / 32 : ℝ) = (((24 : ℕ) : ℝ) + 1) / 2 ^ 5)) ((by norm_num : ((31 : ℕ) : ℝ) / 2 ^ 5 = 31 / 32).trans_le h1) (h1'.trans_eq (by norm_num : (1 : ℝ) = (((31 : ℕ) : ℝ) + 1) / 2 ^ 5)) ((by norm_num : ((0 : ℕ) : ℝ) / 2 ^ 1 = 0).trans_le h2) (h2'.trans_eq (by norm_num : (1 / 2 : ℝ) = (((0 : ℕ) : ℝ) + 1) / 2 ^ 1))

theorem Pplus_box14 : checkAuto Pplus 24 5 31 5 1 1 = true := by decide +kernel

theorem Pplus_leaf14 (S l s : ℝ) (h0 : 3 / 4 ≤ S) (h0' : S ≤ 25 / 32) (h1 : 31 / 32 ≤ l) (h1' : l ≤ 1) (h2 : 1 / 2 ≤ s) (h2' : s ≤ 1) :
    0 ≤ ev3 S l s Pplus :=
  checkAuto_sound Pplus 24 5 31 5 1 1 Pplus_box14 S l s ((by norm_num : ((24 : ℕ) : ℝ) / 2 ^ 5 = 3 / 4).trans_le h0) (h0'.trans_eq (by norm_num : (25 / 32 : ℝ) = (((24 : ℕ) : ℝ) + 1) / 2 ^ 5)) ((by norm_num : ((31 : ℕ) : ℝ) / 2 ^ 5 = 31 / 32).trans_le h1) (h1'.trans_eq (by norm_num : (1 : ℝ) = (((31 : ℕ) : ℝ) + 1) / 2 ^ 5)) ((by norm_num : ((1 : ℕ) : ℝ) / 2 ^ 1 = 1 / 2).trans_le h2) (h2'.trans_eq (by norm_num : (1 : ℝ) = (((1 : ℕ) : ℝ) + 1) / 2 ^ 1))

theorem Pplus_box15 : checkAuto Pplus 25 5 30 5 0 0 = true := by decide +kernel

theorem Pplus_leaf15 (S l s : ℝ) (h0 : 25 / 32 ≤ S) (h0' : S ≤ 13 / 16) (h1 : 15 / 16 ≤ l) (h1' : l ≤ 31 / 32) (h2 : 0 ≤ s) (h2' : s ≤ 1) :
    0 ≤ ev3 S l s Pplus :=
  checkAuto_sound Pplus 25 5 30 5 0 0 Pplus_box15 S l s ((by norm_num : ((25 : ℕ) : ℝ) / 2 ^ 5 = 25 / 32).trans_le h0) (h0'.trans_eq (by norm_num : (13 / 16 : ℝ) = (((25 : ℕ) : ℝ) + 1) / 2 ^ 5)) ((by norm_num : ((30 : ℕ) : ℝ) / 2 ^ 5 = 15 / 16).trans_le h1) (h1'.trans_eq (by norm_num : (31 / 32 : ℝ) = (((30 : ℕ) : ℝ) + 1) / 2 ^ 5)) ((by norm_num : ((0 : ℕ) : ℝ) / 2 ^ 0 = 0).trans_le h2) (h2'.trans_eq (by norm_num : (1 : ℝ) = (((0 : ℕ) : ℝ) + 1) / 2 ^ 0))

theorem Pplus_box16 : checkAuto Pplus 25 5 31 5 0 1 = true := by decide +kernel

theorem Pplus_leaf16 (S l s : ℝ) (h0 : 25 / 32 ≤ S) (h0' : S ≤ 13 / 16) (h1 : 31 / 32 ≤ l) (h1' : l ≤ 1) (h2 : 0 ≤ s) (h2' : s ≤ 1 / 2) :
    0 ≤ ev3 S l s Pplus :=
  checkAuto_sound Pplus 25 5 31 5 0 1 Pplus_box16 S l s ((by norm_num : ((25 : ℕ) : ℝ) / 2 ^ 5 = 25 / 32).trans_le h0) (h0'.trans_eq (by norm_num : (13 / 16 : ℝ) = (((25 : ℕ) : ℝ) + 1) / 2 ^ 5)) ((by norm_num : ((31 : ℕ) : ℝ) / 2 ^ 5 = 31 / 32).trans_le h1) (h1'.trans_eq (by norm_num : (1 : ℝ) = (((31 : ℕ) : ℝ) + 1) / 2 ^ 5)) ((by norm_num : ((0 : ℕ) : ℝ) / 2 ^ 1 = 0).trans_le h2) (h2'.trans_eq (by norm_num : (1 / 2 : ℝ) = (((0 : ℕ) : ℝ) + 1) / 2 ^ 1))

theorem Pplus_box17 : checkAuto Pplus 50 6 31 5 1 1 = true := by decide +kernel

theorem Pplus_leaf17 (S l s : ℝ) (h0 : 25 / 32 ≤ S) (h0' : S ≤ 51 / 64) (h1 : 31 / 32 ≤ l) (h1' : l ≤ 1) (h2 : 1 / 2 ≤ s) (h2' : s ≤ 1) :
    0 ≤ ev3 S l s Pplus :=
  checkAuto_sound Pplus 50 6 31 5 1 1 Pplus_box17 S l s ((by norm_num : ((50 : ℕ) : ℝ) / 2 ^ 6 = 25 / 32).trans_le h0) (h0'.trans_eq (by norm_num : (51 / 64 : ℝ) = (((50 : ℕ) : ℝ) + 1) / 2 ^ 6)) ((by norm_num : ((31 : ℕ) : ℝ) / 2 ^ 5 = 31 / 32).trans_le h1) (h1'.trans_eq (by norm_num : (1 : ℝ) = (((31 : ℕ) : ℝ) + 1) / 2 ^ 5)) ((by norm_num : ((1 : ℕ) : ℝ) / 2 ^ 1 = 1 / 2).trans_le h2) (h2'.trans_eq (by norm_num : (1 : ℝ) = (((1 : ℕ) : ℝ) + 1) / 2 ^ 1))

theorem Pplus_box18 : checkAuto Pplus 51 6 31 5 1 1 = true := by decide +kernel

theorem Pplus_leaf18 (S l s : ℝ) (h0 : 51 / 64 ≤ S) (h0' : S ≤ 13 / 16) (h1 : 31 / 32 ≤ l) (h1' : l ≤ 1) (h2 : 1 / 2 ≤ s) (h2' : s ≤ 1) :
    0 ≤ ev3 S l s Pplus :=
  checkAuto_sound Pplus 51 6 31 5 1 1 Pplus_box18 S l s ((by norm_num : ((51 : ℕ) : ℝ) / 2 ^ 6 = 51 / 64).trans_le h0) (h0'.trans_eq (by norm_num : (13 / 16 : ℝ) = (((51 : ℕ) : ℝ) + 1) / 2 ^ 6)) ((by norm_num : ((31 : ℕ) : ℝ) / 2 ^ 5 = 31 / 32).trans_le h1) (h1'.trans_eq (by norm_num : (1 : ℝ) = (((31 : ℕ) : ℝ) + 1) / 2 ^ 5)) ((by norm_num : ((1 : ℕ) : ℝ) / 2 ^ 1 = 1 / 2).trans_le h2) (h2'.trans_eq (by norm_num : (1 : ℝ) = (((1 : ℕ) : ℝ) + 1) / 2 ^ 1))

theorem Pplus_box19 : checkAuto Pplus 13 4 7 3 0 0 = true := by decide +kernel

theorem Pplus_leaf19 (S l s : ℝ) (h0 : 13 / 16 ≤ S) (h0' : S ≤ 7 / 8) (h1 : 7 / 8 ≤ l) (h1' : l ≤ 1) (h2 : 0 ≤ s) (h2' : s ≤ 1) :
    0 ≤ ev3 S l s Pplus :=
  checkAuto_sound Pplus 13 4 7 3 0 0 Pplus_box19 S l s ((by norm_num : ((13 : ℕ) : ℝ) / 2 ^ 4 = 13 / 16).trans_le h0) (h0'.trans_eq (by norm_num : (7 / 8 : ℝ) = (((13 : ℕ) : ℝ) + 1) / 2 ^ 4)) ((by norm_num : ((7 : ℕ) : ℝ) / 2 ^ 3 = 7 / 8).trans_le h1) (h1'.trans_eq (by norm_num : (1 : ℝ) = (((7 : ℕ) : ℝ) + 1) / 2 ^ 3)) ((by norm_num : ((0 : ℕ) : ℝ) / 2 ^ 0 = 0).trans_le h2) (h2'.trans_eq (by norm_num : (1 : ℝ) = (((0 : ℕ) : ℝ) + 1) / 2 ^ 0))

theorem Pplus_box20 : checkAuto Pplus 7 3 3 2 0 0 = true := by decide +kernel

theorem Pplus_leaf20 (S l s : ℝ) (h0 : 7 / 8 ≤ S) (h0' : S ≤ 1) (h1 : 3 / 4 ≤ l) (h1' : l ≤ 1) (h2 : 0 ≤ s) (h2' : s ≤ 1) :
    0 ≤ ev3 S l s Pplus :=
  checkAuto_sound Pplus 7 3 3 2 0 0 Pplus_box20 S l s ((by norm_num : ((7 : ℕ) : ℝ) / 2 ^ 3 = 7 / 8).trans_le h0) (h0'.trans_eq (by norm_num : (1 : ℝ) = (((7 : ℕ) : ℝ) + 1) / 2 ^ 3)) ((by norm_num : ((3 : ℕ) : ℝ) / 2 ^ 2 = 3 / 4).trans_le h1) (h1'.trans_eq (by norm_num : (1 : ℝ) = (((3 : ℕ) : ℝ) + 1) / 2 ^ 2)) ((by norm_num : ((0 : ℕ) : ℝ) / 2 ^ 0 = 0).trans_le h2) (h2'.trans_eq (by norm_num : (1 : ℝ) = (((0 : ℕ) : ℝ) + 1) / 2 ^ 0))

theorem Pplus_leaf_sub0 (S l s : ℝ) (h0 : 3 / 4 ≤ S) (h0' : S ≤ 25 / 32) (h1 : 15 / 16 ≤ l) (h1' : l ≤ 1) (h2 : 0 ≤ s) (h2' : s ≤ 1) :
    0 ≤ ev3 S l s Pplus := by
  rcases le_total l (31 / 32) with c2 | c2
  · exact Pplus_leaf12 S l s (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  · rcases le_total s (1 / 2) with c4 | c4
    · exact Pplus_leaf13 S l s (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    · exact Pplus_leaf14 S l s (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)

theorem Pplus_leaf_sub1 (S l s : ℝ) (h0 : 25 / 32 ≤ S) (h0' : S ≤ 13 / 16) (h1 : 15 / 16 ≤ l) (h1' : l ≤ 1) (h2 : 0 ≤ s) (h2' : s ≤ 1) :
    0 ≤ ev3 S l s Pplus := by
  rcases le_total l (31 / 32) with c2 | c2
  · exact Pplus_leaf15 S l s (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  · rcases le_total s (1 / 2) with c4 | c4
    · exact Pplus_leaf16 S l s (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    · rcases le_total S (51 / 64) with c6 | c6
      · exact Pplus_leaf17 S l s (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      · exact Pplus_leaf18 S l s (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)

theorem Pplus_leaf_sub2 (S l s : ℝ) (h0 : 7 / 8 ≤ S) (h0' : S ≤ 1) (h1 : 1 / 2 ≤ l) (h1' : l ≤ 3 / 4) (h2 : 0 ≤ s) (h2' : s ≤ 1) :
    0 ≤ ev3 S l s Pplus := by
  rcases le_total l (5 / 8) with c2 | c2
  · rcases le_total S (15 / 16) with c4 | c4
    · exact Pplus_leaf4 S l s (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    · rcases le_total l (9 / 16) with c6 | c6
      · exact Pplus_leaf5 S l s (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      · rcases le_total S (31 / 32) with c8 | c8
        · exact Pplus_leaf6 S l s (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
        · rcases le_total l (19 / 32) with c10 | c10
          · exact Pplus_leaf7 S l s (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
          · exact Pplus_leaf8 S l s (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  · exact Pplus_leaf9 S l s (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)

theorem Pplus_nonneg (S l s : ℝ) (h0 : 0 ≤ S) (h0' : S ≤ 1) (h1 : 0 ≤ l) (h1' : l ≤ 1) (h2 : 0 ≤ s) (h2' : s ≤ 1) :
    0 ≤ ev3 S l s Pplus := by
  rcases le_total S (1 / 2) with c2 | c2
  · exact Pplus_leaf0 S l s (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  · rcases le_total l (1 / 2) with c4 | c4
    · exact Pplus_leaf1 S l s (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    · rcases le_total S (3 / 4) with c6 | c6
      · exact Pplus_leaf2 S l s (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      · rcases le_total S (7 / 8) with c8 | c8
        · rcases le_total l (3 / 4) with c10 | c10
          · exact Pplus_leaf3 S l s (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
          · rcases le_total l (7 / 8) with c12 | c12
            · exact Pplus_leaf10 S l s (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
            · rcases le_total S (13 / 16) with c14 | c14
              · rcases le_total l (15 / 16) with c16 | c16
                · exact Pplus_leaf11 S l s (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
                · rcases le_total S (25 / 32) with c18 | c18
                  · exact Pplus_leaf_sub0 S l s (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
                  · exact Pplus_leaf_sub1 S l s (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
              · exact Pplus_leaf19 S l s (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
        · rcases le_total l (3 / 4) with c10 | c10
          · exact Pplus_leaf_sub2 S l s (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
          · exact Pplus_leaf20 S l s (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)

theorem Pdiag_eval (S s : ℝ) : ev2 S s Pdiag = 655360000000000000000 * f0 s (S / 2) (S / 2) := by
  simp only [ev3, ev2, ev1, peval, e0, Pdiag, f0, g0, fP, Hr, F9, mCp, mL, mal, mga, mU, mX]
  push_cast
  ring

theorem Pedge_eval (p s : ℝ) : ev2 p s Pedge = 655360000000000000000 * f0 s p 0 := by
  simp only [ev3, ev2, ev1, peval, e0, Pedge, f0, g0, fP, Hr, F9, mCp, mL, mal, mga, mU, mX]
  push_cast
  ring

theorem Pplus_eval (S l s : ℝ) :
    ev3 S l s Pplus = 655360000000000000000 * fP s (S * (1 + l) / 2) (S * (1 - l) / 2) := by
  simp only [ev3, ev2, ev1, peval, e0, Pplus, f0, g0, fP, Hr, F9, mCp, mL, mal, mga, mU, mX]
  push_cast
  ring

theorem al_le_ga (s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1) : mal s ≤ mga s := by
  have ha : 0 ≤ s := h0
  have hb : 0 ≤ 1 - s := by linarith
  unfold mal mga
  nlinarith [mul_nonneg (pow_nonneg ha 0) (pow_nonneg hb 2), mul_nonneg (pow_nonneg ha 1) (pow_nonneg hb 1), mul_nonneg (pow_nonneg ha 2) (pow_nonneg hb 0)]

theorem Hr_symm (r p q : ℝ) : Hr r p q = Hr r q p := by
  unfold Hr F9; ring

theorem Hr_zero (r : ℝ) : Hr r 0 0 = 0 := by
  unfold Hr F9; ring

theorem diag_nonneg (s S : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (h0 : 0 ≤ S) (h1 : S ≤ 1) :
    0 ≤ f0 s (S / 2) (S / 2) := by
  have := Pdiag_nonneg S s h0 h1 hs0 hs1
  rw [Pdiag_eval] at this
  linarith

theorem edge_nonneg (s p : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    0 ≤ f0 s p 0 := by
  have := Pedge_nonneg p s h0 h1 hs0 hs1
  rw [Pedge_eval] at this
  linarith

theorem key0 (r L U X p q : ℝ) :
    (p + q) ^ 2 * g0 r L U X p q =
      ((p + q) ^ 2 - (p - q) ^ 2) * g0 r L U X ((p + q) / 2) ((p + q) / 2) +
      (p - q) ^ 2 * g0 r L U X (p + q) 0 +
      (126 + 1260 * (r * (1 - (p + q))) ^ 2 + 630 * (r * (1 - (p + q))) ^ 4) *
        ((p - q) ^ 2 * (p + q) ^ 4 - (p + q) ^ 2 * (p - q) ^ 4) +
      (84 + 252 * (r * (1 - (p + q))) ^ 2) * ((p - q) ^ 2 * (p + q) ^ 6 - (p + q) ^ 2 * (p - q) ^ 6) +
      9 * ((p - q) ^ 2 * (p + q) ^ 8 - (p + q) ^ 2 * (p - q) ^ 8) := by
  unfold g0 Hr F9; ring

theorem gap_nonneg (D S : ℝ) (hw : D ^ 2 ≤ S ^ 2) (k : ℕ) :
    0 ≤ D ^ 2 * S ^ (2 * k + 2) - S ^ 2 * D ^ (2 * k + 2) := by
  have hw0 : 0 ≤ D ^ 2 := sq_nonneg D
  have h1 : (D ^ 2) ^ k ≤ (S ^ 2) ^ k := pow_le_pow_left₀ hw0 hw k
  have e1 : D ^ 2 * S ^ (2 * k + 2) - S ^ 2 * D ^ (2 * k + 2) =
      D ^ 2 * S ^ 2 * ((S ^ 2) ^ k - (D ^ 2) ^ k) := by ring
  rw [e1]
  exact mul_nonneg (mul_nonneg hw0 (sq_nonneg S)) (by linarith)

theorem key0_nonneg (r L U X p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hd : 0 ≤ g0 r L U X ((p + q) / 2) ((p + q) / 2)) (he : 0 ≤ g0 r L U X (p + q) 0) :
    0 ≤ (p + q) ^ 2 * g0 r L U X p q := by
  have hw : (p - q) ^ 2 ≤ (p + q) ^ 2 := by nlinarith [mul_nonneg hp hq]
  have k1 := gap_nonneg (p - q) (p + q) hw 1
  have k2 := gap_nonneg (p - q) (p + q) hw 2
  have k3 := gap_nonneg (p - q) (p + q) hw 3
  norm_num at k1 k2 k3
  rw [key0]
  have hm2 : 0 ≤ (r * (1 - (p + q))) ^ 2 := sq_nonneg _
  have hm4 : 0 ≤ (r * (1 - (p + q))) ^ 4 := by positivity
  refine add_nonneg (add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_) ?_
  · exact mul_nonneg (by linarith) hd
  · exact mul_nonneg (sq_nonneg _) he
  · exact mul_nonneg (by positivity) (sub_nonneg.2 k1)
  · exact mul_nonneg (by positivity) (sub_nonneg.2 k2)
  · exact mul_nonneg (by norm_num) (sub_nonneg.2 k3)

theorem state0 (s p q : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpq : p + q ≤ 1) : 0 ≤ f0 s p q := by
  have hS0 : 0 ≤ p + q := by linarith
  have hd := diag_nonneg s (p + q) hs0 hs1 hS0 hpq
  have he := edge_nonneg s (p + q) hs0 hs1 hS0 hpq
  have h := key0_nonneg _ _ _ _ p q hp hq hd he
  rcases eq_or_lt_of_le hS0 with h0 | h0
  · have hp0 : p = 0 := by linarith
    have hq0 : q = 0 := by linarith
    subst hp0; subst hq0
    simp [f0, g0, Hr_zero]
  · have hS2 : 0 < (p + q) ^ 2 := by positivity
    exact le_of_mul_le_mul_left (by rw [mul_zero]; exact h) hS2

theorem stateP_ge (s p q : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpq : p + q ≤ 1) (hqp : q ≤ p) : 0 ≤ fP s p q := by
  have hS0 : 0 ≤ p + q := by linarith
  obtain ⟨l, hl0, hl1, hpl, hql⟩ : ∃ l : ℝ, 0 ≤ l ∧ l ≤ 1 ∧ p = (p + q) * (1 + l) / 2 ∧
      q = (p + q) * (1 - l) / 2 := by
    rcases eq_or_lt_of_le hS0 with h | h
    · exact ⟨0, le_refl _, by norm_num, by linarith, by linarith⟩
    · have hne : p + q ≠ 0 := ne_of_gt h
      have hc : (p + q) * ((p - q) / (p + q)) = p - q := by field_simp
      refine ⟨(p - q) / (p + q), div_nonneg (by linarith) hS0, (div_le_one h).mpr (by linarith),
        by linarith, by linarith⟩
  have := Pplus_nonneg (p + q) l s hS0 hpq hl0 hl1 hs0 hs1
  rw [Pplus_eval, ← hpl, ← hql] at this
  linarith

theorem stateP (s p q : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpq : p + q ≤ 1) : 0 ≤ fP s p q := by
  rcases le_total q p with h | h
  · exact stateP_ge s p q hs0 hs1 hp hq hpq h
  · have h2 := stateP_ge s q p hs0 hs1 hq hp (by linarith) h
    have hag := al_le_ga s hs0 hs1
    have e : fP s p q = fP s q p + (mal s - mga s) * (p - q) := by
      unfold fP; rw [Hr_symm _ p q]; ring
    rw [e]
    nlinarith [mul_nonneg (sub_nonneg.2 hag) (sub_nonneg.2 h)]

end SmallTopSecCert

theorem solution :
    ∀ (ρ p q : ℝ), 15 / 16 ≤ ρ → ρ ≤ 99 / 100 → 0 ≤ p → 0 ≤ q → p + q ≤ 1 →
      let s : ℝ := (400 * ρ - 375) / 21
      let H : ℝ := (F9 (ρ * (1 - p - q) + (p - q)) + F9 (-(ρ * (1 - p - q)) + (p - q))) / 2 - F9 ρ
      let C : ℝ := (314135 / 512 + 27323 / 128 * s + 19795 / 512 * s ^ 2)
      let L : ℝ := ((-326453 / 512) + (-52923 / 256) * s + (-14119 / 512) * s ^ 2)
      let α : ℝ := ((-1350033 / 1024) + (-188127 / 512) * s + (-64637 / 1024) * s ^ 2)
      let γ : ℝ := (126437 / 512 + (-152299 / 1024) * s + (-49587 / 1024) * s ^ 2)
      let U : ℝ := (719927 / 512 + 80413 / 256 * s + 47405 / 1024 * s ^ 2)
      let X : ℝ := ((-539579 / 1024) + 89169 / 256 * s + 39949 / 512 * s ^ 2)
      H ≤ L * (p + q) + U * (p ^ 2 + q ^ 2) + X * (p * q) ∧
      H ≤ C + (L + α) * p + (L + γ) * q + U * (p ^ 2 + q ^ 2) + X * (p * q) ∧
      H ≤ C + (L + γ) * p + (L + α) * q + U * (p ^ 2 + q ^ 2) + X * (p * q) := by
  intro ρ p q h1 h2 hp hq hpq
  dsimp only
  have hs0 : 0 ≤ (400 * ρ - 375) / 21 := by linarith
  have hs1 : (400 * ρ - 375) / 21 ≤ 1 := by linarith
  have hρ : 15 / 16 + 21 / 400 * ((400 * ρ - 375) / 21) = ρ := by ring
  have a0 := SmallTopSecCert.state0 _ p q hs0 hs1 hp hq hpq
  have a1 := SmallTopSecCert.stateP _ p q hs0 hs1 hp hq hpq
  have a2 := SmallTopSecCert.stateP _ q p hs0 hs1 hq hp (by linarith)
  simp only [SmallTopSecCert.f0, SmallTopSecCert.g0, SmallTopSecCert.fP] at a0 a1 a2
  rw [SmallTopSecCert.Hr_symm _ q p] at a2
  simp only [SmallTopSecCert.Hr, SmallTopSecCert.mCp, SmallTopSecCert.mL, SmallTopSecCert.mal, SmallTopSecCert.mga, SmallTopSecCert.mU, SmallTopSecCert.mX, hρ] at a0 a1 a2
  exact ⟨by linarith, by linarith, by linarith⟩
