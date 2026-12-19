-- Prove2me | solution 1 for AirrW2KFullClassTwo.no_two_unit_kfull_triple
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-19T09:26:38.835354+00:00
-- url     : https://prove2.me/submissions/c69550f2-5547-4d3e-b1b4-d6fb3e66ee99

import Mathlib
import Definitions.hex_99.hex_44.Def_AirrW2KFullClassTwo
set_option autoImplicit false
open AirrW2KFullClassTwo

namespace KF2Main

theorem qMul_comm {c1 c0 : Int} (x y : QuadInt c1 c0) : qMul x y = qMul y x := by
  obtain ⟨a, b⟩ := x
  obtain ⟨c, d⟩ := y
  simp only [qMul, QuadInt.mk.injEq]
  constructor <;> ring

theorem sum_in {c1 c0 : Int} (l : List (QuadInt c1 c0)) (P : QuadInt c1 c0 → Prop)
    (h0 : P qZero) (hadd : ∀ x y, P x → P y → P (qAdd x y)) (h : ∀ x ∈ l, P x) :
    P (qListSum l) := by
  induction l with
  | nil => exact h0
  | cons x xs ih =>
    exact hadd _ _ (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

theorem pmax {c1 c0 : Int} (P : QuadInt c1 c0 → Prop) (h0 : P qZero)
    (hadd : ∀ x y, P x → P y → P (qAdd x y)) (hmul : ∀ r x, P x → P (qMul r x))
    (h1 : ¬ P qOne) (hc : ∀ x : QuadInt c1 c0, ¬ P x → P ⟨1 - x.a, -x.b⟩) :
    IsMaximalIdeal P := by
  refine ⟨⟨h0, hadd, hmul⟩, h1, ?_⟩
  intro J hJ hPJ
  by_cases h : ∀ x, J x → P x
  · exact Or.inr h
  · left
    push_neg at h
    obtain ⟨x, hx, hnx⟩ := h
    have := hJ.2.1 x _ hx (hPJ _ (hc x hnx))
    have e : qAdd x ⟨1 - x.a, -x.b⟩ = qOne := by
      obtain ⟨a, b⟩ := x
      simp only [qAdd, qOne, QuadInt.mk.injEq]
      constructor <;> omega
    rwa [e] at this

theorem prod_chain {c1 c0 : Int} (P E T : QuadInt c1 c0 → Prop)
    (hP : IsMaximalIdeal P)
    (hPP : ∀ x y, P x → P y → E (qMul x y))
    (hPE : ∀ x y, P x → E y → T (qMul x y))
    (hTm : ∀ r x, T x → T (qMul r x)) :
    ∀ l : List (QuadInt c1 c0), (∀ y ∈ l, P y) →
      (1 ≤ l.length → P (qListProd l)) ∧ (2 ≤ l.length → E (qListProd l)) ∧
      (3 ≤ l.length → T (qListProd l)) := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons y l ih =>
    intro hl
    have hy : P y := hl y (by simp)
    obtain ⟨i1, i2, i3⟩ := ih (fun z hz => hl z (by simp [hz]))
    refine ⟨?_, ?_, ?_⟩
    · intro _
      show P (qMul y (qListProd l))
      rw [qMul_comm]
      exact hP.1.2.2 _ _ hy
    · intro h
      have : 1 ≤ l.length := by simp at h; omega
      exact hPP _ _ hy (i1 this)
    · intro h
      have : 2 ≤ l.length := by simp at h; omega
      exact hPE _ _ hy (i2 this)

theorem gen {c1 c0 : Int} (P E T : QuadInt c1 c0 → Prop)
    (hP : IsMaximalIdeal P)
    (hPP : ∀ x y, P x → P y → E (qMul x y))
    (hPE : ∀ x y, P x → E y → T (qMul x y))
    (hT0 : T qZero) (hTa : ∀ x y, T x → T y → T (qAdd x y))
    (hTm : ∀ r x, T x → T (qMul r x))
    (x : QuadInt c1 c0) (hx : P x) (hn : ¬ T x) (k : Nat) (hk : 3 ≤ k) :
    ¬ IsKFull k x := by
  rintro ⟨_, h⟩
  obtain ⟨terms, ht, he⟩ := h P hP hx
  apply hn
  rw [he]
  apply sum_in _ _ hT0 hTa
  intro z hz
  obtain ⟨t, htm, rfl⟩ := List.mem_map.mp hz
  obtain ⟨hl, hq⟩ := ht t htm
  exact (prod_chain P E T hP hPP hPE hTm t hq).2.2 (by omega)

def PA {c1 c0 : Int} (x : QuadInt c1 c0) : Prop := x.a % 2 = 0
def EA {c1 c0 : Int} (x : QuadInt c1 c0) : Prop := x.a % 2 = 0 ∧ x.b % 2 = 0
def TA {c1 c0 : Int} (x : QuadInt c1 c0) : Prop := x.a % 4 = 0 ∧ x.b % 2 = 0

theorem caseA {c1 c0 : Int} (h1 : c1 = 0) (h0 : c0 % 2 = 0) (s : Int) (hs : s = 2 ∨ s = -2)
    (k : Nat) (hk : 3 ≤ k) : ¬ IsKFull k (⟨s, 0⟩ : QuadInt c1 c0) := by
  subst h1
  obtain ⟨m, rfl⟩ : ∃ m, c0 = 2 * m := ⟨c0 / 2, by omega⟩
  refine gen PA EA TA ?_ ?_ ?_ ?_ ?_ ?_ _ ?_ ?_ k hk
  · apply pmax
    · simp [PA, qZero]
    · intro x y hx hy; simp only [PA, qAdd] at *; omega
    · intro r x hx
      obtain ⟨a, b⟩ := r
      obtain ⟨a', b'⟩ := x
      simp only [PA, qMul] at *
      obtain ⟨t, ht⟩ : ∃ t, a' = 2 * t := ⟨a' / 2, by omega⟩
      subst ht
      exact Int.emod_eq_zero_of_dvd ⟨a * t + m * b * b', by ring⟩
    · simp [PA, qOne]
    · intro x hx; simp only [PA] at *; omega
  · intro x y hx hy
    obtain ⟨a, b⟩ := x
    obtain ⟨a', b'⟩ := y
    simp only [PA, EA, qMul] at *
    obtain ⟨s, hs⟩ : ∃ s, a = 2 * s := ⟨a / 2, by omega⟩
    obtain ⟨s', hs'⟩ : ∃ s, a' = 2 * s := ⟨a' / 2, by omega⟩
    subst hs hs'
    constructor
    · exact Int.emod_eq_zero_of_dvd ⟨2 * s * s' + m * b * b', by ring⟩
    · exact Int.emod_eq_zero_of_dvd ⟨s * b' + b * s', by ring⟩
  · intro x y hx hy
    obtain ⟨a, b⟩ := x
    obtain ⟨a', b'⟩ := y
    simp only [PA, EA, TA, qMul] at *
    obtain ⟨s, hs⟩ : ∃ s, a = 2 * s := ⟨a / 2, by omega⟩
    obtain ⟨s', hs'⟩ : ∃ s, a' = 2 * s := ⟨a' / 2, by omega⟩
    obtain ⟨u', hu'⟩ : ∃ s, b' = 2 * s := ⟨b' / 2, by omega⟩
    subst hs hs' hu'
    constructor
    · exact Int.emod_eq_zero_of_dvd ⟨s * s' + m * b * u', by ring⟩
    · exact Int.emod_eq_zero_of_dvd ⟨2 * s * u' + b * s', by ring⟩
  · simp [TA, qZero]
  · intro x y hx hy; simp only [TA, qAdd] at *; omega
  · intro r x hx
    obtain ⟨a, b⟩ := r
    obtain ⟨a', b'⟩ := x
    simp only [TA, qMul] at *
    obtain ⟨s', hs'⟩ : ∃ s, a' = 4 * s := ⟨a' / 4, by omega⟩
    obtain ⟨u', hu'⟩ : ∃ s, b' = 2 * s := ⟨b' / 2, by omega⟩
    subst hs' hu'
    constructor
    · exact Int.emod_eq_zero_of_dvd ⟨a * s' + m * b * u', by ring⟩
    · exact Int.emod_eq_zero_of_dvd ⟨a * u' + 2 * b * s', by ring⟩
  · rcases hs with rfl | rfl <;> simp [PA]
  · rcases hs with rfl | rfl <;> simp [TA]

def PB {c1 c0 : Int} (x : QuadInt c1 c0) : Prop := (x.a + x.b) % 2 = 0
def EB {c1 c0 : Int} (x : QuadInt c1 c0) : Prop := x.a % 2 = 0 ∧ x.b % 2 = 0
def TB {c1 c0 : Int} (x : QuadInt c1 c0) : Prop :=
  x.a % 2 = 0 ∧ x.b % 2 = 0 ∧ (x.a + x.b) % 4 = 0

theorem caseB {c1 c0 : Int} (h1 : c1 = 0) (h0 : c0 % 2 = 1) (s : Int) (hs : s = 2 ∨ s = -2)
    (k : Nat) (hk : 3 ≤ k) : ¬ IsKFull k (⟨s, 0⟩ : QuadInt c1 c0) := by
  subst h1
  obtain ⟨m, rfl⟩ : ∃ m, c0 = 2 * m + 1 := ⟨c0 / 2, by omega⟩
  refine gen PB EB TB ?_ ?_ ?_ ?_ ?_ ?_ _ ?_ ?_ k hk
  · apply pmax
    · simp [PB, qZero]
    · intro x y hx hy; simp only [PB, qAdd] at *; omega
    · intro r x hx
      obtain ⟨a, b⟩ := r
      obtain ⟨a', b'⟩ := x
      simp only [PB, qMul] at *
      obtain ⟨t, ht⟩ : ∃ t, a' = b' + 2 * t := ⟨(a' - b') / 2, by omega⟩
      subst ht
      exact Int.emod_eq_zero_of_dvd
        ⟨a * b' + a * t + (m + 1) * b * b' + b * t, by ring⟩
    · simp [PB, qOne]
    · intro x hx; simp only [PB] at *; omega
  · intro x y hx hy
    obtain ⟨a, b⟩ := x
    obtain ⟨a', b'⟩ := y
    simp only [PB, EB, qMul] at *
    obtain ⟨s, hs⟩ : ∃ s, a = b + 2 * s := ⟨(a - b) / 2, by omega⟩
    obtain ⟨s', hs'⟩ : ∃ s, a' = b' + 2 * s := ⟨(a' - b') / 2, by omega⟩
    subst hs hs'
    constructor
    · exact Int.emod_eq_zero_of_dvd
        ⟨b * b' + b * s' + s * b' + 2 * s * s' + m * b * b', by ring⟩
    · exact Int.emod_eq_zero_of_dvd ⟨b * b' + s * b' + b * s', by ring⟩
  · intro x y hx hy
    obtain ⟨a, b⟩ := x
    obtain ⟨a', b'⟩ := y
    simp only [PB, EB, TB, qMul] at *
    obtain ⟨s, hs⟩ : ∃ s, a = b + 2 * s := ⟨(a - b) / 2, by omega⟩
    obtain ⟨s', hs'⟩ : ∃ s, a' = 2 * s := ⟨a' / 2, by omega⟩
    obtain ⟨u', hu'⟩ : ∃ s, b' = 2 * s := ⟨b' / 2, by omega⟩
    subst hs hs' hu'
    refine ⟨?_, ?_, ?_⟩
    · exact Int.emod_eq_zero_of_dvd ⟨(b + 2 * s) * s' + (2 * m + 1) * b * u', by ring⟩
    · exact Int.emod_eq_zero_of_dvd ⟨(b + 2 * s) * u' + b * s', by ring⟩
    · exact Int.emod_eq_zero_of_dvd
        ⟨(b + s) * s' + ((m + 1) * b + s) * u', by ring⟩
  · simp [TB, qZero]
  · intro x y hx hy; simp only [TB, qAdd] at *; omega
  · intro r x hx
    obtain ⟨a, b⟩ := r
    obtain ⟨a', b'⟩ := x
    simp only [TB, qMul] at *
    obtain ⟨s', hs'⟩ : ∃ s, a' = 2 * s := ⟨a' / 2, by omega⟩
    obtain ⟨w, hw⟩ : ∃ w, b' = 4 * w - 2 * s' := ⟨(a' + b') / 4, by omega⟩
    subst hs' hw
    refine ⟨?_, ?_, ?_⟩
    · exact Int.emod_eq_zero_of_dvd ⟨a * s' + (2 * m + 1) * b * (2 * w - s'), by ring⟩
    · exact Int.emod_eq_zero_of_dvd ⟨a * (2 * w - s') + b * s', by ring⟩
    · exact Int.emod_eq_zero_of_dvd
        ⟨-m * b * s' + w * ((2 * m + 1) * b + a), by ring⟩
  · rcases hs with rfl | rfl <;> simp [PB]
  · rcases hs with rfl | rfl <;> simp [TB]

theorem caseC {c1 c0 : Int} (h1 : c1 = 1) (h0 : c0 = -4) (s : Int) (hs : s = 2 ∨ s = -2)
    (k : Nat) (hk : 3 ≤ k) : ¬ IsKFull k (⟨s, 0⟩ : QuadInt c1 c0) := by
  subst h1 h0
  refine gen PA (fun x => x.a % 4 = 0) (fun x => x.a % 4 = 0) ?_ ?_ ?_ ?_ ?_ ?_ _ ?_ ?_ k hk
  · apply pmax
    · simp [PA, qZero]
    · intro x y hx hy; simp only [PA, qAdd] at *; omega
    · intro r x hx
      obtain ⟨a, b⟩ := r
      obtain ⟨a', b'⟩ := x
      simp only [PA, qMul] at *
      obtain ⟨t, ht⟩ : ∃ t, a' = 2 * t := ⟨a' / 2, by omega⟩
      subst ht
      exact Int.emod_eq_zero_of_dvd ⟨a * t + -2 * b * b', by ring⟩
    · simp [PA, qOne]
    · intro x hx; simp only [PA] at *; omega
  · intro x y hx hy
    obtain ⟨a, b⟩ := x
    obtain ⟨a', b'⟩ := y
    simp only [PA, qMul] at *
    obtain ⟨s, hs⟩ : ∃ s, a = 2 * s := ⟨a / 2, by omega⟩
    obtain ⟨s', hs'⟩ : ∃ s, a' = 2 * s := ⟨a' / 2, by omega⟩
    subst hs hs'
    exact Int.emod_eq_zero_of_dvd ⟨s * s' - b * b', by ring⟩
  · intro x y hx hy
    obtain ⟨a, b⟩ := x
    obtain ⟨a', b'⟩ := y
    simp only [PA, qMul] at *
    obtain ⟨s, hs⟩ : ∃ s, a = 2 * s := ⟨a / 2, by omega⟩
    obtain ⟨s', hs'⟩ : ∃ s, a' = 4 * s := ⟨a' / 4, by omega⟩
    subst hs hs'
    exact Int.emod_eq_zero_of_dvd ⟨2 * s * s' - b * b', by ring⟩
  · simp [qZero]
  · intro x y hx hy; simp only [qAdd] at *; omega
  · intro r x hx
    obtain ⟨a, b⟩ := r
    obtain ⟨a', b'⟩ := x
    simp only [qMul] at *
    obtain ⟨s', hs'⟩ : ∃ s, a' = 4 * s := ⟨a' / 4, by omega⟩
    subst hs'
    exact Int.emod_eq_zero_of_dvd ⟨a * s' - b * b', by ring⟩
  · rcases hs with rfl | rfl <;> simp [PA]
  · rcases hs with rfl | rfl <;> simp

theorem unit_form {c1 c0 : Int} (hp : IsClassTwoParams c1 c0) (X : QuadInt c1 c0)
    (h : qNorm X = 1) : X.b = 0 ∧ (X.a = 1 ∨ X.a = -1) := by
  obtain ⟨a, b⟩ := X
  simp only [qNorm] at h
  have hb : b = 0 := by
    by_contra hb
    have := int_sq_ge_one hb
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      nlinarith [mul_self_nonneg a, mul_self_nonneg (2 * a + b), mul_self_nonneg b]
  subst hb
  refine ⟨rfl, ?_⟩
  simp at h
  have : (a - 1) * (a + 1) = 0 := by nlinarith
  rcases mul_eq_zero.mp this with h | h
  · left; show a = 1; omega
  · right; show a = -1; omega

theorem main {c1 c0 : Int} (hp : IsClassTwoParams c1 c0)
    (k : Nat) (hk : 5 ≤ k) (X Y Z : QuadInt c1 c0)
    (ht : IsPrimitiveKFullTriple k X Y Z)
    (huX : qNorm X = 1) (huY : qNorm Y = 1) : False := by
  obtain ⟨hsum, -, -, -, -, -, hZ⟩ := ht
  obtain ⟨hb1, ha1⟩ := unit_form hp X huX
  obtain ⟨hb2, ha2⟩ := unit_form hp Y huY
  obtain ⟨X1, X2⟩ := X
  obtain ⟨Y1, Y2⟩ := Y
  obtain ⟨Z1, Z2⟩ := Z
  simp only [qAdd, qZero, QuadInt.mk.injEq] at hsum
  simp only at hb1 ha1 hb2 ha2
  have hZ0 : Z2 = 0 := by omega
  have hne : (⟨Z1, Z2⟩ : QuadInt c1 c0) ≠ qZero := hZ.1
  have hZ1 : Z1 ≠ 0 := by
    intro h; apply hne; simp [qZero, h, hZ0]
  have hs : Z1 = 2 ∨ Z1 = -2 := by omega
  subst hZ0
  have hk3 : 3 ≤ k := by omega
  rcases hp with ⟨h1, h0⟩ | ⟨h1, h0⟩ | ⟨h1, h0⟩ | ⟨h1, h0⟩ | ⟨h1, h0⟩
  · exact caseC h1 h0 _ hs k hk3 hZ
  · exact caseB h1 (by omega) _ hs k hk3 hZ
  · exact caseA h1 (by omega) _ hs k hk3 hZ
  · exact caseA h1 (by omega) _ hs k hk3 hZ
  · exact caseB h1 (by omega) _ hs k hk3 hZ

end KF2Main

theorem solution {c1 c0 : Int} (hp : AirrW2KFullClassTwo.IsClassTwoParams c1 c0)
    (k : Nat) (hk : 5 ≤ k) (X Y Z : AirrW2KFullClassTwo.QuadInt c1 c0)
    (ht : AirrW2KFullClassTwo.IsPrimitiveKFullTriple k X Y Z)
    (huX : AirrW2KFullClassTwo.qNorm X = 1) (huY : AirrW2KFullClassTwo.qNorm Y = 1) : False :=
  KF2Main.main hp k hk X Y Z ht huX huY
