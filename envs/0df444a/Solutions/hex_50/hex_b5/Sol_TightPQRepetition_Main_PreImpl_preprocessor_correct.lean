-- Prove2me | solution 1 for TightPQRepetition.Main.PreImpl.preprocessor_correct
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T13:07:11.458343+00:00
-- url     : https://prove2.me/submissions/6e3d0aea-fdfa-4774-bb86-2b87f73c3d18

import Mathlib
import Definitions.hex_98.hex_5e.Def_TightPQRepetition_Main_Complexity
import Definitions.hex_60.hex_a1.Def_TightPQRepetition_Main_Quantum
import Definitions.hex_dd.hex_87.Def_TightPQRepetition_Main_Preprocess
import Definitions.hex_69.hex_5c.Def_TightPQRepetition_PreImpl
import Definitions.hex_ee.hex_0b.Def_TightPQRepetition_Main_Protocol

section
set_option autoImplicit false

/-! A small circuit-building library for `ComputedBySize`: netlists (`Net`), finite-state
transducers (`transducer_computedBySize`) and composition (`computedBySize_comp`). -/

namespace TightPQRepetition.Main.Dev.Circ

open TightPQRepetition.Main MIPRE.SAT

/-! ## Semantics of gate lists -/

/-! ## Netlists -/

/-! ## `Net` and `ComputedBySize` -/

/-! ## The `packOne` encoding -/

/-! ## Composition -/

/-! ## Finite-state transducers -/

section Machine

variable {N M : ℕ} (δ : Fin N → Bool → Fin N) (E : Fin N → Bool → Fin M → Bool) (q0 : Fin N)

end Machine

section Transducer

variable {σ : Type} (δ : σ → Bool → σ) (out : σ → Bool → Bits)

end Transducer

/-! ## Polynomial bounds -/

end TightPQRepetition.Main.Dev.Circ
end

section
set_option autoImplicit false

/-! Reversible simulation of netlists by circuits over `smallGates`, and precomposition of a
quantum distinguisher with a polynomial-size classical map (`exists_precompose`). -/

namespace TightPQRepetition.Main.Dev.Rev

open QAlgorithms Matrix TightPQRepetition.Main TightPQRepetition.Main.Dev.Circ

/-! ## The action of embedded operators on vectors -/

/-! ## Wires -/

def wire1 {n : ℕ} (t : Fin n) : Fin 1 ↪ Fin n :=
  ⟨fun _ => t, fun a b _ => Subsingleton.elim a b⟩

def wire2 {n : ℕ} (c t : Fin n) (h : c ≠ t) : Fin 2 ↪ Fin n :=
  ⟨![c, t], by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [eq_comm]⟩

/-! ## Gates -/

@[simp] lemma wire1_apply {n : ℕ} (t : Fin n) (i : Fin 1) : wire1 t i = t := rfl

@[simp] lemma wire2_zero {n : ℕ} (c t : Fin n) (h : c ≠ t) : wire2 c t h 0 = c := rfl

@[simp] lemma wire2_one {n : ℕ} (c t : Fin n) (h : c ≠ t) : wire2 c t h 1 = t := rfl

/-! ## Circuit actions -/

/-! ## Netlist simulation -/

/-! ## Copying classical values into wires -/

/-! ## Running a circuit on a sub-register -/

/-! ## Precomposition of a distinguisher -/

/-! ## Wirings: strings whose bits are constants or bits of a netlist output -/

end TightPQRepetition.Main.Dev.Rev
end

section
set_option autoImplicit false

/-! A calculus of polynomial-size circuit families on bounded strings. -/

namespace TightPQRepetition.Main.Dev.L37

open TightPQRepetition.Main TightPQRepetition.Main.Dev.Circ TightPQRepetition.Main.Dev.Rev
  MIPRE.SAT

/-- A set of input assignments reading only the first `n` input bits. -/
structure Dom where
  α : Type
  w : α → ℕ → Bool
  n : ℕ
  hw : ∀ a m, n ≤ m → w a m = false

/-! ## Polynomial bounds in a size parameter -/

/-! ## Polynomial families of Boolean functions and strings -/

variable {I J : Type} {D : I → Dom} {z : I → ℕ}

lemma getD_drop (v : Bits) (c p : ℕ) : (v.drop c).getD p false = v.getD (c + p) false := by
  simp [List.getD_eq_getElem?_getD]

/-! ## The input string -/

/-! ## `packOne` and the parser -/

/-- Is there a complete item? -/
def hasS : Bits → Bool
  | false :: _ => true
  | true :: _ :: r => hasS r
  | _ => false

def headS : Bits → Bits
  | true :: b :: r => if hasS r then b :: headS r else []
  | _ => []

def tailS : Bits → Bits
  | false :: r => r
  | true :: _ :: r => tailS r
  | _ => []

lemma unpackAux_eq : ∀ (x cur : Bits),
    unpackAux x cur = if hasS x then (cur.reverse ++ headS x) :: unpackAux (tailS x) [] else []
  | [], cur => by simp [unpackAux, hasS]
  | false :: r, cur => by simp [unpackAux, hasS, headS, tailS]
  | [true], cur => by simp [unpackAux, hasS]
  | true :: b :: r, cur => by
    rw [unpackAux, unpackAux_eq r (b :: cur)]
    simp only [hasS, headS, tailS]
    split
    · simp
    · rfl

lemma unpack_eq (x : Bits) : unpack x = if hasS x then headS x :: unpack (tailS x) else [] := by
  simpa [unpack] using unpackAux_eq x []

/-! ## Calling a given circuit family -/

/-! ## Iteration -/

/-! ## Derived operations -/

end TightPQRepetition.Main.Dev.L37
end

section
set_option autoImplicit false

/-! Circuits for the encrypted verifier `V̂`. -/

namespace TightPQRepetition.Main.Dev.L37

open TightPQRepetition.Main TightPQRepetition.Main.Dev.Circ MIPRE.SAT

/-! ## `pack` and `unpack` -/

lemma pack_nil : pack [] = [] := rfl

lemma pack_cons (a : Bits) (l : List Bits) :
    pack (a :: l) = TightPQRepetition.Main.packOne a ++ pack l := by
  simp [pack]

lemma hasS_packOne (a r : Bits) :
    hasS (TightPQRepetition.Main.packOne a ++ r) = true ∧
      headS (TightPQRepetition.Main.packOne a ++ r) = a ∧
      tailS (TightPQRepetition.Main.packOne a ++ r) = r := by
  induction a with
  | nil => simp [TightPQRepetition.Main.packOne, hasS, headS, tailS]
  | cons b a ih =>
    have e : TightPQRepetition.Main.packOne (b :: a) ++ r =
        true :: b :: (TightPQRepetition.Main.packOne a ++ r) := by
      simp [TightPQRepetition.Main.packOne]
    rw [e]
    simp only [hasS, headS, tailS, ih.1, if_true, ih.2.1, ih.2.2, and_self]

lemma unpack_nil : unpack [] = [] := rfl

lemma unpack_packOne_append (a r : Bits) :
    unpack (TightPQRepetition.Main.packOne a ++ r) = a :: unpack r := by
  obtain ⟨h1, h2, h3⟩ := hasS_packOne a r
  rw [unpack_eq, h1, h2, h3, if_pos rfl]

lemma unpack_pack_append (l : List Bits) (r : Bits) : unpack (pack l ++ r) = l ++ unpack r := by
  induction l with
  | nil => simp [pack_nil]
  | cons a l ih => rw [pack_cons, List.append_assoc, unpack_packOne_append, ih]; rfl

lemma unpack_pack (l : List Bits) : unpack (pack l) = l := by
  have := unpack_pack_append l []
  simpa [unpack_nil] using this

/-! ## Bounds from `PolyBound` -/

variable {I : Type} {D : I → Dom} {z : I → ℕ}

/-! ## The encrypted verifier -/

section Hat

variable (E : EncScheme) (V : Verifier) (hE : E.IsEfficient) (hV : V.IsEfficient)

end Hat

end TightPQRepetition.Main.Dev.L37
end

section
set_option autoImplicit false

/-! The cost of the simulating adversary `A_S`. -/

namespace TightPQRepetition.Main.Dev.L37

open TightPQRepetition.Main TightPQRepetition.Main.Dev.Circ MIPRE.SAT

variable {I : Type} {D : I → Dom} {z : I → ℕ}

/-! ## The simulating adversary -/

section Sim

variable (E : EncScheme) (V : Verifier)

/-- One step of `simReplay`. -/
noncomputable def stepF (lam k : ℕ) (B : Strategy) (o : PreOutput) (u : Bits)
    (st : List (Bits × Bits) × List Bits) (p : Bits × Bits) : List (Bits × Bits) × List Bits :=
  (st.1 ++ [(simJoint E V lam k B o u st.1.length p.1 st.2, p.2)],
    st.2 ++ [B.toVerifier st.1.length (pack (controllerView (u.take B.tape)
      (st.1 ++ [(simJoint E V lam k B o u st.1.length p.1 st.2, p.2)])))])

lemma simReplay_eq (lam k : ℕ) (B : Strategy) (o : PreOutput) (u : Bits)
    (pairs : List (Bits × Bits)) :
    simReplay E V lam k B o u pairs = pairs.foldl (stepF E V lam k B o u) ([], []) := rfl

variable {E V}

variable (P : Polynomial ℕ)

variable (E V)

variable {E V}

variable (E V)

variable {E V}

end Sim

end TightPQRepetition.Main.Dev.L37
end

section
set_option autoImplicit false

/-! The preprocessor `T` of Lemma 3.7 and its circuits. -/

namespace TightPQRepetition.Main.Dev.L37

open TightPQRepetition.Main TightPQRepetition.Main.Dev.Circ MIPRE.SAT TightPQRepetition.Main.PreImpl

section Params

variable (E : EncScheme) (V : Verifier)

/-! ## State invariants -/

end Params

/-! ## Circuits -/

section Circuits

variable (E : EncScheme) (V : Verifier) (hE : E.IsEfficient) (hV : V.IsEfficient)
variable {I : Type} {D : I → Dom} {z : I → ℕ}

end Circuits

end TightPQRepetition.Main.Dev.L37
end

section
set_option autoImplicit false

/-! Finite expectations, a Chernoff bound, coin averages and binomial tails. -/

namespace TightPQRepetition.Main.Dev.L37


open TightPQRepetition.Main QAlgorithms

/-! ## Abstract expectations -/

structure Ex (α : Type) where
  E : (α → ℝ) → ℝ
  add : ∀ f g : α → ℝ, E (fun a => f a + g a) = E f + E g
  smul : ∀ (c : ℝ) (f : α → ℝ), E (fun a => c * f a) = c * E f
  mono : ∀ f g : α → ℝ, (∀ a, f a ≤ g a) → E f ≤ E g
  one : E (fun _ => 1) = 1

namespace Ex

variable {α β : Type} (D : Ex α)

lemma const (c : ℝ) : D.E (fun _ => c) = c := by
  have := D.smul c (fun _ => 1)
  rw [D.one] at this
  simpa using this

lemma zero : D.E (fun _ => 0) = 0 := D.const 0

lemma sum {γ : Type} (s : Finset γ) (f : γ → α → ℝ) :
    D.E (fun a => ∑ c ∈ s, f c a) = ∑ c ∈ s, D.E (f c) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [D.zero]
  | insert c s hc ih =>
    simp only [Finset.sum_insert hc]
    rw [D.add, ih]

lemma nonneg (f : α → ℝ) (h : ∀ a, 0 ≤ f a) : 0 ≤ D.E f := by
  have := D.mono (fun _ => 0) f h
  rwa [D.zero] at this

lemma le_one (f : α → ℝ) (h : ∀ a, f a ≤ 1) : D.E f ≤ 1 := by
  have := D.mono f (fun _ => 1) h
  rwa [D.one] at this

def bind (K : α → Ex β) : Ex β where
  E g := D.E fun a => (K a).E g
  add f g := by simp only [(K _).add, D.add]
  smul c f := by simp only [(K _).smul, D.smul]
  mono f g h := D.mono _ _ fun a => (K a).mono f g h
  one := by simp only [(K _).one, D.one]

def map (h : α → β) : Ex β where
  E g := D.E fun a => g (h a)
  add f g := D.add _ _
  smul c f := D.smul _ _
  mono f g k := D.mono _ _ fun a => k (h a)
  one := D.one

def pure (a : α) : Ex α where
  E g := g a
  add _ _ := rfl
  smul _ _ := rfl
  mono _ _ h := h a
  one := rfl

/-- `M` independent samples. -/
def iid : ℕ → Ex (List α)
  | 0 => pure []
  | M + 1 => D.bind fun a => (iid M).map (a :: ·)

lemma iid_zero (g : List α → ℝ) : (D.iid 0).E g = g [] := rfl

lemma iid_succ (M : ℕ) (g : List α → ℝ) :
    (D.iid (M + 1)).E g = D.E fun a => (D.iid M).E fun l => g (a :: l) := rfl

lemma iid_mono (M : ℕ) (f g : List α → ℝ) (h : ∀ l : List α, l.length = M → f l ≤ g l) :
    (D.iid M).E f ≤ (D.iid M).E g := by
  induction M generalizing f g with
  | zero => exact h [] rfl
  | succ M ih =>
    refine D.mono _ _ fun a => ih _ _ fun l hl => h (a :: l) (by simp [hl])

lemma iid_congr (M : ℕ) (f g : List α → ℝ) (h : ∀ l : List α, l.length = M → f l = g l) :
    (D.iid M).E f = (D.iid M).E g :=
  le_antisymm (D.iid_mono M f g fun l hl => (h l hl).le)
    (D.iid_mono M g f fun l hl => (h l hl).ge)

/-- The moment generating function of a centred indicator. -/
lemma mgf_one (f : α → Bool) (c : ℝ) (hc : |c| ≤ 1) :
    D.E (fun a => Real.exp (c * ((if f a then 1 else 0) -
      D.E (fun b => if f b then (1 : ℝ) else 0)))) ≤ Real.exp (c ^ 2) := by
  set p := D.E (fun b => if f b then (1 : ℝ) else 0) with hp
  have p0 : 0 ≤ p := D.nonneg _ fun a => by split <;> norm_num
  have p1 : p ≤ 1 := D.le_one _ fun a => by split <;> norm_num
  have key : ∀ a, Real.exp (c * ((if f a then 1 else 0) - p)) ≤
      (1 + c ^ 2) + c * ((if f a then 1 else 0) - p) := by
    intro a
    have hd : |(if f a then (1 : ℝ) else 0) - p| ≤ 1 := by
      rw [abs_le]
      split <;> constructor <;> linarith
    have hx : |c * ((if f a then 1 else 0) - p)| ≤ 1 := by
      rw [abs_mul]
      exact mul_le_one₀ hc (abs_nonneg _) hd
    have h1 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le hx)).2
    have h2 : (c * ((if f a then 1 else 0) - p)) ^ 2 ≤ c ^ 2 := by
      rw [mul_pow]
      have : ((if f a then (1 : ℝ) else 0) - p) ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 hd
      nlinarith [sq_nonneg c]
    linarith
  refine (D.mono _ _ key).trans ?_
  rw [D.add, D.const, D.smul]
  have : D.E (fun a => (if f a then 1 else 0) - p) = 0 := by
    have h := D.add (fun a => (if f a then (1 : ℝ) else 0) - p) (fun _ => p)
    simp only [sub_add_cancel] at h
    rw [D.const, ← hp] at h
    linarith
  rw [this, mul_zero, add_zero, add_comm]
  exact Real.add_one_le_exp _

lemma mgf_iid (f : α → Bool) (c : ℝ) (hc : |c| ≤ 1) (M : ℕ) :
    (D.iid M).E (fun l => Real.exp (c * ((l.countP f : ℝ) -
      l.length * D.E (fun b => if f b then (1 : ℝ) else 0)))) ≤ Real.exp (M * c ^ 2) := by
  set p := D.E (fun b => if f b then (1 : ℝ) else 0) with hp
  induction M with
  | zero => simp [iid_zero]
  | succ M ih =>
    rw [iid_succ]
    have e : ∀ (a : α) (l : List α),
        Real.exp (c * (((a :: l).countP f : ℝ) - (a :: l).length * p)) =
          Real.exp (c * ((if f a then 1 else 0) - p)) *
            Real.exp (c * ((l.countP f : ℝ) - l.length * p)) := by
      intro a l
      rw [← Real.exp_add]
      congr 1
      rw [List.countP_cons, List.length_cons]
      split <;> push_cast <;> ring
    simp only [e, (D.iid M).smul]
    have h1 : ∀ a, Real.exp (c * ((if f a then 1 else 0) - p)) *
        (D.iid M).E (fun l => Real.exp (c * ((l.countP f : ℝ) - l.length * p))) ≤
        Real.exp (M * c ^ 2) * Real.exp (c * ((if f a then 1 else 0) - p)) := by
      intro a
      rw [mul_comm (Real.exp (M * c ^ 2))]
      exact mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le
    refine (D.mono _ _ h1).trans ?_
    rw [D.smul]
    refine (mul_le_mul_of_nonneg_left (D.mgf_one f c hc) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 (le_of_eq ?_)
    push_cast
    ring

open Classical in
/-- Chernoff: the empirical frequency of `M` samples is within `d` of the mean. -/
lemma chernoff (f : α → Bool) (M : ℕ) (d : ℝ) (d0 : 0 ≤ d) (d1 : d ≤ 1) :
    (D.iid M).E (fun l => if (M : ℝ) * d < |(l.countP f : ℝ) -
        M * D.E (fun b => if f b then (1 : ℝ) else 0)| then 1 else 0) ≤
      2 * Real.exp (-(M * d ^ 2 / 4)) := by
  set p := D.E (fun b => if f b then (1 : ℝ) else 0) with hp
  set X : List α → ℝ := fun l => (l.countP f : ℝ) - l.length * p with hX
  have side : ∀ c : ℝ, |c| ≤ 1 →
      (D.iid M).E (fun l => Real.exp (c * X l) * Real.exp (-(M * d ^ 2 / 2))) ≤
        Real.exp (M * c ^ 2 - M * d ^ 2 / 2) := by
    intro c hc
    have e : (fun l => Real.exp (c * X l) * Real.exp (-(M * d ^ 2 / 2))) =
        fun l => Real.exp (-(M * d ^ 2 / 2)) * Real.exp (c * X l) := by
      funext l; ring
    rw [e, (D.iid M).smul, sub_eq_add_neg, Real.exp_add, mul_comm (Real.exp (M * c ^ 2))]
    exact mul_le_mul_of_nonneg_left (D.mgf_iid f c hc M) (Real.exp_pos _).le
  have hd : |d / 2| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; linarith
  have hd' : |-(d / 2)| ≤ 1 := by rw [abs_neg]; exact hd
  have bound : ∀ l : List α, l.length = M →
      (if (M : ℝ) * d < |(l.countP f : ℝ) - M * p| then (1 : ℝ) else 0) ≤
        Real.exp (d / 2 * X l) * Real.exp (-(M * d ^ 2 / 2)) +
          Real.exp (-(d / 2) * X l) * Real.exp (-(M * d ^ 2 / 2)) := by
    intro l hl
    have eX : (l.countP f : ℝ) - M * p = X l := by simp [hX, hl]
    rw [eX]
    have n1 : 0 ≤ Real.exp (d / 2 * X l) * Real.exp (-(M * d ^ 2 / 2)) := by positivity
    have n2 : 0 ≤ Real.exp (-(d / 2) * X l) * Real.exp (-(M * d ^ 2 / 2)) := by positivity
    split
    swap
    · linarith
    rename_i h
    rcases lt_abs.1 h with h | h
    · have : 1 ≤ Real.exp (d / 2 * X l) * Real.exp (-(M * d ^ 2 / 2)) := by
        rw [← Real.exp_add]
        refine Real.one_le_exp ?_
        nlinarith
      linarith
    · have : 1 ≤ Real.exp (-(d / 2) * X l) * Real.exp (-(M * d ^ 2 / 2)) := by
        rw [← Real.exp_add]
        refine Real.one_le_exp ?_
        nlinarith
      linarith
  refine (D.iid_mono M _ _ bound).trans ?_
  rw [(D.iid M).add]
  have e1 : (M : ℝ) * (d / 2) ^ 2 - M * d ^ 2 / 2 = -(M * d ^ 2 / 4) := by ring
  have e2 : (M : ℝ) * (-(d / 2)) ^ 2 - M * d ^ 2 / 2 = -(M * d ^ 2 / 4) := by ring
  have s1 := side (d / 2) hd
  have s2 := side (-(d / 2)) hd'
  rw [e1] at s1
  rw [e2] at s2
  linarith

end Ex

/-! ## Coin averages -/

def vecEquiv (a b : ℕ) : (Qubits a × Qubits b) ≃ Qubits (a + b) :=
  (Fin.appendEquiv a b)

lemma toBits_append {a b : ℕ} (x : Qubits a) (y : Qubits b) :
    toBits (Fin.append x y) = toBits x ++ toBits y := by
  unfold toBits
  rw [List.ofFn_fin_append]

lemma length_toBits {n : ℕ} (x : Qubits n) : (toBits x).length = n := by simp [toBits]

lemma sum_qubits_const (n : ℕ) (c : ℝ) : ∑ _x : Qubits n, c = 2 ^ n * c := by
  simp [Finset.sum_const, Qubits]

/-- The uniform distribution on `n` bits. -/
noncomputable def unif (n : ℕ) : Ex Bits where
  E g := avgCoins n g
  add f g := by simp only [avgCoins, Finset.sum_add_distrib, mul_add]
  smul c f := by
    simp only [avgCoins, ← Finset.mul_sum]
    ring
  mono f g h := by
    unfold avgCoins
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => h _) (by positivity)
  one := by
    unfold avgCoins
    rw [sum_qubits_const]
    field_simp

lemma unif_E (n : ℕ) (g : Bits → ℝ) : (unif n).E g = avgCoins n g := rfl

lemma avg_congr (n : ℕ) {g h : Bits → ℝ} (e : ∀ x : Bits, x.length = n → g x = h x) :
    avgCoins n g = avgCoins n h := by
  unfold avgCoins
  congr 1
  exact Finset.sum_congr rfl fun r _ => e _ (length_toBits r)

lemma avg_mono (n : ℕ) {g h : Bits → ℝ} (e : ∀ x : Bits, x.length = n → g x ≤ h x) :
    avgCoins n g ≤ avgCoins n h := by
  unfold avgCoins
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => e _ (length_toBits r))
    (by positivity)

lemma avg_const (n : ℕ) (c : ℝ) : avgCoins n (fun _ => c) = c := (unif n).const c

lemma avg_zero_len (g : Bits → ℝ) : avgCoins 0 g = g [] := by
  rw [avg_congr 0 (h := fun _ => g []) (fun x hx => by rw [List.length_eq_zero_iff.1 hx]),
    avg_const]

lemma avg_append (a b : ℕ) (g : Bits → ℝ) :
    avgCoins (a + b) g = avgCoins a (fun x => avgCoins b (fun y => g (x ++ y))) := by
  unfold avgCoins
  rw [← (vecEquiv a b).sum_comp, Fintype.sum_prod_type]
  have e : ∀ (x : Qubits a) (y : Qubits b),
      toBits ((vecEquiv a b) (x, y)) = toBits x ++ toBits y := by
    intro x y
    exact toBits_append x y
  simp only [e]
  rw [← Finset.mul_sum, pow_add, mul_inv, mul_assoc]

lemma avg_comm (a b : ℕ) (g : Bits → Bits → ℝ) :
    avgCoins a (fun x => avgCoins b (fun y => g x y)) =
      avgCoins b (fun y => avgCoins a (fun x => g x y)) := by
  unfold avgCoins
  simp only [← Finset.mul_sum]
  rw [Finset.sum_comm]
  ring

lemma ex_avg_comm {α : Type} (D : Ex α) (n : ℕ) (g : Bits → α → ℝ) :
    avgCoins n (fun x => D.E (fun a => g x a)) = D.E (fun a => avgCoins n (fun x => g x a)) := by
  unfold avgCoins
  rw [D.smul, D.sum]

/-- Reading `m` bits at distinct positions of `n` uniform bits gives uniform bits. -/
lemma avg_select (m n : ℕ) (σ : Fin m → Fin n) (hσ : Function.Injective σ) (g : Bits → ℝ) :
    avgCoins n (fun x => g (List.ofFn fun i => x.getD (σ i).val false)) = avgCoins m g := by
  classical
  have e : ∀ x : Qubits n, (List.ofFn fun i => (toBits x).getD (σ i).val false) =
      toBits (fun i => x (σ i)) := by
    intro x
    unfold toBits
    congr 1
    funext i
    rw [List.getD_eq_getElem _ _ (by simp)]
    simp
  unfold avgCoins
  simp only [e]
  let R : Finset (Fin n) := Finset.univ.image σ
  let e1 : Fin m ≃ {j // j ∈ R} :=
    Equiv.ofBijective (fun i => ⟨σ i, by simp [R]⟩) ⟨fun a b h => hσ (by simpa using h),
      fun ⟨j, hj⟩ => by
        obtain ⟨i, _, hi⟩ := Finset.mem_image.1 hj
        exact ⟨i, by simp [hi]⟩⟩
  let split : Qubits n ≃ ({j // j ∈ R} → Bool) × ({j // j ∉ R} → Bool) :=
    Equiv.piEquivPiSubtypeProd (fun j => j ∈ R) (fun _ => Bool)
  let e2 : ({j // j ∈ R} → Bool) ≃ Qubits m := Equiv.arrowCongr e1.symm (Equiv.refl Bool)
  have hc : m + Fintype.card {j // j ∉ R} = n := by
    have h1 : Fintype.card {j // j ∈ R} = m := by
      rw [← Fintype.card_congr e1, Fintype.card_fin]
    have h2 := Fintype.card_subtype_compl (fun j : Fin n => j ∈ R)
    have h3 : Fintype.card {j // j ∈ R} ≤ Fintype.card (Fin n) := Fintype.card_subtype_le _
    rw [Fintype.card_fin] at h2 h3
    omega
  have key : ∑ x : Qubits n, g (toBits fun i => x (σ i)) =
      (2 : ℝ) ^ Fintype.card {j // j ∉ R} * ∑ y : Qubits m, g (toBits y) := by
    rw [← split.symm.sum_comp, Fintype.sum_prod_type]
    have h1 : ∀ (a : {j // j ∈ R} → Bool) (b : {j // j ∉ R} → Bool),
        (fun i => split.symm (a, b) (σ i)) = e2 a := by
      intro a b
      funext i
      have hm : σ i ∈ R := by simp [R]
      simp only [split, Equiv.piEquivPiSubtypeProd_symm_apply, dif_pos hm]
      rfl
    simp only [h1]
    simp only [Finset.sum_const, nsmul_eq_mul]
    rw [← Finset.mul_sum, e2.sum_comp (fun y => g (toBits y))]
    simp
  rw [key, ← mul_assoc]
  congr 1
  conv_lhs => arg 1; arg 1; rw [← hc]
  rw [pow_add, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]

lemma avg_ite_eq (c : ℕ) (v : Bits) (hv : v.length = c) (F : Bits → ℝ) :
    avgCoins c (fun x => if x = v then F x else 0) = ((2 : ℝ) ^ c)⁻¹ * F v := by
  classical
  unfold avgCoins
  congr 1
  let v0 : Qubits c := fun i => v.getD i.val false
  have hv0 : toBits v0 = v := by
    unfold toBits
    refine List.ext_getElem (by simp [hv]) fun i h1 h2 => ?_
    simp [v0, h2]
  have e : ∀ r : Qubits c, (toBits r = v) ↔ r = v0 := by
    intro r
    constructor
    · intro h
      exact List.ofFn_injective (h.trans hv0.symm)
    · rintro rfl; exact hv0
  simp only [e]
  rw [Finset.sum_ite_eq' Finset.univ v0 (fun r => F (toBits r))]
  simp [hv0]

/-- Conditioning on a segment of the coins. -/
lemma avg_condition (a c b : ℕ) (v : Bits) (hv : v.length = c) (h : Bits → ℝ) :
    avgCoins (a + (c + b)) (fun x => if (x.drop a).take c = v then h x else 0) =
      ((2 : ℝ) ^ c)⁻¹ *
        avgCoins (a + (c + b)) (fun x => h (x.take a ++ v ++ x.drop (a + c))) := by
  have e1 : ∀ x1 x2 x3 : Bits, x1.length = a → x2.length = c →
      ((x1 ++ (x2 ++ x3)).drop a).take c = x2 ∧ (x1 ++ (x2 ++ x3)).take a = x1 ∧
        (x1 ++ (x2 ++ x3)).drop (a + c) = x3 := by
    intro x1 x2 x3 h1 h2
    refine ⟨?_, ?_, ?_⟩
    · rw [List.drop_left' h1, List.take_left' h2]
    · rw [List.take_left' h1]
    · rw [← List.append_assoc, List.drop_left' (by simp [h1, h2])]
  have l : avgCoins (a + (c + b)) (fun x => if (x.drop a).take c = v then h x else 0) =
      ((2 : ℝ) ^ c)⁻¹ * avgCoins a (fun x1 => avgCoins b (fun x3 => h (x1 ++ (v ++ x3)))) := by
    rw [avg_append]
    have : ∀ x1 : Bits, x1.length = a →
        avgCoins (c + b) (fun y => if ((x1 ++ y).drop a).take c = v then h (x1 ++ y) else 0) =
          ((2 : ℝ) ^ c)⁻¹ * avgCoins b (fun x3 => h (x1 ++ (v ++ x3))) := by
      intro x1 h1
      rw [avg_append]
      have : ∀ x2 : Bits, x2.length = c →
          avgCoins b (fun x3 => if ((x1 ++ (x2 ++ x3)).drop a).take c = v
            then h (x1 ++ (x2 ++ x3)) else 0) =
          if x2 = v then avgCoins b (fun x3 => h (x1 ++ (x2 ++ x3))) else 0 := by
        intro x2 h2
        simp only [(e1 x1 x2 _ h1 h2).1]
        split
        · rfl
        · exact avg_const _ _
      rw [avg_congr c this, avg_ite_eq c v hv]
    rw [avg_congr a this]
    exact (unif a).smul (((2 : ℝ) ^ c)⁻¹) (fun x1 => avgCoins b (fun x3 => h (x1 ++ (v ++ x3))))
  have r : avgCoins (a + (c + b)) (fun x => h (x.take a ++ v ++ x.drop (a + c))) =
      avgCoins a (fun x1 => avgCoins b (fun x3 => h (x1 ++ (v ++ x3)))) := by
    rw [avg_append]
    refine avg_congr a fun x1 h1 => ?_
    rw [avg_append]
    have : ∀ x2 : Bits, x2.length = c →
        avgCoins b (fun x3 => h ((x1 ++ (x2 ++ x3)).take a ++ v ++ (x1 ++ (x2 ++ x3)).drop (a + c)))
          = avgCoins b (fun x3 => h (x1 ++ (v ++ x3))) := by
      intro x2 h2
      simp only [(e1 x1 x2 _ h1 h2).2.1, (e1 x1 x2 _ h1 h2).2.2, List.append_assoc]
    rw [avg_congr c this, avg_const]
  rw [l, r]

/-! ## Uniform numbers -/

lemma avg_one (g : Bits → ℝ) : avgCoins 1 g = (g [false] + g [true]) / 2 := by
  unfold avgCoins
  have : ∑ r : Qubits 1, g (toBits r) = g [false] + g [true] := by
    let e : Bool ≃ Qubits 1 := (Equiv.funUnique (Fin 1) Bool).symm
    rw [← e.sum_comp, Fintype.sum_bool, add_comm]
    simp [e, toBits, List.ofFn_succ]
  rw [this]
  ring

lemma bitsVal_cons' (b : Bool) (l : Bits) : bitsVal (b :: l) = 2 * bitsVal l + b.toNat := rfl

/-- The probability that a uniform `P`-bit number is less than `a`. -/
lemma avg_lt (P a : ℕ) :
    avgCoins P (fun u => if bitsVal u < a then (1 : ℝ) else 0) = (min a (2 ^ P) : ℕ) / 2 ^ P := by
  induction P generalizing a with
  | zero =>
    rw [avg_zero_len]
    cases a <;> simp [bitsVal]
  | succ P ih =>
    rw [Nat.add_comm P 1, avg_append, avg_one]
    have h0 : ∀ y : Bits, (if bitsVal ([false] ++ y) < a then (1 : ℝ) else 0) =
        if bitsVal y < (a + 1) / 2 then 1 else 0 := by
      intro y
      refine if_congr ?_ rfl rfl
      rw [List.singleton_append, bitsVal_cons']
      simp; omega
    have h1 : ∀ y : Bits, (if bitsVal ([true] ++ y) < a then (1 : ℝ) else 0) =
        if bitsVal y < a / 2 then 1 else 0 := by
      intro y
      refine if_congr ?_ rfl rfl
      rw [List.singleton_append, bitsVal_cons']
      simp; omega
    simp only [h0, h1, ih]
    have key : min a (2 ^ (1 + P)) = min ((a + 1) / 2) (2 ^ P) + min (a / 2) (2 ^ P) := by
      rw [pow_add, pow_one]; omega
    rw [key, Nat.cast_add, pow_add, pow_one]
    field_simp

/-! ## Binomial tails -/

lemma binomTail_succ (n : ℕ) (t : ℤ) (x : ℝ) :
    binomTail (n + 1) t x = x * binomTail n (t - 1) x + (1 - x) * binomTail n t x := by
  unfold binomTail
  rw [Finset.sum_range_succ' _ (n + 1)]
  have pascal : ∀ s ∈ Finset.range (n + 1),
      (if t ≤ ((s + 1 : ℕ) : ℤ) then
        ((n + 1).choose (s + 1) : ℝ) * x ^ (s + 1) * (1 - x) ^ (n + 1 - (s + 1)) else 0) =
      x * (if t - 1 ≤ (s : ℤ) then (n.choose s : ℝ) * x ^ s * (1 - x) ^ (n - s) else 0) +
        (if t ≤ ((s + 1 : ℕ) : ℤ) then
          (n.choose (s + 1) : ℝ) * x ^ (s + 1) * (1 - x) ^ (n - s) else 0) := by
    intro s _
    have h : (t - 1 ≤ (s : ℤ)) ↔ (t ≤ ((s + 1 : ℕ) : ℤ)) := by push_cast; omega
    simp only [h, Nat.add_sub_add_right, Nat.choose_succ_succ', Nat.cast_add]
    split
    · ring
    · simp
  rw [Finset.sum_congr rfl pascal, Finset.sum_add_distrib, ← Finset.mul_sum, add_assoc]
  congr 1
  have last : (if t ≤ ((n + 1 : ℕ) : ℤ) then
      (n.choose (n + 1) : ℝ) * x ^ (n + 1) * (1 - x) ^ (n - n) else 0) = 0 := by
    rw [Nat.choose_succ_self]; simp
  rw [Finset.sum_range_succ _ n, last, add_zero, Finset.mul_sum, Finset.sum_range_succ' _ n]
  congr 1
  · refine Finset.sum_congr rfl fun s hs => ?_
    have hs' := Finset.mem_range.1 hs
    have e : n - s = n - (s + 1) + 1 := by omega
    rw [mul_ite, mul_zero, e, pow_succ]
    split
    · ring
    · rfl
  · simp only [Nat.cast_zero, Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one,
      Nat.sub_zero, mul_ite, mul_zero]
    split
    · rw [pow_succ]; ring
    · rfl

lemma binomTail_zero (t : ℤ) (x : ℝ) : binomTail 0 t x = if t ≤ 0 then 1 else 0 := by
  simp [binomTail]

lemma binomTail_mem (n : ℕ) (t : ℤ) (x : ℝ) (x0 : 0 ≤ x) (x1 : x ≤ 1) :
    0 ≤ binomTail n t x ∧ binomTail n t x ≤ 1 := by
  induction n generalizing t with
  | zero => rw [binomTail_zero]; split <;> norm_num
  | succ n ih =>
    rw [binomTail_succ]
    have a := ih (t - 1)
    have b := ih t
    have y : 0 ≤ 1 - x := by linarith
    constructor
    · exact add_nonneg (mul_nonneg x0 a.1) (mul_nonneg y b.1)
    · nlinarith [mul_le_mul_of_nonneg_left a.2 x0, mul_le_mul_of_nonneg_left b.2 y]

lemma binomTail_nonpos (n : ℕ) (t : ℤ) (ht : t ≤ 0) (x : ℝ) : binomTail n t x = 1 := by
  induction n generalizing t with
  | zero => rw [binomTail_zero, if_pos ht]
  | succ n ih =>
    rw [binomTail_succ, ih (t - 1) (by omega), ih t ht]
    ring

lemma binomTail_lip (n : ℕ) (t : ℤ) (x y : ℝ) (x0 : 0 ≤ x) (x1 : x ≤ 1) (y0 : 0 ≤ y)
    (y1 : y ≤ 1) : |binomTail n t x - binomTail n t y| ≤ n * |x - y| := by
  induction n generalizing t with
  | zero => simp [binomTail_zero]
  | succ n ih =>
    rw [binomTail_succ, binomTail_succ]
    have a := ih (t - 1)
    have b := ih t
    have c := binomTail_mem n (t - 1) y y0 y1
    have d := binomTail_mem n t y y0 y1
    have e : x * binomTail n (t - 1) x + (1 - x) * binomTail n t x -
        (y * binomTail n (t - 1) y + (1 - y) * binomTail n t y) =
        x * (binomTail n (t - 1) x - binomTail n (t - 1) y) +
          (1 - x) * (binomTail n t x - binomTail n t y) +
          (x - y) * (binomTail n (t - 1) y - binomTail n t y) := by ring
    rw [e]
    have x2 : 0 ≤ 1 - x := by linarith
    have h1 : |x * (binomTail n (t - 1) x - binomTail n (t - 1) y)| ≤ x * (n * |x - y|) := by
      rw [abs_mul, abs_of_nonneg x0]; exact mul_le_mul_of_nonneg_left a x0
    have h2 : |(1 - x) * (binomTail n t x - binomTail n t y)| ≤ (1 - x) * (n * |x - y|) := by
      rw [abs_mul, abs_of_nonneg x2]; exact mul_le_mul_of_nonneg_left b x2
    have h3 : |(x - y) * (binomTail n (t - 1) y - binomTail n t y)| ≤ |x - y| := by
      rw [abs_mul]
      refine mul_le_of_le_one_right (abs_nonneg _) ?_
      rw [abs_le]; constructor <;> linarith [c.1, c.2, d.1, d.2]
    refine (abs_add_three _ _ _).trans ?_
    push_cast
    nlinarith

/-- The number of successes among the selected coordinates has a binomial tail. -/
lemma avg_binom (P a : ℕ) (m : ℕ → Bool) (k : ℕ) (t : ℤ) :
    avgCoins (k * P) (fun x => if t ≤ (((List.range k).countP fun j =>
        m j && decide (bitsVal (coordCoins P j x) < a) : ℕ) : ℤ) then (1 : ℝ) else 0) =
      binomTail ((List.range k).countP m) t ((min a (2 ^ P) : ℕ) / 2 ^ P) := by
  set q : ℝ := (min a (2 ^ P) : ℕ) / 2 ^ P with hq
  induction k generalizing t with
  | zero =>
    rw [Nat.zero_mul, avg_zero_len]
    simp [binomTail_zero]
  | succ k ih =>
    have hlen : (k + 1) * P = k * P + P := by ring
    rw [hlen, avg_append]
    have hold : ∀ (x y : Bits), x.length = k * P → ∀ j < k,
        coordCoins P j (x ++ y) = coordCoins P j x := by
      intro x y hx j hj
      unfold coordCoins
      have h1 : j * P + P ≤ x.length := by
        rw [hx, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hj
      rw [List.drop_append_of_le_length (by omega),
        List.take_append_of_le_length (by simp; omega)]
    have hnew : ∀ (x y : Bits), x.length = k * P → y.length = P →
        coordCoins P k (x ++ y) = y := by
      intro x y hx hy
      unfold coordCoins
      rw [List.drop_left' hx, List.take_of_length_le hy.le]
    have hcount : ∀ (x y : Bits), x.length = k * P → y.length = P →
        (List.range (k + 1)).countP (fun j => m j && decide (bitsVal (coordCoins P j (x ++ y)) < a))
          = (List.range k).countP (fun j => m j && decide (bitsVal (coordCoins P j x) < a)) +
            if m k && decide (bitsVal y < a) then 1 else 0 := by
      intro x y hx hy
      rw [List.range_succ, List.countP_append, List.countP_singleton, hnew x y hx hy]
      congr 1
      refine List.countP_congr fun j hj => ?_
      rw [hold x y hx j (List.mem_range.1 hj)]
    have hm : (List.range (k + 1)).countP m = (List.range k).countP m + if m k then 1 else 0 := by
      rw [List.range_succ, List.countP_append, List.countP_singleton]
    rw [hm]
    cases hmk : m k
    · simp only [Bool.false_eq_true, if_false, add_zero]
      rw [← ih t]
      refine avg_congr _ fun x hx => ?_
      rw [avg_congr P (h := fun _ => if t ≤ (((List.range k).countP fun j =>
        m j && decide (bitsVal (coordCoins P j x) < a) : ℕ) : ℤ) then (1 : ℝ) else 0)
        (fun y hy => by rw [hcount x y hx hy, hmk]; simp), avg_const]
    · simp only [if_true]
      rw [binomTail_succ, ← ih (t - 1), ← ih t]
      have inner : ∀ x : Bits, x.length = k * P →
          avgCoins P (fun y => if t ≤ (((List.range (k + 1)).countP fun j =>
              m j && decide (bitsVal (coordCoins P j (x ++ y)) < a) : ℕ) : ℤ)
              then (1 : ℝ) else 0) =
            q * (if t - 1 ≤ (((List.range k).countP fun j =>
              m j && decide (bitsVal (coordCoins P j x) < a) : ℕ) : ℤ) then (1 : ℝ) else 0) +
            (1 - q) * (if t ≤ (((List.range k).countP fun j =>
              m j && decide (bitsVal (coordCoins P j x) < a) : ℕ) : ℤ) then (1 : ℝ) else 0) := by
        intro x hx
        set n := (List.range k).countP fun j => m j && decide (bitsVal (coordCoins P j x) < a)
          with hn
        have e : ∀ y : Bits, y.length = P →
            (if t ≤ (((List.range (k + 1)).countP fun j =>
              m j && decide (bitsVal (coordCoins P j (x ++ y)) < a) : ℕ) : ℤ)
              then (1 : ℝ) else 0) =
            (if bitsVal y < a then (1 : ℝ) else 0) *
              ((if t - 1 ≤ (n : ℤ) then (1 : ℝ) else 0) - (if t ≤ (n : ℤ) then 1 else 0)) +
              (if t ≤ (n : ℤ) then 1 else 0) := by
          intro y hy
          rw [hcount x y hx hy, hmk, ← hn, Bool.true_and]
          by_cases h : bitsVal y < a
          · rw [if_pos (decide_eq_true h), if_pos h, one_mul, sub_add_cancel]
            refine if_congr ?_ rfl rfl
            push_cast; omega
          · rw [if_neg h]
            simp [h]
        rw [avg_congr P e]
        have lin : ∀ (c d : ℝ), avgCoins P (fun y => (if bitsVal y < a then (1 : ℝ) else 0) * c + d)
            = q * c + d := by
          intro c d
          have h1 := (unif P).add (fun y => (if bitsVal y < a then (1 : ℝ) else 0) * c) (fun _ => d)
          rw [unif_E, unif_E, unif_E, avg_const] at h1
          rw [h1]
          have h2 : (fun y => (if bitsVal y < a then (1 : ℝ) else 0) * c) =
              fun y => c * (if bitsVal y < a then (1 : ℝ) else 0) := by funext y; ring
          rw [h2]
          have h3 := (unif P).smul c (fun y => if bitsVal y < a then (1 : ℝ) else 0)
          rw [unif_E, unif_E, avg_lt, ← hq] at h3
          rw [h3, mul_comm]
        rw [lin]
        ring
      rw [avg_congr _ inner]
      have h1 := (unif (k * P)).add
      have h2 := (unif (k * P)).smul
      simp only [unif_E] at h1 h2
      rw [h1, h2, h2]

end TightPQRepetition.Main.Dev.L37
end

section
set_option autoImplicit false

namespace TightPQRepetition.Main.Dev.Prob

open QAlgorithms Matrix TightPQRepetition.Main

lemma embedOp_mul_eq {k n : ℕ} (A B : Matrix (Qubits k) (Qubits k) ℂ) (w : Fin k ↪ Fin n) :
    embedOp (A * B) w = embedOp A w * embedOp B w := by
  classical
  ext y z
  simp only [embedOp, Matrix.mul_apply, Matrix.of_apply]
  by_cases hyz : ∀ a : Fin n, a ∉ Set.range w → y a = z a
  · rw [if_pos hyz]
    let f : Qubits k → Qubits n := fun u a =>
      if h : ∃ b, w b = a then u h.choose else y a
    have hfw : ∀ u, f u ∘ w = u := by
      intro u; funext b
      have h : ∃ b', w b' = w b := ⟨b, rfl⟩
      have : h.choose = b := w.injective h.choose_spec
      simp [f, h, this]
    have hfo : ∀ u a, a ∉ Set.range w → f u a = y a := by
      intro u a ha
      have : ¬ ∃ b, w b = a := fun h => ha h
      simp [f, this]
    have hinj : Function.Injective f := fun u v h => by
      rw [← hfw u, ← hfw v, h]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))]
    · rw [Finset.sum_image (fun a _ b _ h => hinj h)]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      have h1 : ∀ a : Fin n, a ∉ Set.range w → y a = f u a := fun a ha => (hfo u a ha).symm
      have h2 : ∀ a : Fin n, a ∉ Set.range w → f u a = z a := fun a ha => by
        rw [hfo u a ha]; exact hyz a ha
      rw [if_pos h1, if_pos h2, hfw]
    · intro x _ hx
      by_cases h1 : ∀ a : Fin n, a ∉ Set.range w → y a = x a
      · exfalso; apply hx
        refine Finset.mem_image.2 ⟨x ∘ w, Finset.mem_univ _, ?_⟩
        funext a
        by_cases ha : ∃ b, w b = a
        · simp only [f, dif_pos ha, Function.comp_apply, ha.choose_spec]
        · rw [hfo _ a ha]; exact h1 a ha
      · rw [if_neg h1, zero_mul]
  · rw [if_neg hyz]
    symm
    refine Finset.sum_eq_zero (fun x _ => ?_)
    split_ifs with h1 h2
    · exact absurd (fun a ha => (h1 a ha).trans (h2 a ha)) hyz
    all_goals simp

lemma embedOp_star {k n : ℕ} (A : Matrix (Qubits k) (Qubits k) ℂ) (w : Fin k ↪ Fin n) :
    star (embedOp A w) = embedOp (star A) w := by
  classical
  ext y z
  simp only [embedOp, Matrix.star_apply, Matrix.of_apply]
  have : (∀ a : Fin n, a ∉ Set.range w → z a = y a) ↔ (∀ a : Fin n, a ∉ Set.range w → y a = z a) :=
    ⟨fun h a ha => (h a ha).symm, fun h a ha => (h a ha).symm⟩
  by_cases h : ∀ a : Fin n, a ∉ Set.range w → y a = z a
  · rw [if_pos h, if_pos (this.2 h)]
  · rw [if_neg h, if_neg (mt this.1 h), star_zero]

lemma embedOp_unitary {k n : ℕ} {A : Matrix (Qubits k) (Qubits k) ℂ}
    (hA : A ∈ Matrix.unitaryGroup (Qubits k) ℂ) (w : Fin k ↪ Fin n) :
    embedOp A w ∈ Matrix.unitaryGroup (Qubits n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hA ⊢
  rw [embedOp_star, ← embedOp_mul_eq, hA, embedOp_one]

lemma circuit_unitary {n : ℕ} (c : QCircuit n) :
    c.unitary ∈ Matrix.unitaryGroup (Qubits n) ℂ := by
  unfold Circuit.unitary
  refine list_prod_mem (fun x hx => ?_)
  rw [List.mem_reverse, List.mem_map] at hx
  obtain ⟨g, _, rfl⟩ := hx
  exact embedOp_unitary g.mem.2 g.wires

lemma loadX_unitary {n : ℕ} (w : List (Fin n)) (x : Bits) :
    loadX w x ∈ Matrix.unitaryGroup (Qubits n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext y z
  simp only [Matrix.mul_apply, Matrix.star_apply, loadX, Matrix.of_apply]
  let m := flipMask w x
  have hx : ∀ y z : Qubits n, (y = fun a => xor (z a) (m a)) ↔ (y = fun a => xor (z a) (m a)) :=
    fun _ _ => Iff.rfl
  rw [Finset.sum_eq_single (fun a => xor (y a) (m a))]
  · rw [if_pos rfl]
    have : ((fun a => xor (y a) (m a)) = fun a => xor (z a) (m a)) ↔ y = z := by
      constructor
      · intro h; funext a
        have := congrFun h a
        simpa using this
      · rintro rfl; rfl
    by_cases h : y = z
    · subst h; simp [m]
    · rw [if_neg (mt this.1 h)]; simp [h]
  · intro b _ hb
    have : ¬ b = fun a => xor (y a) (flipMask w x a) := hb
    rw [if_neg this]; simp
  · simp

lemma norm_act_unitary {ι : Type*} [Fintype ι] [DecidableEq ι] {U : Matrix ι ι ℂ}
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) (v : EuclideanSpace ℂ ι) :
    ‖act U v‖ = ‖v‖ := by
  have h : act U v = Matrix.toEuclideanLin U v := rfl
  have hU' : Uᴴ * U = 1 := by
    have := Matrix.mem_unitaryGroup_iff'.1 hU
    simpa [Matrix.star_eq_conjTranspose] using this
  have key : ‖act U v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [h, ← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ),
      ← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    have : Matrix.toEuclideanLin Uᴴ (Matrix.toEuclideanLin U v) = v := by
      simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, hU']
    rw [this]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 key

lemma act_mul {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) :
    act (A * B) v = act A (act B v) := by
  simp [act, Matrix.mulVec_mulVec]

lemma sum_outcomeProj {n : ℕ} (w : List (Fin n)) (v : EuclideanSpace ℂ (Qubits n)) :
    ∑ c : Qubits w.length, ‖act (outcomeProj w (toBits c)) v‖ ^ 2 = ‖v‖ ^ 2 := by
  classical
  simp only [EuclideanSpace.norm_sq_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  have hv : ∀ c : Qubits w.length, (act (outcomeProj w (toBits c)) v) y =
      if w.map y = toBits c then v y else 0 := by
    intro c
    simp [act, outcomeProj, Matrix.mulVec_diagonal]
  simp only [hv]
  have : ∀ c : Qubits w.length, (w.map y = toBits c) ↔ c = fun i => y (w.get i) := by
    intro c
    have e : w.map y = List.ofFn (fun i => y (w.get i)) := by
      apply List.ext_getElem <;> simp
    rw [e]
    unfold toBits
    rw [List.ofFn_inj]
    exact eq_comm
  simp only [this, apply_ite (fun z : ℂ => ‖z‖ ^ 2), norm_zero]
  rw [Finset.sum_eq_single (fun i => y (w.get i))]
  · simp
  · intro b _ hb; rw [if_neg hb]; simp
  · simp

lemma outcomeList_snoc (S : Strategy) {m : ℕ} (f : S.Outcomes (m + 1)) :
    S.outcomeList f = S.outcomeList (m := m) (fun j => f j.castSucc) ++ [toBits (f (Fin.last m))] := by
  unfold Strategy.outcomeList
  rw [List.ofFn_succ']
  simp [List.concat_eq_append]

lemma run_append (S : Strategy) (query : ℕ → List Bits → Bits) (u : Bits) (cs : List Bits)
    (c : Bits) : S.run query u (cs ++ [c]) = S.runStep query u (S.run query u cs) c := by
  simp [Strategy.run, List.foldl_append]

lemma run_hist_length (S : Strategy) (query : ℕ → List Bits → Bits) (u : Bits) (cs : List Bits) :
    (S.run query u cs).hist.length = cs.length := by
  induction cs using List.reverseRecOn with
  | nil => rfl
  | append_singleton l c ih => rw [run_append]; simp [Strategy.runStep, ih]

lemma sum_step (S : Strategy) (hS : S.Valid) (query : ℕ → List Bits → Bits) (u : Bits)
    (st : RunState S.n) (j : ℕ) (hj : st.hist.length = j) :
    ∑ c : Qubits (S.outLen j), ‖(S.runStep query u st (toBits c)).ket‖ ^ 2 = ‖st.ket‖ ^ 2 := by
  subst hj
  simp only [Strategy.runStep, act_mul]
  have := sum_outcomeProj (S.stepAt st.hist.length).outW
    (act ((S.stepAt st.hist.length).op
      (S.toCore st.hist.length (pack (controllerView u st.hist ++
        [query st.hist.length st.answers])))) st.ket)
  refine this.trans ?_
  rw [norm_act_unitary]
  unfold RoundStep.op
  exact mul_mem (circuit_unitary _) (loadX_unitary _ _)

lemma sum_run (S : Strategy) (hS : S.Valid) (query : ℕ → List Bits → Bits) (u : Bits) (m : ℕ) :
    ∑ f : S.Outcomes m, ‖(S.run query u (S.outcomeList f)).ket‖ ^ 2 = 1 := by
  induction m with
  | zero =>
    rw [Fintype.sum_unique]
    have h0 : ∀ f : S.Outcomes 0, S.outcomeList f = [] := fun f => by simp [Strategy.outcomeList]
    simp only [h0]
    have : ‖S.init‖ = 1 := hS.1
    simp [Strategy.run, this]
  | succ m ih =>
    rw [← ih]
    let e := Fin.snocEquiv (fun j : Fin (m + 1) => Qubits (S.outLen j))
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun g _ => ?_)
    have := sum_step S hS query u (S.run query u (S.outcomeList g)) m
      (by rw [run_hist_length]; simp [Strategy.outcomeList])
    refine Eq.trans (Finset.sum_congr rfl (fun c _ => ?_)) this
    have hl : S.outcomeList (e (c, g)) = S.outcomeList g ++ [toBits c] := by
      rw [outcomeList_snoc]
      have h1 : (fun j : Fin m => e (c, g) j.castSucc) = g := by
        funext j; simp [e, Fin.snocEquiv]
      have h2 : e (c, g) (Fin.last m) = c := by simp [e, Fin.snocEquiv]
      rw [h1, h2]
    rw [hl, run_append]

end TightPQRepetition.Main.Dev.Prob
end

section
set_option autoImplicit false

/-! The simulation identity: the success probabilities of `A_S` in terms of runs of `B`. -/

namespace TightPQRepetition.Main.Dev.L37

open TightPQRepetition.Main.PreImpl

open TightPQRepetition.Main QAlgorithms

variable (E : EncScheme) (V : Verifier)

/-! ## Strings made of blocks -/

lemma coordCoins_flatMap (W k j : ℕ) (f : ℕ → Bits) (hf : ∀ i < k, (f i).length = W)
    (hj : j < k) : coordCoins W j ((List.range k).flatMap f) = f j := by
  induction k generalizing j f with
  | zero => omega
  | succ k ih =>
    rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    have h0 := hf 0 (Nat.succ_pos _)
    cases j with
    | zero =>
      unfold coordCoins
      rw [Nat.zero_mul, List.drop_zero, List.take_left' h0]
    | succ j =>
      have e : ∀ r : Bits, coordCoins W (j + 1) (f 0 ++ r) = coordCoins W j r := by
        intro r
        unfold coordCoins
        rw [Nat.succ_mul, Nat.add_comm, ← List.drop_drop, List.drop_left' h0]
      rw [e]
      exact ih j (fun i => f (i + 1)) (fun i hi => hf (i + 1) (by omega)) (by omega)

lemma length_coordCoins (W k j : ℕ) (x : Bits) (hx : x.length = k * W) (hj : j < k) :
    (coordCoins W j x).length = W := by
  have : j * W + W ≤ k * W := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hj
  unfold coordCoins
  simp
  omega

lemma flatMap_coordCoins (W k : ℕ) (x : Bits) (hx : x.length = k * W) :
    (List.range k).flatMap (fun j => coordCoins W j x) = x := by
  induction k generalizing x with
  | zero =>
    rw [List.length_eq_zero_iff.1 (hx.trans (Nat.zero_mul _))]
    rfl
  | succ k ih =>
    have hx' : (x.take (k * W)).length = k * W := by
      rw [List.length_take, hx, Nat.succ_mul]; omega
    have e : ∀ j < k, coordCoins W j x = coordCoins W j (x.take (k * W)) := by
      intro j hj
      have : j * W + W ≤ k * W := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hj
      unfold coordCoins
      rw [List.drop_take, List.take_take, min_eq_left (by omega)]
    have hlast : coordCoins W k x = x.drop (k * W) := by
      unfold coordCoins
      rw [List.take_of_length_le]
      rw [List.length_drop, hx, Nat.succ_mul]; omega
    have h1 : (List.range k).flatMap (fun j => coordCoins W j x) = x.take (k * W) := by
      conv_rhs => rw [← ih _ hx']
      rw [List.flatMap_def, List.flatMap_def]
      congr 1
      exact List.map_congr_left fun j hj => e j (List.mem_range.1 hj)
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, h1, hlast,
      List.take_append_drop]

lemma flatMap_congr' (k : ℕ) {f g : ℕ → Bits} (h : ∀ j < k, f j = g j) :
    (List.range k).flatMap f = (List.range k).flatMap g := by
  rw [List.flatMap_def, List.flatMap_def]
  congr 1
  exact List.map_congr_left fun j hj => h j (List.mem_range.1 hj)

/-! ## The kept coordinates -/

def keptS (k : ℕ) (mask : Bits) : List ℕ := (List.range k).filter fun j => mask.getD j false

lemma tail_keptS (k : ℕ) (mask : Bits) :
    (keptS k mask).tail = (List.range k).filter (inTail mask) := by
  unfold keptS
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.filter_append, List.filter_append, ← ih]
    have h1 : (List.filter (fun j => mask.getD j false) (List.range k)) = [] ↔
        (List.range k).any (fun l => mask.getD l false) = false := by
      rw [List.filter_eq_nil_iff, List.any_eq_false]
    cases hk : mask.getD k false
    · have a : inTail mask k = false := by unfold inTail; rw [hk, Bool.false_and]
      rw [List.filter_singleton, List.filter_singleton, hk, a]
      simp
    · by_cases h : (List.filter (fun j => mask.getD j false) (List.range k)) = []
      · have a : inTail mask k = false := by unfold inTail; rw [h1.1 h, Bool.and_false]
        rw [List.filter_singleton, List.filter_singleton, hk, a, h]
        simp
      · have b : (List.range k).any (fun l => mask.getD l false) = true := by
          cases hc : (List.range k).any (fun l => mask.getD l false)
          · exact absurd (h1.2 hc) h
          · rfl
        have a : inTail mask k = true := by unfold inTail; rw [hk, b]; rfl
        rw [List.filter_singleton, List.filter_singleton, hk, a]
        rw [List.tail_append_of_ne_nil h]

lemma mem_keptS (k : ℕ) (mask : Bits) (j : ℕ) :
    j ∈ keptS k mask ↔ j < k ∧ mask.getD j false = true := by
  simp [keptS]

lemma countP_getD (l : List ℕ) (f : ℕ → Bool) :
    (List.range l.length).countP (fun a => f (l.getD a 0)) = l.countP f := by
  have e : l = (List.range l.length).map (fun a => l.getD a 0) := by
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    simp [h1]
  conv_rhs => rw [e, List.countP_map]
  rfl

lemma countP_tail_getD (l : List ℕ) (f : ℕ → Bool) :
    (List.range l.length).tail.countP (fun a => f (l.getD a 0)) = l.tail.countP f := by
  cases l with
  | nil => rfl
  | cons x l =>
    rw [List.length_cons, List.range_succ_eq_map, List.tail_cons, List.tail_cons, List.countP_map,
      ← countP_getD l f]
    refine List.countP_congr fun a _ => ?_
    simp

lemma countP_filter' (k : ℕ) (m f : ℕ → Bool) :
    ((List.range k).filter m).countP f = (List.range k).countP (fun j => m j && f j) := by
  rw [List.countP_filter]
  exact List.countP_congr fun a _ => by rw [Bool.and_comm]

/-! ## Transcripts -/

lemma verdict_snd (lam : ℕ) (r : Bits) (τ τ' : List (Bits × Bits))
    (h : τ.map Prod.snd = τ'.map Prod.snd) :
    (hatV E V).verdict lam r τ = (hatV E V).verdict lam r τ' := by
  have hl : τ.length = τ'.length := by
    simpa using congrArg List.length h
  simp only [hatV, h, hl]

lemma pairUp_flattenPairs (h : List (Bits × Bits)) (q : Bits) :
    pairUp (flattenPairs h ++ [q]) = h ∧ pairUp (flattenPairs h) = h := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | cons p h ih =>
    have e : flattenPairs (p :: h) = p.1 :: p.2 :: flattenPairs h := rfl
    rw [e]
    simp only [List.cons_append, pairUp, ih.1, ih.2, and_self]

lemma run_lengths (S : Strategy) (query : ℕ → List Bits → Bits) (u : Bits) (cs : List Bits) :
    (S.run query u cs).hist.length = cs.length ∧
      (S.run query u cs).answers.length = cs.length := by
  induction cs using List.reverseRecOn with
  | nil => exact ⟨rfl, rfl⟩
  | append_singleton cs c ih =>
    have e : S.run query u (cs ++ [c]) = S.runStep query u (S.run query u cs) c := by
      simp [Strategy.run, List.foldl_append]
    rw [e]
    simp [Strategy.runStep, ih.1, ih.2]

lemma run_snoc (S : Strategy) (query : ℕ → List Bits → Bits) (u : Bits) (cs : List Bits)
    (c : Bits) : S.run query u (cs ++ [c]) = S.runStep query u (S.run query u cs) c := by
  simp [Strategy.run, List.foldl_append]

/-! ## Runs of `B` as an expectation -/

variable (i : PreIndex) (B : Strategy)

/-- The joint answers of the run of `B` with coins `r`, tape `u` and outcomes `f`. -/
noncomputable def ansOf (r u : Bits) (f : B.Outcomes (V.rounds i.lam)) : List Bits :=
  (B.run ((hatPar E V i.k i.t).query i.lam r) u (B.outcomeList f)).answers

noncomputable def weightOf (r u : Bits) (f : B.Outcomes (V.rounds i.lam)) : ℝ :=
  ‖(B.run ((hatPar E V i.k i.t).query i.lam r) u (B.outcomeList f)).ket‖ ^ 2

lemma sum_weight (hB : B.Valid) (r u : Bits) : ∑ f, weightOf E V i B r u f = 1 :=
  TightPQRepetition.Main.Dev.Prob.sum_run B hB _ u _

/-- One execution of `B` with coins `r`. -/
noncomputable def runEx (hB : B.Valid) (r : Bits) : Ex Bits where
  E g := avgCoins B.tape fun u => ∑ f : B.Outcomes (V.rounds i.lam),
    weightOf E V i B r u f * g (pack (ansOf E V i B r u f))
  add g h := by
    simp only [mul_add, Finset.sum_add_distrib]
    exact (unif B.tape).add
      (fun u => ∑ f : B.Outcomes (V.rounds i.lam),
        weightOf E V i B r u f * g (pack (ansOf E V i B r u f)))
      (fun u => ∑ f : B.Outcomes (V.rounds i.lam),
        weightOf E V i B r u f * h (pack (ansOf E V i B r u f)))
  smul c g := by
    have e : (fun u => ∑ f : B.Outcomes (V.rounds i.lam),
        weightOf E V i B r u f * (c * g (pack (ansOf E V i B r u f)))) =
        fun u => c * ∑ f : B.Outcomes (V.rounds i.lam),
          weightOf E V i B r u f * g (pack (ansOf E V i B r u f)) := by
      funext u
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun f _ => by ring
    rw [e]
    exact (unif B.tape).smul c (fun u => ∑ f : B.Outcomes (V.rounds i.lam),
        weightOf E V i B r u f * g (pack (ansOf E V i B r u f)))
  mono g h H := by
    refine (unif B.tape).mono
      (fun u => ∑ f : B.Outcomes (V.rounds i.lam),
        weightOf E V i B r u f * g (pack (ansOf E V i B r u f)))
      (fun u => ∑ f : B.Outcomes (V.rounds i.lam),
        weightOf E V i B r u f * h (pack (ansOf E V i B r u f)))
      fun u => Finset.sum_le_sum fun f _ => ?_
    exact mul_le_mul_of_nonneg_left (H _) (sq_nonneg _)
  one := by
    simp only [mul_one, sum_weight E V i B hB]
    exact avg_const _ _

/-! ## Conditional probabilities -/

noncomputable def cntA (J : ℕ → Bool) (r A : Bits) : ℕ :=
  (List.range i.k).countP fun j => J j && accJ E V i j r A

/-- The coins of a query in the state `s`, every kept coordinate being fresh. -/
def qfull (s : St) (chunk : Bits) : Bits :=
  (List.range i.k).flatMap fun j =>
    if s.mask.getD j false then coordCoins (wI E V i) j chunk
    else s.R.getD j [] ++ (coordCoins (wI E V i) j chunk).drop (vcI V i)

noncomputable def prS (hB : B.Valid) (s : St) (thr : ℤ) : ℝ :=
  avgCoins (i.k * wI E V i) fun chunk =>
    (runEx E V i B hB (qfull E V i s chunk)).E fun A =>
      if thr ≤ (cntA E V i (fun j => s.mask.getD j false) (qfull E V i s chunk) A : ℤ) then 1 else 0

noncomputable def prC (hB : B.Valid) (s : St) (cand : Bits) (thr : ℤ) : ℝ :=
  avgCoins (i.k * wI E V i) fun chunk =>
    (runEx E V i B hB (qcoins E V i s cand chunk)).E fun A =>
      if thr ≤ (cntA E V i (inTail s.mask) (qcoins E V i s cand chunk) A : ℤ) then 1 else 0

lemma vc_le_w : vcI V i ≤ wI E V i := Nat.le_add_right _ _

lemma newMask_getD (s : St) (j : ℕ) (hj : j < i.k) :
    (newMask i s).getD j false = inTail s.mask j := by
  unfold newMask
  rw [List.getD_eq_getElem _ _ (by simpa using hj)]
  simp

lemma newR_getD (s : St) (cand : Bits) (j : ℕ) (hj : j < i.k) :
    (newR i s cand).getD j [] = if isFirst s.mask j then cand else s.R.getD j [] := by
  unfold newR
  rw [List.getD_eq_getElem _ _ (by simpa using hj)]
  simp

/-- Removing the first kept coordinate, with its query coins fixed to `cand`. -/
lemma prS_new (hB : B.Valid) (s : St) (cand : Bits) (t c : ℕ) (thr : ℤ) :
    prS E V i B hB ⟨newMask i s, t, c, newR i s cand⟩ thr = prC E V i B hB s cand thr := by
  have hq : ∀ chunk, qfull E V i ⟨newMask i s, t, c, newR i s cand⟩ chunk =
      qcoins E V i s cand chunk := by
    intro chunk
    unfold qfull qcoins
    refine flatMap_congr' _ fun j hj => ?_
    unfold coordQ
    simp only [newMask_getD i s j hj, newR_getD i s cand j hj]
    unfold inTail isFirst
    cases s.mask.getD j false <;>
      cases (List.range j).any (fun l => s.mask.getD l false) <;> simp
  have hc : ∀ r A, cntA E V i (fun j => (newMask i s).getD j false) r A =
      cntA E V i (inTail s.mask) r A := by
    intro r A
    unfold cntA
    refine List.countP_congr fun j hj => ?_
    simp only [newMask_getD i s j (List.mem_range.1 hj)]
  unfold prS prC
  simp only [hq, hc]

/-! ## `B` itself -/

lemma coordVerdict_run (lam j m : ℕ) (r : Bits) (hist answers : List Bits)
    (h1 : hist.length = answers.length) :
    (hatV E V).coordVerdict lam j r (hist.zip answers) =
      (hatV E V).verdict lam (coordCoins ((hatV E V).coins lam) j r)
        (answers.map fun a => (([] : Bits), coordMsg j a)) := by
  unfold Verifier.coordVerdict
  refine verdict_snd E V _ _ _ _ ?_
  unfold coordTranscript
  have : (hist.zip answers).map Prod.snd = answers := List.map_snd_zip (by omega)
  rw [List.map_map, List.map_map]
  conv_rhs => rw [← this]
  rw [List.map_map]
  rfl

lemma accJ_pack (j : ℕ) (r : Bits) (answers : List Bits) (h : answers.length = V.rounds i.lam) :
    accJ E V i j r (pack answers) =
      (hatV E V).verdict i.lam (coordCoins (wI E V i) j r)
        (answers.map fun a => (([] : Bits), coordMsg j a)) := by
  unfold accJ tauOf
  rw [unpack_pack, ← h]
  congr 1
  refine List.ext_getElem (by simp) fun l h1 h2 => ?_
  have : l < answers.length := by simpa using h1
  simp [this]

lemma prS_init (hB : B.Valid) :
    prS E V i B hB (init i) (i.t : ℤ) = B.acceptProb (hatPar E V i.k i.t) i.lam := by
  unfold prS Strategy.acceptProb Strategy.eventProb
  show _ = avgCoins (i.k * wI E V i) _
  refine avg_congr _ fun chunk hc => ?_
  have hm : ∀ j < i.k, (init i).mask.getD j false = true := by
    intro j hj
    simp [init, hj]
  have hq : qfull E V i (init i) chunk = chunk := by
    refine Eq.trans ?_ (flatMap_coordCoins (wI E V i) i.k chunk hc)
    exact flatMap_congr' _ fun j hj => by rw [if_pos (hm j hj)]
  rw [hq]
  dsimp only [runEx]
  refine avg_congr _ fun u _ => Finset.sum_congr rfl fun f _ => ?_
  have hl := run_lengths B ((hatPar E V i.k i.t).query i.lam chunk) u (B.outcomeList f)
  have hlen : (B.outcomeList f).length = V.rounds i.lam := by
    simp [Strategy.outcomeList]
  have hans : (ansOf E V i B chunk u f).length = V.rounds i.lam := hl.2.trans hlen
  have hcnt : cntA E V i (fun j => (init i).mask.getD j false) chunk
      (pack (ansOf E V i B chunk u f)) =
      (hatV E V).acceptCount i.lam (List.range i.k) chunk
        (transcriptOf (B.runAgainst (hatPar E V i.k i.t) i.lam chunk u (B.outcomeList f))) := by
    unfold cntA Verifier.acceptCount
    refine List.countP_congr fun j hj => ?_
    simp only [hm j (List.mem_range.1 hj), Bool.true_and, accJ_pack E V i j chunk _ hans]
    unfold transcriptOf Strategy.runAgainst
    rw [coordVerdict_run E V i.lam j (V.rounds i.lam)]
    · exact Iff.rfl
    · rw [List.length_map, hl.1, hl.2]
  have hv : (hatPar E V i.k i.t).verdict i.lam chunk
      (transcriptOf (B.runAgainst (hatPar E V i.k i.t) i.lam chunk u (B.outcomeList f))) =
      decide (i.t ≤ cntA E V i (fun j => (init i).mask.getD j false) chunk
        (pack (ansOf E V i B chunk u f))) := by
    rw [hcnt]
    rfl
  by_cases h : i.t ≤ cntA E V i (fun j => (init i).mask.getD j false) chunk
      (pack (ansOf E V i B chunk u f))
  · have h' : (i.t : ℤ) ≤ (cntA E V i (fun j => (init i).mask.getD j false) chunk
        (pack (ansOf E V i B chunk u f)) : ℤ) := Nat.cast_le.2 h
    refine (congrArg (fun z => weightOf E V i B chunk u f * z) (if_pos h')).trans ?_
    refine (mul_one _).trans ?_
    refine Eq.trans ?_ (if_pos (show _ = true from hv.trans (decide_eq_true h))).symm
    rfl
  · have h' : ¬ (i.t : ℤ) ≤ (cntA E V i (fun j => (init i).mask.getD j false) chunk
        (pack (ansOf E V i B chunk u f)) : ℤ) := fun c => h (Nat.cast_le.1 c)
    refine (congrArg (fun z => weightOf E V i B chunk u f * z) (if_neg h')).trans ?_
    refine (mul_zero _).trans (if_neg ?_).symm
    intro c
    exact h (of_decide_eq_true (hv.symm.trans c))

/-! ## The simulating adversary -/

section Sim

variable (s : St) (t' : ℕ)

def outOf : PreOutput := ⟨keptS i.k s.mask, t', fun j => s.R.getD j []⟩

/-- The coins of all coordinates as `A_S` sees them. -/
def chunkA (r' u : Bits) : Bits :=
  (List.range i.k).flatMap fun j =>
    if j ∈ keptS i.k s.mask then coordCoins (wI E V i) ((keptS i.k s.mask).idxOf j) r'
    else zeros (vcI V i) ++ coordCoins (chainCoins E V i.lam) j (u.drop B.tape)

def zr (chunk : Bits) : Bits :=
  (List.range i.k).flatMap fun j =>
    if j ∈ keptS i.k s.mask then coordCoins (wI E V i) j chunk
    else zeros (vcI V i) ++ (coordCoins (wI E V i) j chunk).drop (vcI V i)

/-- Change of variables from the randomness of `A_S` to that of `B`. -/
lemma avg_chunkA (F : Bits → ℝ)
    (hF : ∀ chunk : Bits, chunk.length = i.k * wI E V i → F (zr E V i s chunk) = F chunk) :
    avgCoins ((keptS i.k s.mask).length * wI E V i) (fun r' =>
        avgCoins (i.k * chainCoins E V i.lam) (fun d =>
          F ((List.range i.k).flatMap fun j =>
            if j ∈ keptS i.k s.mask then
              coordCoins (wI E V i) ((keptS i.k s.mask).idxOf j) r'
            else zeros (vcI V i) ++ coordCoins (chainCoins E V i.lam) j d))) =
      avgCoins (i.k * wI E V i) F := by
  set S := keptS i.k s.mask with hS
  set W := wI E V i with hW
  set vc := vcI V i with hvc
  set ch := chainCoins E V i.lam with hch
  set k := i.k with hk
  have hWe : W = vc + ch := rfl
  set a := S.length * W with ha
  set n := a + (k * ch + k * vc) with hn
  have hidx : ∀ j ∈ S, S.idxOf j < S.length := fun j hj => List.idxOf_lt_length_of_mem hj
  have hblock : ∀ (m b c q : ℕ), b < m → q < c → b * c + q < m * c := by
    intro m b c q h1 h2
    have : (b + 1) * c ≤ m * c := Nat.mul_le_mul_right _ h1
    rw [Nat.add_mul, one_mul] at this
    omega
  let pos : ℕ → ℕ → ℕ := fun j q =>
    if j ∈ S then S.idxOf j * W + q
    else if q < vc then a + k * ch + (j * vc + q)
    else a + (j * ch + (q - vc))
  have hpos : ∀ j < k, ∀ q < W, pos j q < n := by
    intro j hj q hq
    simp only [pos]
    split
    · rename_i h
      have := hblock _ _ _ _ (hidx j h) hq
      omega
    split
    · rename_i h
      have := hblock k j vc q hj h
      omega
    · have h : q - vc < ch := by omega
      have := hblock k j ch (q - vc) hj h
      omega
  have hdm : ∀ p < k * W, p / W < k ∧ p % W < W := by
    intro p hp
    have hW0 : 0 < W := by
      rcases Nat.eq_zero_or_pos W with h | h
      · rw [h, Nat.mul_zero] at hp; omega
      · exact h
    exact ⟨Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm]), Nat.mod_lt _ hW0⟩
  let σ : Fin (k * W) → Fin n := fun p =>
    ⟨pos (p.val / W) (p.val % W),
      hpos _ (hdm _ p.2).1 _ (hdm _ p.2).2⟩
  have uniq : ∀ (c b b' q q' : ℕ), q < c → q' < c → b * c + q = b' * c + q' → b = b' ∧ q = q' := by
    intro c b b' q q' h1 h2 h
    have hc : 0 < c := by omega
    have d : ∀ b q : ℕ, q < c → (b * c + q) / c = b ∧ (b * c + q) % c = q := by
      intro b q hq
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hc, Nat.add_mul_mod_self_right,
        Nat.div_eq_of_lt hq, Nat.mod_eq_of_lt hq]
      omega
    have e1 := d b q h1
    have e2 := d b' q' h2
    rw [h] at e1
    omega
  have hinj : Function.Injective σ := by
    intro p p' h
    have h' : pos (p.val / W) (p.val % W) = pos (p'.val / W) (p'.val % W) := congrArg Fin.val h
    have m := hdm _ p.2
    have m' := hdm _ p'.2
    have key : p.val / W = p'.val / W ∧ p.val % W = p'.val % W := by
      set j := p.val / W
      set q := p.val % W
      set j' := p'.val / W
      set q' := p'.val % W
      have bound1 : ∀ j ∈ S, ∀ q < W, S.idxOf j * W + q < a := fun j hj q hq =>
        hblock _ _ _ _ (hidx j hj) hq
      simp only [pos] at h'
      by_cases h1 : j ∈ S <;> by_cases h2 : j' ∈ S
      · rw [if_pos h1, if_pos h2] at h'
        obtain ⟨e1, e2⟩ := uniq W _ _ _ _ m.2 m'.2 h'
        exact ⟨(List.idxOf_inj h1).1 e1, e2⟩
      · rw [if_pos h1, if_neg h2] at h'
        have := bound1 j h1 q m.2
        split at h' <;> omega
      · rw [if_neg h1, if_pos h2] at h'
        have := bound1 j' h2 q' m'.2
        split at h' <;> omega
      · rw [if_neg h1, if_neg h2] at h'
        by_cases c1 : q < vc <;> by_cases c2 : q' < vc
        · rw [if_pos c1, if_pos c2] at h'
          exact uniq vc _ _ _ _ c1 c2 (by omega)
        · rw [if_pos c1, if_neg c2] at h'
          have := hblock k j' ch (q' - vc) m'.1 (by omega)
          omega
        · rw [if_neg c1, if_pos c2] at h'
          have := hblock k j ch (q - vc) m.1 (by omega)
          omega
        · rw [if_neg c1, if_neg c2] at h'
          obtain ⟨e1, e2⟩ := uniq ch j j' (q - vc) (q' - vc) (by omega) (by omega) (by omega)
          exact ⟨e1, by omega⟩
    refine Fin.ext ?_
    rw [← Nat.div_add_mod p.val W, ← Nat.div_add_mod p'.val W, key.1, key.2]
  -- the selected string
  have hsel := avg_select (k * W) n σ hinj (fun c => F (zr E V i s c))
  have hR : avgCoins (k * W) (fun c => F (zr E V i s c)) = avgCoins (k * W) F :=
    avg_congr _ hF
  rw [← hR, ← hsel]
  show _ = avgCoins (a + (k * ch + k * vc))
    (fun x => F (zr E V i s (List.ofFn fun p => x.getD (σ p).val false)))
  rw [avg_append]
  refine avg_congr a fun r' hr => ?_
  rw [avg_append]
  refine avg_congr (k * ch) fun d hd => ?_
  refine Eq.trans (avg_const (k * vc) _).symm (avg_congr (k * vc) fun w hw => ?_)
  congr 1
  unfold zr
  refine flatMap_congr' _ fun j hj => ?_
  set x := r' ++ (d ++ w) with hx
  have hcc : coordCoins W j (List.ofFn fun p : Fin (k * W) => x.getD (σ p).val false) =
      List.ofFn fun q : Fin W => x.getD (pos j q.val) false := by
    have hjW : j * W + W ≤ k * W := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hj
    unfold coordCoins
    refine List.ext_getElem (by simp; omega) fun q h1 h2 => ?_
    have hq : q < W := by simpa using h2
    have hW0 : 0 < W := by omega
    have e1 : (j * W + q) / W = j := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hW0, Nat.div_eq_of_lt hq, Nat.zero_add]
    have e2 : (j * W + q) % W = q := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hq]
    simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn, σ, e1, e2]
  show _ = if j ∈ S then coordCoins W j _ else zeros vc ++ (coordCoins W j _).drop vc
  rw [hcc]
  by_cases h : j ∈ S
  · rw [if_pos h, if_pos h]
    have hlt := hidx j h
    have hl : (coordCoins W (S.idxOf j) r').length = W :=
      length_coordCoins W S.length _ r' hr hlt
    refine List.ext_getElem (by rw [hl, List.length_ofFn]) fun q h1 h2 => ?_
    have hq : q < W := by simpa using h2
    have hb := hblock _ _ _ _ hlt hq
    have hb' : S.idxOf j * W + q < r'.length := by rw [hr]; exact hb
    simp only [List.getElem_ofFn, pos, if_pos h, coordCoins, List.getElem_take, List.getElem_drop]
    rw [hx, List.getD_append _ _ _ _ hb', List.getD_eq_getElem _ _ hb']
  · rw [if_neg h, if_neg h]
    have hl : (coordCoins ch j d).length = ch := length_coordCoins ch k j d hd hj
    congr 1
    refine List.ext_getElem (by rw [hl]; simp; omega) fun q h1 h2 => ?_
    have hq : q < ch := by rwa [hl] at h1
    have hb := hblock k j ch q hj hq
    have hb' : j * ch + q < d.length := by rw [hd]; exact hb
    have hnot : ¬ vc + q < vc := by omega
    simp only [List.getElem_drop, List.getElem_ofFn, pos, if_neg h, if_neg hnot,
      Nat.add_sub_cancel_left, coordCoins, List.getElem_take]
    rw [hx, List.getD_append_right _ _ _ _ (by omega), hr, Nat.add_sub_cancel_left,
      List.getD_append _ _ _ _ hb', List.getD_eq_getElem _ _ hb']

variable (hR : s.R.length = i.k) (hRl : ∀ j < i.k, s.mask.getD j false = false →
  (s.R.getD j []).length = vcI V i)

/-- The answer of `A_S` from the answer of `B`. -/
def pk (a : Bits) : Bits := pack ((keptS i.k s.mask).map fun j => coordMsg j a)

lemma coordMsg_pk (a : Bits) (b : ℕ) (hb : b < (keptS i.k s.mask).length) :
    coordMsg b (pk i s a) = coordMsg ((keptS i.k s.mask).getD b 0) a := by
  unfold pk
  conv_lhs => unfold coordMsg
  rw [unpack_pack, List.getD_eq_getElem _ _ (by simpa using hb), List.getElem_map,
    List.getD_eq_getElem _ _ hb]
  rfl

include hRl in
lemma coordCoins_qfull (r' u : Bits)
    (hr : r'.length = (keptS i.k s.mask).length * wI E V i)
    (hu : u.length = B.tape + i.k * chainCoins E V i.lam) (j : ℕ) (hj : j < i.k) :
    coordCoins (wI E V i) j (qfull E V i s (chunkA E V i B s r' u)) =
      if j ∈ keptS i.k s.mask then coordCoins (wI E V i) ((keptS i.k s.mask).idxOf j) r'
      else simCoins E V i.lam B (outOf i s t') j u := by
  have hd : (u.drop B.tape).length = i.k * chainCoins E V i.lam := by simp [hu]
  have hpiece : ∀ l < i.k, (if l ∈ keptS i.k s.mask then
      coordCoins (wI E V i) ((keptS i.k s.mask).idxOf l) r'
      else zeros (vcI V i) ++ coordCoins (chainCoins E V i.lam) l (u.drop B.tape)).length =
        wI E V i := by
    intro l hl
    split
    · rename_i h
      exact length_coordCoins _ _ _ _ hr (List.idxOf_lt_length_of_mem h)
    · rw [List.length_append, length_coordCoins _ _ _ _ hd hl]
      simp [zeros, wI, vcI]
  have hcA : ∀ l < i.k, coordCoins (wI E V i) l (chunkA E V i B s r' u) =
      (if l ∈ keptS i.k s.mask then coordCoins (wI E V i) ((keptS i.k s.mask).idxOf l) r'
      else zeros (vcI V i) ++ coordCoins (chainCoins E V i.lam) l (u.drop B.tape)) :=
    fun l hl => coordCoins_flatMap _ _ _ _ hpiece hl
  have hmask : ∀ l < i.k, s.mask.getD l false = decide (l ∈ keptS i.k s.mask) := by
    intro l hl
    rw [Bool.eq_iff_iff, decide_eq_true_eq, mem_keptS]
    simp [hl]
  have hdrop : ∀ l, (zeros (vcI V i) ++
      coordCoins (chainCoins E V i.lam) l (u.drop B.tape)).drop (vcI V i) =
        coordCoins (chainCoins E V i.lam) l (u.drop B.tape) :=
    fun l => List.drop_left' (by simp [zeros])
  unfold qfull
  rw [coordCoins_flatMap _ _ _ _ _ hj]
  · rw [hmask j hj, hcA j hj]
    by_cases h : j ∈ keptS i.k s.mask
    · simp only [h, decide_true, if_true]
    · simp only [h, decide_false, Bool.false_eq_true, if_false, hdrop]
      rfl
  · intro l hl
    rw [hcA l hl]
    split
    · rename_i h
      rw [hmask l hl, decide_eq_true_eq] at h
      rw [if_pos h]
      exact length_coordCoins _ _ _ _ hr (List.idxOf_lt_length_of_mem h)
    · rename_i h
      have h' : l ∉ keptS i.k s.mask := by
        intro hc
        exact h (by rw [hmask l hl]; exact decide_eq_true hc)
      rw [if_neg h', hdrop, List.length_append, hRl l hl (by simpa using h),
        length_coordCoins _ _ _ _ hd hl]
      rfl

include hRl in
/-- The run of `A_S` is the run of `B`. -/
lemma sim_run (r' u : Bits) (hr : r'.length = (keptS i.k s.mask).length * wI E V i)
    (hu : u.length = B.tape + i.k * chainCoins E V i.lam) (cs : List Bits) :
    let A := simAdversary E V i.lam i.k B (outOf i s t')
    let stA := A.run ((hatPar E V (keptS i.k s.mask).length t').query i.lam r') u cs
    let stB := B.run ((hatPar E V i.k i.t).query i.lam
      (qfull E V i s (chunkA E V i B s r' u))) (u.take B.tape) cs
    stA.ket = stB.ket ∧
      simReplay E V i.lam i.k B (outOf i s t') u stA.hist = (stB.hist, stB.answers) ∧
      stA.answers = stB.answers.map (pk i s) := by
  intro A stA stB
  set rB := qfull E V i s (chunkA E V i B s r' u) with hrB
  set qA := (hatPar E V (keptS i.k s.mask).length t').query i.lam r' with hqA
  set qB := (hatPar E V i.k i.t).query i.lam rB with hqB
  suffices H : ∀ cs : List Bits, (A.run qA u cs).ket = (B.run qB (u.take B.tape) cs).ket ∧
      simReplay E V i.lam i.k B (outOf i s t') u (A.run qA u cs).hist =
        ((B.run qB (u.take B.tape) cs).hist, (B.run qB (u.take B.tape) cs).answers) ∧
      (A.run qA u cs).answers = (B.run qB (u.take B.tape) cs).answers.map (pk i s) from H cs
  intro cs
  induction cs using List.reverseRecOn with
  | nil =>
    have e0 : (A.run qA u []).hist = [] := rfl
    have e1 : (B.run qB (u.take B.tape) []).hist = [] := rfl
    have e2 : (A.run qA u []).answers = [] := rfl
    have e3 : (B.run qB (u.take B.tape) []).answers = [] := rfl
    have k0 : (A.run qA u []).ket = B.init := rfl
    have k1 : (B.run qB (u.take B.tape) []).ket = B.init := rfl
    refine ⟨k0.trans k1.symm, ?_, ?_⟩
    · rw [e0, e1, e3, simReplay_eq]
      rfl
    · rw [e2, e3]
      rfl
  | append_singleton cs c ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have eA : A.run qA u (cs ++ [c]) = A.runStep qA u (A.run qA u cs) c := run_snoc _ _ _ _ _
    have eB : B.run qB (u.take B.tape) (cs ++ [c]) =
        B.runStep qB (u.take B.tape) (B.run qB (u.take B.tape) cs) c := run_snoc _ _ _ _ _
    rw [eA, eB]
    have lA := run_lengths A qA u cs
    have lB := run_lengths B qB (u.take B.tape) cs
    set a := A.run qA u cs with ha
    set b := B.run qB (u.take B.tape) cs with hb
    set j := b.hist.length with hj
    have haj : a.hist.length = j := lA.1.trans lB.1.symm
    -- the external query
    set Q := qA j a.answers with hQ
    have hQc : ∀ l < (keptS i.k s.mask).length, coordMsg l Q =
        (hatV E V).query i.lam (coordCoins (wI E V i) l r') j
          (coordAnswers ((keptS i.k s.mask).getD l 0) b.answers) := by
      intro l hl
      have e : Q = pack ((List.range (keptS i.k s.mask).length).map fun m =>
          (hatV E V).query i.lam (coordCoins (wI E V i) m r') j (coordAnswers m a.answers)) := by
        show pack (List.ofFn fun m : Fin (keptS i.k s.mask).length => _) = _
        congr 1
        refine List.ext_getElem (by simp) fun m h1 h2 => ?_
        simp
        rfl
      rw [e]
      unfold coordMsg
      rw [unpack_pack, List.getD_eq_getElem _ _ (by simpa using hl), List.getElem_map,
        List.getElem_range]
      have ec : coordAnswers l a.answers =
          coordAnswers ((keptS i.k s.mask).getD l 0) b.answers := by
        rw [h3]
        unfold coordAnswers
        rw [List.map_map]
        exact List.map_congr_left fun x _ => coordMsg_pk i s x l hl
      rw [ec]
    have hjoint : simJoint E V i.lam i.k B (outOf i s t') u j Q b.answers = qB j b.answers := by
      have e : qB j b.answers = pack ((List.range i.k).map fun m =>
          (hatV E V).query i.lam (coordCoins (wI E V i) m rB) j (coordAnswers m b.answers)) := by
        show pack (List.ofFn fun m : Fin i.k => _) = _
        congr 1
        refine List.ext_getElem (by simp) fun m h1 h2 => ?_
        simp
        rfl
      rw [e]
      unfold simJoint
      congr 1
      refine List.map_congr_left fun m hm => ?_
      have hm' := List.mem_range.1 hm
      rw [hrB, coordCoins_qfull E V i B s t' hRl r' u hr hu m hm']
      show (if m ∈ keptS i.k s.mask then coordMsg ((keptS i.k s.mask).idxOf m) Q else _) = _
      by_cases h : m ∈ keptS i.k s.mask
      · rw [if_pos h, if_pos h]
        have hl := List.idxOf_lt_length_of_mem h
        rw [hQc _ hl, List.getD_eq_getElem _ _ hl, List.getElem_idxOf]
      · rw [if_neg h, if_neg h]
    have hcore : A.toCore j (pack (controllerView u a.hist ++ [Q])) =
        B.toCore j (pack (controllerView (u.take B.tape) b.hist ++ [qB j b.answers])) := by
      show (simAdversary E V i.lam i.k B (outOf i s t')).toCore j _ = _
      simp only [simAdversary, unpack_pack, controllerView, List.cons_append, List.headD_cons,
        List.tail_cons, (pairUp_flattenPairs _ _).1, List.getLastD_concat]
      rw [h2]
      simp only [hjoint]
    set hA' := a.hist ++ [(Q, c)] with hhA
    set hB' := b.hist ++ [(qB j b.answers, c)] with hhB
    set ansB := B.toVerifier j (pack (controllerView (u.take B.tape) hB')) with hansB
    have hrep : simReplay E V i.lam i.k B (outOf i s t') u hA' = (hB', b.answers ++ [ansB]) := by
      have e : simReplay E V i.lam i.k B (outOf i s t') u hA' =
          stepF E V i.lam i.k B (outOf i s t') u
            (simReplay E V i.lam i.k B (outOf i s t') u a.hist) (Q, c) := by
        rw [hhA, simReplay_eq, List.foldl_append]
        rfl
      rw [e, h2]
      unfold stepF
      simp only [← hj, hjoint]
      rw [← hhB]
    have hans : A.toVerifier j (pack (controllerView u hA')) = pk i s ansB := by
      show (simAdversary E V i.lam i.k B (outOf i s t')).toVerifier j _ = _
      simp only [simAdversary, unpack_pack, controllerView, List.headD_cons,
        List.tail_cons, (pairUp_flattenPairs _ []).2]
      rw [hrep]
      simp only [List.getLastD_concat]
      rfl
    have RA : A.runStep qA u a c =
        { ket := act (outcomeProj (B.stepAt j).outW c *
              (B.stepAt j).op (A.toCore j (pack (controllerView u a.hist ++ [Q])))) a.ket
          hist := hA'
          answers := a.answers ++ [A.toVerifier j (pack (controllerView u hA'))] } := by
      unfold Strategy.runStep
      simp only [haj, ← hQ, ← hhA]
      rfl
    have RB : B.runStep qB (u.take B.tape) b c =
        { ket := act (outcomeProj (B.stepAt j).outW c *
              (B.stepAt j).op (B.toCore j (pack (controllerView (u.take B.tape) b.hist ++
                [qB j b.answers])))) b.ket
          hist := hB'
          answers := b.answers ++ [ansB] } := rfl
    rw [RA, RB]
    refine ⟨?_, hrep, ?_⟩
    · show act _ a.ket = act _ b.ket
      rw [hcore, h1]
      rfl
    · show a.answers ++ _ = (b.answers ++ [ansB]).map (pk i s)
      rw [hans, h3, List.map_append, List.map_singleton]

/-- The part of the randomness of `A_S`, translated into events of `B`. -/
lemma sim_event (hB : B.Valid)
    (Ev : Bits → List (Bits × Bits) → Prop) (cond : Bits → Bits → Bits → Prop)
    [∀ c r A, Decidable (cond c r A)]
    (hcond : ∀ chunk r A : Bits, chunk.length = i.k * wI E V i →
      (cond (zr E V i s chunk) r A ↔ cond chunk r A))
    (hEv : ∀ (r' u : Bits), r'.length = (keptS i.k s.mask).length * wI E V i →
      u.length = B.tape + i.k * chainCoins E V i.lam →
      ∀ f : B.Outcomes (V.rounds i.lam),
        Ev r' (transcriptOf ((simAdversary E V i.lam i.k B (outOf i s t')).runAgainst
          (hatPar E V (keptS i.k s.mask).length t') i.lam r' u (B.outcomeList f))) ↔
        cond (chunkA E V i B s r' u) (qfull E V i s (chunkA E V i B s r' u))
          (pack (ansOf E V i B (qfull E V i s (chunkA E V i B s r' u)) (u.take B.tape) f)))
    (hRl : ∀ j < i.k, s.mask.getD j false = false → (s.R.getD j []).length = vcI V i) :
    (simAdversary E V i.lam i.k B (outOf i s t')).eventProb
        (hatPar E V (keptS i.k s.mask).length t') i.lam Ev =
      avgCoins (i.k * wI E V i) fun chunk =>
        (runEx E V i B hB (qfull E V i s chunk)).E fun A =>
          if cond chunk (qfull E V i s chunk) A then 1 else 0 := by
  classical
  set G : Bits → Bits → ℝ := fun uB chunk => ∑ f : B.Outcomes (V.rounds i.lam),
    weightOf E V i B (qfull E V i s chunk) uB f *
      (if cond chunk (qfull E V i s chunk)
        (pack (ansOf E V i B (qfull E V i s chunk) uB f)) then 1 else 0) with hG
  have hGz : ∀ uB chunk, chunk.length = i.k * wI E V i → G uB (zr E V i s chunk) = G uB chunk := by
    intro uB chunk hc
    have hq : qfull E V i s (zr E V i s chunk) = qfull E V i s chunk := by
      have hpiece : ∀ l < i.k, (if l ∈ keptS i.k s.mask then coordCoins (wI E V i) l chunk
          else zeros (vcI V i) ++ (coordCoins (wI E V i) l chunk).drop (vcI V i)).length =
            wI E V i := by
        intro l hl
        have h1 := length_coordCoins _ _ _ _ hc hl
        split
        · exact h1
        · have := vc_le_w E V i
          simp [zeros, h1]; omega
      unfold qfull
      refine flatMap_congr' _ fun j hj => ?_
      have e : coordCoins (wI E V i) j (zr E V i s chunk) = _ :=
        coordCoins_flatMap _ _ _ _ hpiece hj
      rw [e]
      cases h : s.mask.getD j false
      · have h' : j ∉ keptS i.k s.mask := by rw [mem_keptS, h]; simp
        simp only [Bool.false_eq_true, if_false, if_neg h']
        rw [List.drop_left' (by simp [zeros])]
      · have h' : j ∈ keptS i.k s.mask := (mem_keptS _ _ _).2 ⟨hj, h⟩
        simp only [if_true, if_pos h']
    simp only [hG, hq]
    refine Finset.sum_congr rfl fun f _ => ?_
    simp only [hcond chunk _ _ hc]
  have step1 : (simAdversary E V i.lam i.k B (outOf i s t')).eventProb
      (hatPar E V (keptS i.k s.mask).length t') i.lam Ev =
      avgCoins ((keptS i.k s.mask).length * wI E V i) fun r' =>
        avgCoins (B.tape + i.k * chainCoins E V i.lam) fun u =>
          G (u.take B.tape) (chunkA E V i B s r' u) := by
    unfold Strategy.eventProb
    show avgCoins ((keptS i.k s.mask).length * wI E V i) _ = _
    refine avg_congr _ fun r' hr => ?_
    show avgCoins (B.tape + i.k * chainCoins E V i.lam) _ = _
    refine avg_congr _ fun u hu => ?_
    refine Finset.sum_congr rfl fun f _ => ?_
    have h := (sim_run E V i B s t' hRl r' u hr hu (B.outcomeList f)).1
    have hk : ‖((simAdversary E V i.lam i.k B (outOf i s t')).runAgainst
        (hatPar E V (keptS i.k s.mask).length t') i.lam r' u (B.outcomeList f)).ket‖ ^ 2 =
        weightOf E V i B (qfull E V i s (chunkA E V i B s r' u)) (u.take B.tape) f := by
      unfold weightOf Strategy.runAgainst
      exact congrArg (fun v => ‖v‖ ^ 2) h
    show (if Ev r' (transcriptOf ((simAdversary E V i.lam i.k B (outOf i s t')).runAgainst
        (hatPar E V (keptS i.k s.mask).length t') i.lam r' u (B.outcomeList f))) then
          ‖((simAdversary E V i.lam i.k B (outOf i s t')).runAgainst
            (hatPar E V (keptS i.k s.mask).length t') i.lam r' u (B.outcomeList f)).ket‖ ^ 2
          else 0) = _
    rw [hk]
    simp only [mul_ite, mul_one, mul_zero]
    exact if_congr (hEv r' u hr hu f) rfl rfl
  rw [step1]
  have step2 : ∀ r' : Bits, avgCoins (B.tape + i.k * chainCoins E V i.lam) (fun u =>
        G (u.take B.tape) (chunkA E V i B s r' u)) =
      avgCoins B.tape (fun uB => avgCoins (i.k * chainCoins E V i.lam) fun d =>
        G uB ((List.range i.k).flatMap fun j =>
          if j ∈ keptS i.k s.mask then
            coordCoins (wI E V i) ((keptS i.k s.mask).idxOf j) r'
          else zeros (vcI V i) ++ coordCoins (chainCoins E V i.lam) j d)) := by
    intro r'
    rw [avg_append]
    refine avg_congr _ fun uB huB => avg_congr _ fun d _ => ?_
    unfold chunkA
    rw [List.take_left' huB, List.drop_left' huB]
  simp only [step2]
  rw [avg_comm]
  have step3 : ∀ uB : Bits, avgCoins ((keptS i.k s.mask).length * wI E V i) (fun r' =>
      avgCoins (i.k * chainCoins E V i.lam) fun d =>
        G uB ((List.range i.k).flatMap fun j =>
          if j ∈ keptS i.k s.mask then
            coordCoins (wI E V i) ((keptS i.k s.mask).idxOf j) r'
          else zeros (vcI V i) ++ coordCoins (chainCoins E V i.lam) j d)) =
      avgCoins (i.k * wI E V i) (G uB) := fun uB => avg_chunkA E V i s (G uB) (hGz uB)
  simp only [step3]
  rw [avg_comm]
  rfl

lemma transcript_count (r' u : Bits) (hr : r'.length = (keptS i.k s.mask).length * wI E V i)
    (hu : u.length = B.tape + i.k * chainCoins E V i.lam)
    (hRl : ∀ j < i.k, s.mask.getD j false = false → (s.R.getD j []).length = vcI V i)
    (f : B.Outcomes (V.rounds i.lam)) (a : ℕ) (ha : a < (keptS i.k s.mask).length) :
    (hatV E V).coordVerdict i.lam a r'
        (transcriptOf ((simAdversary E V i.lam i.k B (outOf i s t')).runAgainst
          (hatPar E V (keptS i.k s.mask).length t') i.lam r' u (B.outcomeList f))) =
      accJ E V i ((keptS i.k s.mask).getD a 0) (qfull E V i s (chunkA E V i B s r' u))
        (pack (ansOf E V i B (qfull E V i s (chunkA E V i B s r' u)) (u.take B.tape) f)) := by
  have h := sim_run E V i B s t' hRl r' u hr hu (B.outcomeList f)
  simp only at h
  set j := (keptS i.k s.mask).getD a 0 with hj
  have hjm : j ∈ keptS i.k s.mask := by
    rw [hj, List.getD_eq_getElem _ _ ha]; exact List.getElem_mem ha
  have hjk : j < i.k := ((mem_keptS _ _ _).1 hjm).1
  have hidx : (keptS i.k s.mask).idxOf j = a := by
    have hnd : (keptS i.k s.mask).Nodup := List.nodup_range.filter _
    rw [hj, List.getD_eq_getElem _ _ ha]
    exact hnd.idxOf_getElem a ha
  set rB := qfull E V i s (chunkA E V i B s r' u) with hrB
  have hl := run_lengths B ((hatPar E V i.k i.t).query i.lam rB) (u.take B.tape) (B.outcomeList f)
  have hlA := run_lengths (simAdversary E V i.lam i.k B (outOf i s t'))
    ((hatPar E V (keptS i.k s.mask).length t').query i.lam r') u (B.outcomeList f)
  have hlen : (B.outcomeList f).length = V.rounds i.lam := by
    simp [Strategy.outcomeList]
  have hans : (ansOf E V i B rB (u.take B.tape) f).length = V.rounds i.lam := hl.2.trans hlen
  rw [accJ_pack E V i j rB _ hans]
  unfold transcriptOf Strategy.runAgainst
  rw [coordVerdict_run E V i.lam a (V.rounds i.lam)]
  swap
  · rw [List.length_map]; exact hlA.1.trans hlA.2.symm
  have hcoins : coordCoins ((hatV E V).coins i.lam) a r' = coordCoins (wI E V i) j rB := by
    show coordCoins (wI E V i) a r' = _
    rw [hrB, coordCoins_qfull E V i B s t' hRl r' u hr hu j hjk, if_pos hjm, hidx]
  rw [hcoins]
  congr 1
  rw [h.2.2]
  unfold ansOf
  rw [List.map_map]
  refine List.map_congr_left fun x _ => ?_
  simp only [Function.comp]
  rw [coordMsg_pk i s x a ha]

/-- `acceptProb` of `A_S`. -/
lemma sim_accept (hB : B.Valid)
    (hRl : ∀ j < i.k, s.mask.getD j false = false → (s.R.getD j []).length = vcI V i) :
    (simAdversary E V i.lam i.k B (outOf i s t')).acceptProb
        (hatPar E V (keptS i.k s.mask).length t') i.lam = prS E V i B hB s t' := by
  classical
  unfold Strategy.acceptProb
  have hc : ∀ r A, cntA E V i (fun j => s.mask.getD j false) r A =
      (keptS i.k s.mask).countP (fun j => accJ E V i j r A) := by
    intro r A
    unfold cntA keptS
    rw [countP_filter']
  rw [sim_event E V i B s t' hB _ (fun _ r A =>
    (t' : ℤ) ≤ (cntA E V i (fun j => s.mask.getD j false) r A : ℤ))
    (fun _ _ _ _ => Iff.rfl) ?_ hRl]
  · rfl
  intro r' u hr hu f
  set τ := transcriptOf ((simAdversary E V i.lam i.k B (outOf i s t')).runAgainst
    (hatPar E V (keptS i.k s.mask).length t') i.lam r' u (B.outcomeList f)) with hτ
  set rB := qfull E V i s (chunkA E V i B s r' u) with hrB
  set A := pack (ansOf E V i B rB (u.take B.tape) f) with hA
  have : (hatV E V).acceptCount i.lam (List.range (keptS i.k s.mask).length) r' τ =
      cntA E V i (fun j => s.mask.getD j false) rB A := by
    rw [hc, ← countP_getD]
    unfold Verifier.acceptCount
    refine List.countP_congr fun a ha => ?_
    rw [hτ, transcript_count E V i B s t' r' u hr hu hRl f a (List.mem_range.1 ha)]
  show decide (t' ≤ (hatV E V).acceptCount i.lam (List.range (keptS i.k s.mask).length) r' τ) =
    true ↔ _
  rw [this, decide_eq_true_eq, Nat.cast_le]

/-- The conditional tail of `A_S`. -/
lemma sim_tail (hB : B.Valid)
    (hRl : ∀ j < i.k, s.mask.getD j false = false → (s.R.getD j []).length = vcI V i)
    (hne : 1 ≤ (keptS i.k s.mask).length) (rstar : Bits) (hrs : rstar.length = vcI V i)
    (thr : ℤ) :
    tailGiven E V (simAdversary E V i.lam i.k B (outOf i s t')) i.lam
        (keptS i.k s.mask).length t' rstar thr = prC E V i B hB s rstar thr := by
  classical
  set S := keptS i.k s.mask with hS
  have hS0 : 0 < S.length := hne
  set j0 := S.getD 0 0 with hj0
  have hj0m : j0 ∈ S := by
    rw [hj0, List.getD_eq_getElem _ _ hS0]; exact List.getElem_mem hS0
  have hj0k : j0 < i.k := ((mem_keptS _ _ _).1 hj0m).1
  have hidx : S.idxOf j0 = 0 := by
    have hnd : S.Nodup := List.nodup_range.filter _
    rw [hj0, List.getD_eq_getElem _ _ hS0]
    exact hnd.idxOf_getElem 0 hS0
  have hc : ∀ r A, cntA E V i (inTail s.mask) r A =
      S.tail.countP (fun j => accJ E V i j r A) := by
    intro r A
    unfold cntA
    rw [hS, tail_keptS, countP_filter']
  unfold tailGiven
  have hzr : ∀ chunk : Bits, chunk.length = i.k * wI E V i →
      coordCoins (wI E V i) j0 (zr E V i s chunk) = coordCoins (wI E V i) j0 chunk := by
    intro chunk hch
    have hpiece : ∀ l < i.k, (if l ∈ keptS i.k s.mask then coordCoins (wI E V i) l chunk
        else zeros (vcI V i) ++ (coordCoins (wI E V i) l chunk).drop (vcI V i)).length =
          wI E V i := by
      intro l hl
      have h1 := length_coordCoins _ _ _ _ hch hl
      split
      · exact h1
      · have := vc_le_w E V i
        simp [zeros, h1]; omega
    have e : coordCoins (wI E V i) j0 (zr E V i s chunk) = _ :=
      coordCoins_flatMap _ _ _ _ hpiece hj0k
    rw [e, ← hS, if_pos hj0m]
  have key := sim_event E V i B s t' hB
    (fun r τ => hatQueryCoins V i.lam r = rstar ∧
      thr ≤ ((hatV E V).acceptCount i.lam (List.range S.length).tail r τ : ℤ))
    (fun chunk r A => (coordCoins (wI E V i) j0 chunk).take (vcI V i) = rstar ∧
      thr ≤ (cntA E V i (inTail s.mask) r A : ℤ))
    (fun chunk r A hch => by rw [hzr chunk hch]) ?_ hRl
  swap
  · intro r' u hr hu f
    set τ := transcriptOf ((simAdversary E V i.lam i.k B (outOf i s t')).runAgainst
      (hatPar E V S.length t') i.lam r' u (B.outcomeList f)) with hτ
    set rB := qfull E V i s (chunkA E V i B s r' u) with hrB
    set A := pack (ansOf E V i B rB (u.take B.tape) f) with hA
    have hcnt : (hatV E V).acceptCount i.lam (List.range S.length).tail r' τ =
        cntA E V i (inTail s.mask) rB A := by
      rw [hc, ← countP_tail_getD]
      unfold Verifier.acceptCount
      refine List.countP_congr fun a ha => ?_
      rw [hτ, transcript_count E V i B s t' r' u hr hu hRl f a
        (List.mem_range.1 (List.mem_of_mem_tail ha))]
    have hq : hatQueryCoins V i.lam r' =
        (coordCoins (wI E V i) j0 (chunkA E V i B s r' u)).take (vcI V i) := by
      have hd : (u.drop B.tape).length = i.k * chainCoins E V i.lam := by simp [hu]
      have e : coordCoins (wI E V i) j0 (chunkA E V i B s r' u) =
          coordCoins (wI E V i) 0 r' := by
        unfold chunkA
        rw [coordCoins_flatMap _ _ _ _ _ hj0k, ← hS, if_pos hj0m, hidx]
        intro l hl
        split
        · rename_i h
          exact length_coordCoins _ _ _ _ hr (List.idxOf_lt_length_of_mem h)
        · rw [List.length_append, length_coordCoins _ _ _ _ hd hl]
          simp [zeros, wI, vcI]
      rw [e]
      unfold coordCoins hatQueryCoins
      rw [Nat.zero_mul, List.drop_zero, List.take_take, min_eq_left (vc_le_w E V i)]
      rfl
    rw [hcnt, hq]
  rw [← hS] at key
  rw [key]
  have e1 : ∀ chunk : Bits, (runEx E V i B hB (qfull E V i s chunk)).E (fun A =>
        if (coordCoins (wI E V i) j0 chunk).take (vcI V i) = rstar ∧
          thr ≤ (cntA E V i (inTail s.mask) (qfull E V i s chunk) A : ℤ) then 1 else 0) =
      if (chunk.drop (j0 * wI E V i)).take (vcI V i) = rstar then
        (runEx E V i B hB (qfull E V i s chunk)).E (fun A =>
          if thr ≤ (cntA E V i (inTail s.mask) (qfull E V i s chunk) A : ℤ) then 1 else 0)
      else 0 := by
    intro chunk
    have e : (coordCoins (wI E V i) j0 chunk).take (vcI V i) =
        (chunk.drop (j0 * wI E V i)).take (vcI V i) := by
      unfold coordCoins
      rw [List.take_take, min_eq_left (vc_le_w E V i)]
    rw [e]
    split
    · rename_i h
      simp only [h, true_and]
    · rename_i h
      simp only [h, false_and, if_false]
      exact (runEx E V i B hB _).zero
  simp only [e1]
  have hjW : j0 * wI E V i + wI E V i ≤ i.k * wI E V i := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hj0k
  set a := j0 * wI E V i with ha
  set b := i.k * wI E V i - a - vcI V i with hb
  have hsplit : i.k * wI E V i = a + (vcI V i + b) := by
    have := vc_le_w E V i
    omega
  have hcond := avg_condition a (vcI V i) b rstar hrs (fun chunk =>
    (runEx E V i B hB (qfull E V i s chunk)).E (fun A =>
      if thr ≤ (cntA E V i (inTail s.mask) (qfull E V i s chunk) A : ℤ) then 1 else 0))
  rw [← hsplit] at hcond
  rw [hcond]
  have hcoins : (2 : ℝ) ^ V.coins i.lam * ((2 : ℝ) ^ vcI V i)⁻¹ = 1 :=
    mul_inv_cancel₀ (by positivity)
  rw [← mul_assoc, hcoins, one_mul]
  unfold prC
  refine avg_congr _ fun chunk hch => ?_
  have hq : qfull E V i s (chunk.take a ++ rstar ++ chunk.drop (a + vcI V i)) =
      qcoins E V i s rstar chunk := by
    set c' := chunk.take a ++ rstar ++ chunk.drop (a + vcI V i) with hc'
    have hlta : (chunk.take a).length = a := by rw [List.length_take]; omega
    unfold qfull qcoins
    refine flatMap_congr' _ fun j hj => ?_
    have hjw : j * wI E V i + wI E V i ≤ i.k * wI E V i := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hj
    have hl' : c'.length = chunk.length := by
      have := vc_le_w E V i
      simp [hc', hrs, hlta]; omega
    have hlen1 := length_coordCoins _ _ _ _ hch hj
    -- bits of the replaced chunk
    have bit : ∀ p < chunk.length, c'.getD p false =
        if a ≤ p ∧ p < a + vcI V i then rstar.getD (p - a) false else chunk.getD p false := by
      intro p hp
      have := vc_le_w E V i
      rw [hc', List.append_assoc]
      by_cases h1 : p < a
      · rw [List.getD_append _ _ _ _ (by omega), if_neg (by omega),
          List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hp, List.getElem_take]
      · rw [List.getD_append_right _ _ _ _ (by omega), hlta]
        by_cases h2 : p < a + vcI V i
        · rw [List.getD_append _ _ _ _ (by omega), if_pos ⟨by omega, h2⟩]
        · rw [List.getD_append_right _ _ _ _ (by omega), if_neg (by omega), hrs, getD_drop]
          congr 1
          omega
    have other : j ≠ j0 → coordCoins (wI E V i) j c' = coordCoins (wI E V i) j chunk := by
      intro hne'
      have hlen2 := length_coordCoins _ _ _ c' (hl'.trans hch) hj
      refine List.ext_getElem (hlen2.trans hlen1.symm) fun q h1 h2 => ?_
      have hq : q < wI E V i := by omega
      have hp : j * wI E V i + q < chunk.length := by omega
      have hp' : j * wI E V i + q < c'.length := by omega
      have hout : ¬ (a ≤ j * wI E V i + q ∧ j * wI E V i + q < a + vcI V i) := by
        have := vc_le_w E V i
        rcases Nat.lt_or_gt_of_ne hne' with h | h
        · have : (j + 1) * wI E V i ≤ j0 * wI E V i := Nat.mul_le_mul_right _ h
          rw [Nat.add_mul, one_mul] at this
          omega
        · have : (j0 + 1) * wI E V i ≤ j * wI E V i := Nat.mul_le_mul_right _ h
          rw [Nat.add_mul, one_mul] at this
          omega
      have := bit _ hp
      rw [if_neg hout, List.getD_eq_getElem _ _ hp', List.getD_eq_getElem _ _ hp] at this
      simpa only [coordCoins, List.getElem_take, List.getElem_drop] using this
    have first : coordCoins (wI E V i) j0 c' =
        rstar ++ (coordCoins (wI E V i) j0 chunk).drop (vcI V i) := by
      have e : c'.drop a = rstar ++ chunk.drop (a + vcI V i) := by
        rw [hc', List.append_assoc, List.drop_left' hlta]
      have hvw := vc_le_w E V i
      unfold coordCoins
      rw [← ha, e, List.take_append, hrs, List.take_of_length_le (by omega : rstar.length ≤ _),
        List.drop_take, List.drop_drop]
    have hfirst : isFirst s.mask j = true ↔ j = j0 := by
      have hnotin : j0 ∉ S.tail := by
        have hnd : S.Nodup := List.nodup_range.filter _
        have e : S = j0 :: S.tail := by
          cases hS' : S with
          | nil => rw [hS'] at hS0; simp at hS0
          | cons x l => simp [hj0, hS']
        rw [e] at hnd
        exact (List.nodup_cons.1 hnd).1
      have hmem : ∀ l < i.k, (l ∈ S.tail ↔ inTail s.mask l = true) := by
        intro l hl
        rw [hS, tail_keptS, List.mem_filter, List.mem_range]
        simp [hl]
      have hiff : ∀ l < i.k, (isFirst s.mask l = true ↔ l ∈ S ∧ l ∉ S.tail) := by
        intro l hl
        rw [hmem l hl, hS, mem_keptS]
        unfold isFirst inTail
        cases s.mask.getD l false <;>
          cases (List.range l).any (fun m => s.mask.getD m false) <;> simp [hl]
      rw [hiff j hj]
      constructor
      · rintro ⟨h1, h2⟩
        have e : S = j0 :: S.tail := by
          cases hS' : S with
          | nil => rw [hS'] at hS0; simp at hS0
          | cons x l => simp [hj0, hS']
        rw [e, List.mem_cons] at h1
        exact h1.resolve_right h2
      · rintro rfl
        exact ⟨hj0m, hnotin⟩
    unfold coordQ
    by_cases h : j = j0
    · subst h
      have hm : s.mask.getD j0 false = true := ((mem_keptS _ _ _).1 hj0m).2
      rw [hm, if_pos rfl, if_pos rfl, if_pos (hfirst.2 rfl), first]
    · have hf : isFirst s.mask j = false := by
        cases hh : isFirst s.mask j
        · rfl
        · exact absurd (hfirst.1 hh) h
      rw [other h, hf]
      simp
  simp only [hq]

end Sim

end TightPQRepetition.Main.Dev.L37
end

section
set_option autoImplicit false

/-! Lemma 3.7: the analysis of the preprocessor. -/

namespace TightPQRepetition.Main.Dev.L37

open TightPQRepetition.Main.PreImpl

open TightPQRepetition.Main QAlgorithms

variable (E : EncScheme) (V : Verifier)

/-! ## The inputs of `T` -/

lemma flattenPairs_cons (p : Bits × Bits) (h : List (Bits × Bits)) :
    flattenPairs (p :: h) = p.1 :: p.2 :: flattenPairs h := rfl

lemma length_flattenPairs (h : List (Bits × Bits)) : (flattenPairs h).length = 2 * h.length := by
  induction h with
  | nil => rfl
  | cons p h ih =>
    rw [flattenPairs_cons]
    simp only [List.length_cons, ih]
    omega

lemma getD_flattenPairs (h : List (Bits × Bits)) (f : ℕ) :
    (flattenPairs h).getD (2 * f) [] = (h.getD f ([], [])).1 ∧
      (flattenPairs h).getD (2 * f + 1) [] = (h.getD f ([], [])).2 := by
  induction h generalizing f with
  | nil => exact ⟨rfl, rfl⟩
  | cons p h ih =>
    rw [flattenPairs_cons]
    cases f with
    | zero => exact ⟨rfl, rfl⟩
    | succ f =>
      have e : 2 * (f + 1) = 2 * f + 1 + 1 := by ring
      rw [e]
      simp only [List.getD_cons_succ]
      exact ih f

section Input

variable (i : PreIndex) (aν aε seed : Bits) (hist : List (Bits × Bits))

lemma unpack_input : unpack (Preprocessor.input aν aε seed hist) =
    aν :: aε :: seed :: flattenPairs hist := unpack_pack _

lemma seedOf_input : seedOf (Preprocessor.input aν aε seed hist) = seed := by
  unfold seedOf
  rw [unpack_input]
  rfl

lemma aνOf_input (h : aν.length = prI i + 2) :
    aνOf i (Preprocessor.input aν aε seed hist) = bitsVal aν := by
  unfold aνOf
  rw [unpack_input]
  show bitsVal (aν.take _) = _
  rw [List.take_of_length_le h.le]

lemma aεOf_input (h : aε.length = prI i + 2) :
    aεOf i (Preprocessor.input aν aε seed hist) = bitsVal aε := by
  unfold aεOf
  rw [unpack_input]
  show bitsVal (aε.take _) = _
  rw [List.take_of_length_le h.le]

lemma nEntries_input : nEntries (Preprocessor.input aν aε seed hist) = hist.length := by
  unfold nEntries
  rw [unpack_input]
  simp only [List.length_cons, length_flattenPairs]
  omega

lemma entry_input (f : ℕ) :
    entryR (Preprocessor.input aν aε seed hist) f = (hist.getD f ([], [])).1 ∧
      entryA (Preprocessor.input aν aε seed hist) f = (hist.getD f ([], [])).2 := by
  unfold entryR entryA
  rw [unpack_input]
  have e1 : 3 + 2 * f = 2 * f + 1 + 1 + 1 := by ring
  have e2 : 3 + 2 * f + 1 = 2 * f + 1 + 1 + 1 + 1 := by ring
  rw [e2, e1]
  simp only [List.getD_cons_succ]
  exact getD_flattenPairs hist f

end Input

lemma decode_out (i : PreIndex) (x : Bits) :
    decodeOutput i.k (outF E V i x) =
      outOf i (stateAt E V i x (kbI i)) (stateAt E V i x (kbI i)).t := by
  unfold decodeOutput outF outOf keptS
  rw [unpack_pack]
  simp only [List.getD_cons_zero, List.getD_cons_succ, List.length_replicate]
  congr 1
  funext j
  have e : 2 + j = j + 1 + 1 := by ring
  rw [e]
  simp only [List.getD_cons_succ]

attribute [local irreducible] prI m0I m1I m2I kbI bsI slI vcI wI qsI

/-! ## The process -/

section Process

variable (i : PreIndex) (B : Strategy) (hB : B.Valid)

/-- One sample of a block. -/
noncomputable def DEx (s : St) (cand : Bits) : Ex Rec :=
  (unif (slI E V i)).bind fun smp =>
    (runEx E V i B hB (qcoins E V i s cand (chunkOf E V i smp))).map fun A =>
      ⟨qcoins E V i s cand (chunkOf E V i smp), A, bernOf E V i smp⟩

lemma DEx_E (s : St) (cand : Bits) (g : Rec → ℝ) :
    (DEx E V i B hB s cand).E g = avgCoins (slI E V i) fun smp =>
      (runEx E V i B hB (qcoins E V i s cand (chunkOf E V i smp))).E fun A =>
        g ⟨qcoins E V i s cand (chunkOf E V i smp), A, bernOf E V i smp⟩ := rfl

open Classical in
/-- The probability that the final state is good, `n` blocks before the end. -/
noncomputable def Vf (good : St → Prop) (aν aε : ℕ) : ℕ → St → ℝ
  | 0, s => if good s then 1 else 0
  | n + 1, s => avgCoins (vcI V i) fun cand =>
      ((DEx E V i B hB s cand).iid (m2I i)).E fun recs =>
        Vf good aν aε n (step E V i aν aε s cand recs)

variable (p : PreParams) (hp : p.index = i) (hk : p.k = i.k) (hl : p.lam = i.lam)
  (aν aε : Bits) (haν : aν.length = prI i + 2) (haε : aε.length = prI i + 2)
  (good : PreOutput → Prop)

include hp hk hl haν haε hB in
lemma avg_prob (m : ℕ) : ∀ (b : ℕ), b + m = kbI i → ∀ (pre : Bits) (hist : List (Bits × Bits))
    (s : St), pre.length = b * bsI E V i → hist.length = b * m2I i →
    (∀ rest tail, stateAt E V i (Preprocessor.input aν aε (pre ++ rest) (hist ++ tail)) b = s) →
    avgCoins (m * bsI E V i) (fun rest =>
        (TP E V).prob p aν aε (hatPar E V i.k i.t) B good (pre ++ rest) (m * m2I i) hist) =
      Vf E V i B hB (fun s => good (outOf i s s.t)) (bitsVal aν) (bitsVal aε) m s := by
  classical
  induction m with
  | zero =>
    intro b hbm pre hist s hpre hhist hs
    rw [Nat.zero_mul, Nat.zero_mul, avg_zero_len, List.append_nil]
    have hb : b = kbI i := by omega
    have h := hs [] []
    rw [List.append_nil, List.append_nil, hb] at h
    show (if good (decodeOutput p.k (outF E V p.index (Preprocessor.input aν aε pre hist)))
      then (1 : ℝ) else 0) = if good (outOf i s s.t) then 1 else 0
    rw [hp, hk, decode_out, h]
  | succ m ih =>
    intro b hbm pre hist s hpre hhist hs
    have inner : ∀ cand : Bits, cand.length = vcI V i → ∀ (n d : ℕ), d + n = m2I i →
        ∀ (done : Bits) (ent : List (Bits × Bits)) (recs : List Rec),
          done.length = d * slI E V i → ent.length = d → recs.length = d →
          (∀ σ < d, recs[σ]? = some ⟨(ent.getD σ ([], [])).1, (ent.getD σ ([], [])).2,
            bernOf E V i ((done.drop (σ * slI E V i)).take (slI E V i))⟩) →
          avgCoins (n * slI E V i) (fun smps => avgCoins (m * bsI E V i) fun rest =>
              (TP E V).prob p aν aε (hatPar E V i.k i.t) B good
                (pre ++ (cand ++ (done ++ (smps ++ rest)))) (n + m * m2I i) (hist ++ ent)) =
            ((DEx E V i B hB s cand).iid n).E fun l =>
              Vf E V i B hB (fun s => good (outOf i s s.t)) (bitsVal aν) (bitsVal aε) m
                (step E V i (bitsVal aν) (bitsVal aε) s cand (recs ++ l)) := by
      intro cand hcand n
      -- reading the parts of the seed
      have seed_cand : ∀ tl : Bits,
          candOf E V i (pre ++ (cand ++ tl)) b = cand := by
        intro tl
        unfold candOf
        rw [List.drop_left' hpre, List.take_left' hcand]
      have seed_smp : ∀ (done : Bits) (tl : Bits) (σ : ℕ),
          (σ + 1) * slI E V i ≤ done.length →
          sampleOf E V i (pre ++ (cand ++ (done ++ tl))) b σ =
            (done.drop (σ * slI E V i)).take (slI E V i) := by
        intro done tl σ hσ
        rw [Nat.add_mul, one_mul] at hσ
        unfold sampleOf
        rw [← List.drop_drop, List.drop_left' hpre, ← List.drop_drop, List.drop_left' hcand,
          List.drop_append_of_le_length (by omega), List.take_append_of_le_length]
        rw [List.length_drop]
        omega
      induction n with
      | zero =>
        intro d hd done ent recs hdone hent hrecs hr
        have hd' : d = m2I i := by omega
        rw [Nat.zero_mul, avg_zero_len, Nat.zero_add]
        simp only [List.nil_append]
        show _ = Vf E V i B hB (fun s => good (outOf i s s.t)) (bitsVal aν) (bitsVal aε) m
          (step E V i (bitsVal aν) (bitsVal aε) s cand (recs ++ []))
        rw [List.append_nil]
        have e : ∀ rest : Bits, pre ++ (cand ++ (done ++ rest)) =
            (pre ++ (cand ++ done)) ++ rest := fun rest => by simp only [List.append_assoc]
        simp only [e]
        refine ih (b + 1) (by omega) (pre ++ (cand ++ done)) (hist ++ ent) _ ?_ ?_ ?_
        · rw [List.length_append, List.length_append, hpre, hcand, hdone, hd']
          unfold bsI
          ring
        · rw [List.length_append, hhist, hent, hd']
          ring
        · intro rest tail
          have es : pre ++ (cand ++ done) ++ rest = pre ++ (cand ++ (done ++ rest)) :=
            (e rest).symm
          set x := Preprocessor.input aν aε (pre ++ (cand ++ done) ++ rest) (hist ++ ent ++ tail)
            with hx
          have h1 : stateAt E V i x b = s := by
            rw [hx, es, List.append_assoc hist]
            exact hs (cand ++ (done ++ rest)) (ent ++ tail)
          show step E V i (aνOf i x) (aεOf i x) (stateAt E V i x b)
            (candOf E V i (seedOf x) b) ((List.range (m2I i)).map (recOf E V i x b)) = _
          have hseed : seedOf x = pre ++ (cand ++ (done ++ rest)) := by
            rw [hx, seedOf_input, es]
          rw [h1, hseed, seed_cand]
          rw [hx, aνOf_input i _ _ _ _ haν, aεOf_input i _ _ _ _ haε, ← hx]
          refine congrArg (step E V i (bitsVal aν) (bitsVal aε) s cand) ?_
          refine List.ext_getElem (by simp [hrecs, hd']) fun σ h2 h3 => ?_
          have hσ : σ < d := by omega
          have hσ2 : σ < m2I i := by omega
          rw [List.getElem_map, List.getElem_range]
          have hget := hr σ hσ
          rw [List.getElem?_eq_getElem h3] at hget
          rw [Option.some.inj hget]
          unfold recOf
          have hh : (hist ++ ent ++ tail).getD (b * m2I i + σ) ([], []) = ent.getD σ ([], []) := by
            rw [List.append_assoc,
              List.getD_append_right _ _ _ _ (by omega), hhist, Nat.add_sub_cancel_left,
              List.getD_append _ _ _ _ (by omega)]
          have hen := entry_input aν aε (pre ++ (cand ++ done) ++ rest) (hist ++ ent ++ tail)
            (b * m2I i + σ)
          rw [← hx, hh] at hen
          rw [hen.1, hen.2, hseed, seed_smp done rest σ]
          rw [hdone]
          exact Nat.mul_le_mul_right _ hσ
      | succ n ihn =>
        intro d hd done ent recs hdone hent hrecs hr
        have hdlt : d < m2I i := by omega
        have hsplit : (n + 1) * slI E V i = slI E V i + n * slI E V i := by ring
        rw [hsplit, avg_append, ]
        have hpr : ∀ smp : Bits, smp.length = slI E V i → ∀ (smps rest : Bits),
            (TP E V).prob p aν aε (hatPar E V i.k i.t) B good
              (pre ++ (cand ++ (done ++ (smp ++ smps ++ rest)))) (n + 1 + m * m2I i)
              (hist ++ ent) =
            (runEx E V i B hB (qcoins E V i s cand (chunkOf E V i smp))).E fun A =>
              (TP E V).prob p aν aε (hatPar E V i.k i.t) B good
                (pre ++ (cand ++ ((done ++ smp) ++ (smps ++ rest)))) (n + m * m2I i)
                (hist ++ (ent ++ [(qcoins E V i s cand (chunkOf E V i smp), A)])) := by
          intro smp hsmp smps rest
          have hf : n + 1 + m * m2I i = (n + m * m2I i) + 1 := by ring
          have es : pre ++ (cand ++ (done ++ (smp ++ smps ++ rest))) =
              pre ++ (cand ++ ((done ++ smp) ++ (smps ++ rest))) := by
            simp only [List.append_assoc]
          rw [hf, es]
          set sd := pre ++ (cand ++ ((done ++ smp) ++ (smps ++ rest))) with hsd
          set x := Preprocessor.input aν aε sd (hist ++ ent) with hx
          have hlen : (hist ++ ent).length = b * m2I i + d := by
            rw [List.length_append, hhist, hent]
          have hnext : (TP E V).next p.index x =
              true :: qcoins E V i s cand (chunkOf E V i smp) := by
            rw [hp]
            show nextF E V i x = _
            have hn : nEntries x = b * m2I i + d := by rw [hx, nEntries_input, hlen]
            have hlt : b * m2I i + d < qsI i := by
              have h1 : (b + 1) * m2I i ≤ kbI i * m2I i := Nat.mul_le_mul_right _ (by omega)
              rw [Nat.add_mul, one_mul] at h1
              unfold qsI
              omega
            unfold nextF
            rw [hn, if_pos hlt]
            have hm0 : 0 < m2I i := by omega
            have hdiv : (b * m2I i + d) / m2I i = b := by
              rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm0, Nat.div_eq_of_lt hdlt,
                Nat.zero_add]
            have hmod : (b * m2I i + d) % m2I i = d := by
              rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hdlt]
            unfold queryAt
            rw [hdiv, hmod]
            have h1 : stateAt E V i x b = s := by
              have := hs (cand ++ ((done ++ smp) ++ (smps ++ rest))) ent
              rwa [← hsd, ← hx] at this
            have hseed : seedOf x = sd := by rw [hx, seedOf_input]
            have h2 : sampleOf E V i sd b d = smp := by
              rw [hsd, seed_smp (done ++ smp) (smps ++ rest) d]
              · rw [List.drop_left' hdone, List.take_of_length_le hsmp.le]
              · rw [List.length_append, hdone, hsmp, Nat.add_mul, one_mul]
            rw [h1, hseed, h2, hsd, seed_cand]
          conv_lhs => unfold Preprocessor.prob
          rw [← hx, hnext]
          have key : ∀ l : ℕ, l = i.lam → ∀ g : Bits → ℝ,
              (avgCoins B.tape fun u => ∑ o : B.Outcomes ((hatPar E V i.k i.t).rounds l),
                ‖(B.runAgainst (hatPar E V i.k i.t) l (qcoins E V i s cand (chunkOf E V i smp)) u
                  (B.outcomeList o)).ket‖ ^ 2 *
                  g (pack (B.runAgainst (hatPar E V i.k i.t) l
                    (qcoins E V i s cand (chunkOf E V i smp)) u (B.outcomeList o)).answers)) =
              (runEx E V i B hB (qcoins E V i s cand (chunkOf E V i smp))).E g := by
            rintro l rfl g
            rfl
          refine (key p.lam hl (fun A =>
            (TP E V).prob p aν aε (hatPar E V i.k i.t) B good sd (n + m * m2I i)
              (hist ++ ent ++ [(qcoins E V i s cand (chunkOf E V i smp), A)]))).trans ?_
          simp only [List.append_assoc]
        have hsum : ∀ smp : Bits, smp.length = slI E V i →
            avgCoins (n * slI E V i) (fun smps => avgCoins (m * bsI E V i) fun rest =>
              (TP E V).prob p aν aε (hatPar E V i.k i.t) B good
                (pre ++ (cand ++ (done ++ (smp ++ smps ++ rest)))) (n + 1 + m * m2I i)
                (hist ++ ent)) =
            (runEx E V i B hB (qcoins E V i s cand (chunkOf E V i smp))).E fun A =>
              ((DEx E V i B hB s cand).iid n).E fun l =>
                Vf E V i B hB (fun s => good (outOf i s s.t)) (bitsVal aν) (bitsVal aε) m
                  (step E V i (bitsVal aν) (bitsVal aε) s cand
                    (recs ++ (⟨qcoins E V i s cand (chunkOf E V i smp), A, bernOf E V i smp⟩ :: l))) := by
          intro smp hsmp
          simp only [hpr smp hsmp, ex_avg_comm]
          refine congrArg _ (funext fun A => ?_)
          set r := qcoins E V i s cand (chunkOf E V i smp) with hrq
          have := ihn (d + 1) (by omega) (done ++ smp) (ent ++ [(r, A)])
            (recs ++ [⟨r, A, bernOf E V i smp⟩])
            (by rw [List.length_append, hdone, hsmp, Nat.add_mul, one_mul])
            (by simp [hent]) (by simp [hrecs]) (by
              intro σ hσ
              rcases Nat.lt_succ_iff_lt_or_eq.1 hσ with h | h
              · rw [List.getElem?_append_left (by omega), hr σ h,
                  List.getD_append _ _ _ _ (by omega)]
                have h1 : (σ + 1) * slI E V i ≤ done.length := by
                  rw [hdone]; exact Nat.mul_le_mul_right _ h
                rw [Nat.add_mul, one_mul] at h1
                have h2 : ((done ++ smp).drop (σ * slI E V i)).take (slI E V i) =
                    (done.drop (σ * slI E V i)).take (slI E V i) := by
                  rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length]
                  rw [List.length_drop]
                  omega
                rw [h2]
              · subst h
                rw [List.getElem?_append_right (by omega), hrecs, Nat.sub_self,
                  List.getD_append_right _ _ _ _ (by omega), hent, Nat.sub_self,
                  List.drop_left' hdone, List.take_of_length_le hsmp.le]
                rfl)
          simp only [List.append_assoc, List.singleton_append] at this ⊢
          exact this
        rw [Ex.iid_succ, DEx_E]
        exact avg_congr _ hsum
    -- one block
    have hbs : (m + 1) * bsI E V i =
        vcI V i + (m2I i * slI E V i + m * bsI E V i) := by
      unfold bsI
      ring
    have hqs : (m + 1) * m2I i = m2I i + m * m2I i := by ring
    rw [hbs, avg_append]
    show _ = avgCoins (vcI V i) fun cand =>
      ((DEx E V i B hB s cand).iid (m2I i)).E fun recs =>
        Vf E V i B hB (fun s => good (outOf i s s.t)) (bitsVal aν) (bitsVal aε) m
          (step E V i (bitsVal aν) (bitsVal aε) s cand recs)
    refine avg_congr _ fun cand hcand => ?_
    rw [avg_append, hqs]
    have := inner cand hcand (m2I i) 0 (Nat.zero_add _) [] [] [] (by simp) rfl rfl
      (fun σ h => absurd h (Nat.not_lt_zero _))
    simpa only [List.nil_append, List.append_nil] using this

include hp hk hl haν haε hB in
lemma outputProb_eq :
    (TP E V).outputProb E V p aν aε B good =
      Vf E V i B hB (fun s => good (outOf i s s.t)) (bitsVal aν) (bitsVal aε) (kbI i)
        (init i) := by
  have ht : p.t = i.t := by rw [← hp]; rfl
  unfold Preprocessor.outputProb
  rw [hp, hk, ht]
  show avgCoins (seedI E V i) (fun seed =>
    (TP E V).prob p aν aε (hatPar E V i.k i.t) B good seed (qsI i) []) = _
  unfold seedI qsI
  have := avg_prob E V i B hB p hp hk hl aν aε haν haε good (kbI i) 0 (Nat.zero_add _) [] []
    (init i) (by simp) (by simp) (fun _ _ => rfl)
  simpa only [List.nil_append] using this

end Process

/-! ## The invariant of well-formedness -/

structure WF (i : PreIndex) (s : St) : Prop where
  mask : s.mask.length = i.k
  ne : kpm i s + 1 = (keptS i.k s.mask).length
  t : s.t ≤ i.t
  t1 : 1 ≤ i.t → 1 ≤ s.t
  Rlen : s.R.length = i.k
  R : ∀ j < i.k, s.mask.getD j false = false → (s.R.getD j []).length = vcI V i

lemma kpm_eq (i : PreIndex) (s : St) : kpm i s = (keptS i.k s.mask).length - 1 := by
  unfold kpm
  rw [List.countP_eq_length_filter, ← tail_keptS, List.length_tail]

lemma keptS_new (i : PreIndex) (s : St) :
    keptS i.k (newMask i s) = (keptS i.k s.mask).tail := by
  rw [tail_keptS]
  unfold keptS
  exact List.filter_congr fun j hj => newMask_getD i s j (List.mem_range.1 hj)

lemma init_wf (i : PreIndex) (hk : 1 ≤ i.k) :
    WF V i (init i) ∧ (keptS i.k (init i).mask).length = i.k := by
  have h : keptS i.k (init i).mask = List.range i.k := by
    unfold keptS
    rw [List.filter_eq_self]
    intro j hj
    simp [init, List.mem_range.1 hj]
  have hl : (keptS i.k (init i).mask).length = i.k := by rw [h, List.length_range]
  refine ⟨⟨by simp [init], ?_, le_rfl, fun h => h, by simp [init], ?_⟩, hl⟩
  · rw [kpm_eq, hl]; omega
  · intro j hj h
    simp [init, hj] at h

/-- Removing the first kept coordinate keeps the invariant. -/
lemma wf_new (i : PreIndex) (s : St) (h : WF V i s) (hk : 1 ≤ kpm i s) (cand : Bits)
    (hc : cand.length = vcI V i) (t c : ℕ) (ht : t ≤ i.t) (ht1 : 1 ≤ i.t → 1 ≤ t) :
    WF V i ⟨newMask i s, t, c, newR i s cand⟩ ∧
      (keptS i.k (newMask i s)).length = kpm i s := by
  have hl : (keptS i.k (newMask i s)).length = kpm i s := by
    rw [keptS_new, List.length_tail, kpm_eq]
  refine ⟨⟨by simp [newMask], ?_, ht, ht1, by simp [newR], ?_⟩, hl⟩
  · show kpm i ⟨newMask i s, t, c, newR i s cand⟩ + 1 = (keptS i.k (newMask i s)).length
    rw [kpm_eq]
    show (keptS i.k (newMask i s)).length - 1 + 1 = _
    omega
  · intro j hj hm
    change (newMask i s).getD j false = false at hm
    rw [newMask_getD i s j hj] at hm
    show ((newR i s cand).getD j []).length = _
    rw [newR_getD i s cand j hj]
    split
    · exact hc
    · rename_i hf
      refine h.R j hj ?_
      cases hh : s.mask.getD j false
      · rfl
      · unfold inTail at hm
        unfold isFirst at hf
        rw [hh] at hm hf
        simp only [Bool.true_and, Bool.not_eq_true'] at hm hf
        exact absurd hm hf

lemma wf_c (i : PreIndex) (s : St) (h : WF V i s) (c : ℕ) : WF V i ⟨s.mask, s.t, c, s.R⟩ :=
  ⟨h.mask, h.ne, h.t, h.t1, h.Rlen, h.R⟩

lemma wf_step (i : PreIndex) (aν aε : ℕ) (s : St) (h : WF V i s) (cand : Bits)
    (hc : cand.length = vcI V i) (recs : List Rec) :
    WF V i (step E V i aν aε s cand recs) := by
  unfold step
  split
  · exact h
  rename_i hfr
  have hk : 1 ≤ kpm i s := by
    unfold frozen at hfr
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hfr
    omega
  split
  · exact (wf_new V i s h hk cand hc _ _ h.t h.t1).1
  split
  · rename_i h2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
    have h3 := h2.1
    exact (wf_new V i s h hk cand hc _ _ ((Nat.sub_le _ _).trans h.t) (fun _ => by omega)).1
  · exact wf_c V i s h _

lemma wf_output (i : PreIndex) (p : PreParams) (hk : p.k = i.k) (ht : p.t = i.t)
    (hl : p.lam = i.lam) (s : St) (h : WF V i s) : (outOf i s s.t).IsWellFormed V p := by
  have h1 := h.ne
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show 1 ≤ (keptS i.k s.mask).length
    omega
  · show (keptS i.k s.mask).length ≤ p.k
    rw [hk]
    exact (List.length_filter_le _ _).trans (by simp)
  · exact List.pairwise_lt_range.filter _
  · intro j hj
    rw [hk]
    exact ((mem_keptS _ _ _).1 hj).1
  · show s.t ≤ p.t
    rw [ht]
    exact h.t
  · intro h'
    exact h.t1 (ht ▸ h')
  · intro j hj hn
    rw [hk] at hj
    change j ∉ keptS i.k s.mask at hn
    show (s.R.getD j []).length = V.coins p.lam
    rw [hl]
    have e : vcI V i = V.coins i.lam := by unfold vcI; rfl
    rw [← e]
    refine h.R j hj ?_
    cases hh : s.mask.getD j false
    · rfl
    · exact absurd ((mem_keptS _ _ _).2 ⟨hj, hh⟩) hn

section Analysis

variable (i : PreIndex) (B : Strategy) (hB : B.Valid)

lemma Vf_one (good : St → Prop) (aν aε : ℕ) (hg : ∀ s, WF V i s → good s) (n : ℕ) :
    ∀ s, WF V i s → Vf E V i B hB good aν aε n s = 1 := by
  induction n with
  | zero =>
    intro s hs
    unfold Vf
    rw [if_pos (hg s hs)]
  | succ n ih =>
    intro s hs
    show avgCoins (vcI V i) (fun cand =>
      ((DEx E V i B hB s cand).iid (m2I i)).E fun recs =>
        Vf E V i B hB good aν aε n (step E V i aν aε s cand recs)) = 1
    refine Eq.trans (avg_congr _ fun cand hc => ?_) (avg_const (vcI V i) 1)
    refine Eq.trans (Ex.iid_congr _ _ _ (fun _ => 1) fun recs _ => ?_) (Ex.const _ 1)
    exact ih _ (wf_step E V i aν aε s hs cand hc recs)

lemma Vf_nonneg (good : St → Prop) (aν aε : ℕ) (n : ℕ) :
    ∀ s, 0 ≤ Vf E V i B hB good aν aε n s := by
  induction n with
  | zero =>
    intro s
    unfold Vf
    split <;> norm_num
  | succ n ih =>
    intro s
    show 0 ≤ avgCoins (vcI V i) (fun cand =>
      ((DEx E V i B hB s cand).iid (m2I i)).E fun recs =>
        Vf E V i B hB good aν aε n (step E V i aν aε s cand recs))
    rw [← unif_E]
    refine (unif (vcI V i)).nonneg _ fun cand => ?_
    exact Ex.nonneg _ _ fun recs => ih _

lemma Vf_frozen (good : St → Prop) (aν aε : ℕ) (s : St) (hf : frozen i s = true) (hg : good s)
    (n : ℕ) : Vf E V i B hB good aν aε n s = 1 := by
  induction n with
  | zero =>
    unfold Vf
    rw [if_pos hg]
  | succ n ih =>
    show avgCoins (vcI V i) (fun cand =>
      ((DEx E V i B hB s cand).iid (m2I i)).E fun recs =>
        Vf E V i B hB good aν aε n (step E V i aν aε s cand recs)) = 1
    refine Eq.trans (avg_congr _ fun cand _ => ?_) (avg_const (vcI V i) 1)
    refine Eq.trans (Ex.iid_congr _ _ _ (fun _ => 1) fun recs _ => ?_) (Ex.const _ 1)
    have : step E V i aν aε s cand recs = s := by
      unfold step
      rw [if_pos hf]
    rw [this, ih]

/-! ## Marginals of one sample -/

lemma real_marginal (s : St) (cand : Bits) (thr : ℕ) :
    (DEx E V i B hB s cand).E (fun x => if realB E V i s thr x then 1 else 0) =
      prC E V i B hB s cand thr := by
  rw [DEx_E]
  unfold slI prC
  rw [avg_append]
  refine avg_congr _ fun chunk hc => ?_
  have e : ∀ bern : Bits, chunkOf E V i (chunk ++ bern) = chunk := fun bern => by
    unfold chunkOf
    rw [List.take_left' hc]
  simp only [e]
  refine Eq.trans (avg_congr _ fun bern _ => ?_) (avg_const (i.k * prI i) _)
  refine congrArg _ (funext fun A => ?_)
  unfold realB cntA
  simp only [decide_eq_true_eq, Nat.cast_le]

lemma ref_marginal (s : St) (cand : Bits) (a thr : ℕ) :
    (DEx E V i B hB s cand).E (fun x => if refB i s a thr x then 1 else 0) =
      binomTail (kpm i s) thr ((min a (2 ^ prI i) : ℕ) / 2 ^ prI i) := by
  rw [DEx_E]
  unfold slI
  rw [avg_append]
  have hb := avg_binom (prI i) a (inTail s.mask) i.k (thr : ℤ)
  refine Eq.trans (avg_congr _ fun chunk hc => ?_)
    ((avg_const (i.k * wI E V i) _).trans hb)
  refine avg_congr _ fun bern _ => ?_
  have e : bernOf E V i (chunk ++ bern) = bern := by
    unfold bernOf
    rw [List.drop_left' hc]
  rw [e]
  have e2 : ∀ A : Bits, (if refB i s a thr
        ⟨qcoins E V i s cand (chunkOf E V i (chunk ++ bern)), A, bern⟩ then (1 : ℝ) else 0) =
      if (thr : ℤ) ≤ (((List.range i.k).countP fun j => inTail s.mask j &&
        decide (bitsVal (coordCoins (prI i) j bern) < a) : ℕ) : ℤ) then 1 else 0 := by
    intro A
    unfold refB
    simp only [decide_eq_true_eq, Nat.cast_le]
  simp only [e2]
  exact Ex.const _ _

/-! ## Accuracy of the estimates -/

variable (aν aε : ℕ)

/-- Both estimates at threshold `thr` are within `d` of their means. -/
def Close (s : St) (cand : Bits) (d : ℝ) (thr : ℕ) (recs : List Rec) : Prop :=
  |(recs.countP (realB E V i s thr) : ℝ) - m2I i * prC E V i B hB s cand thr| ≤ m2I i * d ∧
    |(recs.countP (refB i s aε thr) : ℝ) -
      m2I i * binomTail (kpm i s) thr ((min aε (2 ^ prI i) : ℕ) / 2 ^ prI i)| ≤ m2I i * d

def Acc (s : St) (cand : Bits) (d : ℝ) (recs : List Rec) : Prop :=
  Close E V i B hB aε s cand d s.t recs ∧ Close E V i B hB aε s cand d (s.t - 1) recs

open Classical in
lemma prob_not_acc (s : St) (cand : Bits) (d : ℝ) (d0 : 0 ≤ d) (d1 : d ≤ 1) :
    ((DEx E V i B hB s cand).iid (m2I i)).E
        (fun recs => if Acc E V i B hB aε s cand d recs then 0 else 1) ≤
      8 * Real.exp (-(m2I i * d ^ 2 / 4)) := by
  set D := DEx E V i B hB s cand with hD
  set M := m2I i with hM
  set X : (Rec → Bool) → List Rec → ℝ := fun f l =>
    if (M : ℝ) * d < |(l.countP f : ℝ) - M * D.E (fun b => if f b then (1 : ℝ) else 0)|
      then 1 else 0 with hX
  have hX0 : ∀ f l, 0 ≤ X f l := fun f l => by
    simp only [hX]; split <;> norm_num
  have hle : ∀ recs : List Rec, (if Acc E V i B hB aε s cand d recs then (0 : ℝ) else 1) ≤
      X (realB E V i s s.t) recs + X (refB i s aε s.t) recs +
        (X (realB E V i s (s.t - 1)) recs + X (refB i s aε (s.t - 1)) recs) := by
    intro recs
    have n1 := hX0 (realB E V i s s.t) recs
    have n2 := hX0 (refB i s aε s.t) recs
    have n3 := hX0 (realB E V i s (s.t - 1)) recs
    have n4 := hX0 (refB i s aε (s.t - 1)) recs
    split
    · linarith
    rename_i h
    have one : ∀ (f : Rec → Bool) (v : ℝ), D.E (fun b => if f b then (1 : ℝ) else 0) = v →
        ¬ |(recs.countP f : ℝ) - M * v| ≤ M * d → X f recs = 1 := by
      intro f v hv hn
      simp only [hX, hv]
      rw [if_pos (not_le.1 hn)]
    unfold Acc Close at h
    rw [not_and_or, not_and_or, not_and_or] at h
    rcases h with (h | h) | (h | h)
    · have := one _ _ (real_marginal E V i B hB s cand s.t) h
      linarith
    · have := one _ _ (ref_marginal E V i B hB s cand aε s.t) h
      linarith
    · have := one _ _ (real_marginal E V i B hB s cand (s.t - 1)) h
      linarith
    · have := one _ _ (ref_marginal E V i B hB s cand aε (s.t - 1)) h
      linarith
  refine (D.iid M).mono _ _ hle |>.trans ?_
  rw [(D.iid M).add, (D.iid M).add, (D.iid M).add]
  have c1 : (D.iid M).E (X (realB E V i s s.t)) ≤ _ := Ex.chernoff D (realB E V i s s.t) M d d0 d1
  have c2 : (D.iid M).E (X (refB i s aε s.t)) ≤ _ := Ex.chernoff D (refB i s aε s.t) M d d0 d1
  have c3 : (D.iid M).E (X (realB E V i s (s.t - 1))) ≤ _ :=
    Ex.chernoff D (realB E V i s (s.t - 1)) M d d0 d1
  have c4 : (D.iid M).E (X (refB i s aε (s.t - 1))) ≤ _ :=
    Ex.chernoff D (refB i s aε (s.t - 1)) M d d0 d1
  linarith

/-! ## The test -/

variable (γ ν ε : ℝ)

structure Params : Prop where
  γ0 : 0 < γ
  γ1 : γ ≤ 1
  γν : γ * (10 * i.k) = ν
  ε0 : 0 ≤ ε
  ε1 : ε ≤ 1
  m2 : m2I i = i.k * 2 ^ prI i * m0I i
  m0 : 0 < m0I i
  kk : 1 ≤ i.k
  kP : (i.k : ℝ) / 2 ^ prI i ≤ γ / 8
  aν : |ν - (aν : ℝ) / 2 ^ prI i| ≤ 1 / 2 ^ prI i
  aε : |ε - (aε : ℝ) / 2 ^ prI i| ≤ 1 / 2 ^ prI i

variable (hP : Params i aν aε γ ν ε)

include hP in
lemma ref_close (kk : ℕ) (hkk : kk ≤ i.k) (thr : ℤ) :
    |binomTail kk thr ((min aε (2 ^ prI i) : ℕ) / 2 ^ prI i) - binomTail kk thr ε| ≤ γ / 8 := by
  set P := prI i with hPd
  set x : ℝ := (min aε (2 ^ P) : ℕ) / 2 ^ P with hx
  have h2 : (0 : ℝ) < 2 ^ P := by positivity
  have x0 : 0 ≤ x := by positivity
  have x1 : x ≤ 1 := by
    rw [hx, div_le_one h2]
    exact_mod_cast min_le_right _ _
  have hxe : |x - ε| ≤ 1 / 2 ^ P := by
    have h := hP.aε
    rw [← hPd, abs_le] at h
    rw [abs_le]
    rcases le_total aε (2 ^ P) with c | c
    · rw [hx, min_eq_left c]
      constructor <;> linarith [h.1, h.2]
    · have e : x = 1 := by
        rw [hx, min_eq_right c]
        push_cast
        exact div_self h2.ne'
      have : (1 : ℝ) ≤ aε / 2 ^ P := by
        rw [le_div_iff₀ h2, one_mul]
        exact_mod_cast c
      have := hP.ε1
      have h0 : (0 : ℝ) ≤ 1 / 2 ^ P := by positivity
      rw [e]
      constructor <;> linarith [h.1, h.2]
  refine (binomTail_lip kk thr x ε x0 x1 hP.ε0 hP.ε1).trans ?_
  calc (kk : ℝ) * |x - ε| ≤ (i.k : ℝ) * (1 / 2 ^ P) :=
        mul_le_mul (by exact_mod_cast hkk) hxe (abs_nonneg _) (by positivity)
    _ = (i.k : ℝ) / 2 ^ P := by ring
    _ ≤ γ / 8 := hP.kP

include hP in
/-- What the test says when the estimates are accurate. -/
lemma fire_spec (s : St) (cand : Bits) (hkp : kpm i s + 1 ≤ i.k) (thr : ℕ) (recs : List Rec)
    (hc : Close E V i B hB aε s cand (γ / 8) thr recs) :
    (fire E V i aν aε s thr recs = true →
        binomTail (kpm i s) thr ε + (10 * (kpm i s : ℝ) - 1) * γ ≤ prC E V i B hB s cand thr) ∧
      (binomTail (kpm i s) thr ε + (10 * (kpm i s : ℝ) + 1) * γ < prC E V i B hB s cand thr →
        fire E V i aν aε s thr recs = true) := by
  set P := prI i with hPd
  set m := kpm i s with hm
  set k := i.k with hkd
  set a : ℝ := (recs.countP (realB E V i s thr) : ℝ) with ha
  set b : ℝ := (recs.countP (refB i s aε thr) : ℝ) with hb
  set p := prC E V i B hB s cand thr with hp
  set q := binomTail m thr ε with hq
  set q' := binomTail m thr ((min aε (2 ^ prI i) : ℕ) / 2 ^ prI i) with hq'
  have hk0 : (0 : ℝ) < k := by
    have : 1 ≤ k := hP.kk
    exact_mod_cast this
  have h2 : (0 : ℝ) < 2 ^ P := by positivity
  set M : ℝ := (m2I i : ℝ) with hM
  have hM2 : M = k * 2 ^ P * (m0I i : ℝ) := by
    rw [hM, hP.m2]
    push_cast
    rfl
  have hM0 : 0 < M := by
    rw [hM2]
    have : (0 : ℝ) < (m0I i : ℝ) := by exact_mod_cast hP.m0
    positivity
  set an : ℝ := (aν : ℝ) / 2 ^ P with han
  have hmk : (m : ℝ) + 1 ≤ k := by exact_mod_cast hkp
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hfire : fire E V i aν aε s thr recs = true ↔ b / M + m * an / k ≤ a / M := by
    unfold fire
    rw [decide_eq_true_eq, ← hm]
    have e : ((recs.countP (refB i s aε thr) + m * m0I i * aν : ℕ) : ℝ) = b + M * (m * an / k) := by
      rw [hM2, han, hb]
      push_cast
      field_simp
    rw [← Nat.cast_le (α := ℝ), e, ← ha]
    have e1 : b / M + m * an / k = (b + M * (m * an / k)) / M := by
      field_simp
    rw [e1, div_le_div_iff_of_pos_right hM0]
  have h1 : |a / M - p| ≤ γ / 8 := by
    have := hc.1
    rw [← ha, ← hp, ← hM] at this
    have e : a / M - p = (a - M * p) / M := by field_simp
    rw [e, abs_div, abs_of_pos hM0, div_le_iff₀ hM0]
    linarith
  have h3 : |b / M - q'| ≤ γ / 8 := by
    have := hc.2
    rw [← hb, ← hm, ← hq', ← hM] at this
    have e : b / M - q' = (b - M * q') / M := by field_simp
    rw [e, abs_div, abs_of_pos hM0, div_le_iff₀ hM0]
    linarith
  have h4 : |q' - q| ≤ γ / 8 := ref_close i aν aε γ ν ε hP m (by omega) thr
  have h5 : |m * an / k - 10 * m * γ| ≤ γ / 8 := by
    have e : 10 * (m : ℝ) * γ = m * ν / k := by
      rw [← hP.γν, ← hkd]
      field_simp
    have e2 : m * an / k - m * ν / k = (m / k) * (an - ν) := by ring
    rw [e, e2, abs_mul, abs_of_nonneg (by positivity)]
    have hr : (m : ℝ) / k ≤ 1 := by
      rw [div_le_one hk0]; linarith
    have hv : |an - ν| ≤ 1 / 2 ^ P := by
      rw [abs_sub_comm]
      exact hP.aν
    have hk1 : (1 : ℝ) / 2 ^ P ≤ k / 2 ^ P := by
      have : (1 : ℝ) ≤ k := by linarith
      gcongr
    calc (m : ℝ) / k * |an - ν| ≤ 1 * (1 / 2 ^ P) :=
          mul_le_mul hr hv (abs_nonneg _) zero_le_one
      _ ≤ γ / 8 := by rw [one_mul]; exact hk1.trans hP.kP
  rw [abs_le] at h1 h3 h4 h5
  have hγ := hP.γ0
  constructor
  · intro h
    rw [hfire] at h
    nlinarith [h1.1, h1.2, h3.1, h3.2, h4.1, h4.2, h5.1, h5.2]
  · intro h
    rw [hfire]
    nlinarith [h1.1, h1.2, h3.1, h3.2, h4.1, h4.2, h5.1, h5.2]

/-! ## The induction -/

/-- The invariant on the success probability. -/
def Inv (s : St) : Prop :=
  binomTail (keptS i.k s.mask).length s.t ε +
      (10 * ((keptS i.k s.mask).length : ℝ) - 1) * γ ≤ prS E V i B hB s s.t

/-- The two conditional tails at the candidate `cand`. -/
def GoodC (s : St) (cand : Bits) : Prop :=
  prC E V i B hB s cand s.t ≤ binomTail (kpm i s) s.t ε + (10 * (kpm i s : ℝ) + 1) * γ ∧
    prC E V i B hB s cand ((s.t : ℤ) - 1) ≤
      binomTail (kpm i s) ((s.t : ℤ) - 1) ε + (10 * (kpm i s : ℝ) + 1) * γ

open Classical in
noncomputable def fracG (s : St) : ℝ :=
  avgCoins (vcI V i) fun cand => if GoodC E V i B hB γ ε s cand then 1 else 0

def TailOK (s : St) : Prop := 1 - γ ≤ fracG E V i B hB γ ε s

/-- The final state is good. -/
def Good (s : St) : Prop :=
  Inv E V i B hB γ ε s ∧ ((keptS i.k s.mask).length = 1 ∨ TailOK E V i B hB γ ε s)

lemma prC_le_one (s : St) (cand : Bits) (thr : ℤ) : prC E V i B hB s cand thr ≤ 1 := by
  unfold prC
  rw [← unif_E]
  refine Ex.le_one (unif _) _ fun chunk => ?_
  exact Ex.le_one _ _ fun A => by split <;> norm_num

include hP in
lemma low_tail (s : St) (cand : Bits) (thr : ℤ) (h : thr ≤ 0) :
    prC E V i B hB s cand thr ≤
      binomTail (kpm i s) thr ε + (10 * (kpm i s : ℝ) + 1) * γ := by
  rw [binomTail_nonpos _ _ h]
  have h1 := prC_le_one E V i B hB s cand thr
  have h2 : (0 : ℝ) ≤ (10 * (kpm i s : ℝ) + 1) * γ :=
    mul_nonneg (by positivity) hP.γ0.le
  linarith

variable (δ : ℝ)
  (hδ : ∀ (s : St) (cand : Bits), 8 * Real.exp (-(m2I i * (γ / 8) ^ 2 / 4)) ≤ δ)

include hP hδ in
lemma main_induction (n : ℕ) : ∀ s : St, WF V i s → Inv E V i B hB γ ε s → 1 ≤ kpm i s →
    s.c < m1I i → (kpm i s - 1) * m1I i + (m1I i - s.c) ≤ n →
    ∀ [Decidable (TailOK E V i B hB γ ε s)],
    1 - n * δ - (((kpm i s : ℝ) - 1) * (1 - γ) ^ m1I i +
        (if TailOK E V i B hB γ ε s then 0 else (1 - γ) ^ (m1I i - s.c))) ≤
      Vf E V i B hB (Good E V i B hB γ ε) aν aε n s := by
  classical
  induction n with
  | zero =>
    intro s _ _ _ hc hn _
    omega
  | succ n ih =>
    intro s hs hInv hkp hc hn _
    set M1 := m1I i with hM1
    set η : ℝ := (1 - γ) ^ M1 with hη
    set m := kpm i s with hm
    have h1γ : (0 : ℝ) ≤ 1 - γ := by linarith [hP.γ1]
    have hη0 : 0 ≤ η := pow_nonneg h1γ _
    have hδ0 : 0 ≤ δ := le_trans (by positivity) (hδ s [])
    have hmr : (1 : ℝ) ≤ m := by exact_mod_cast hkp
    set r : ℝ := (1 - γ) ^ (M1 - s.c - 1) with hr
    have hr0 : 0 ≤ r := pow_nonneg h1γ _
    set X : Bits → ℝ := fun cand => ((m : ℝ) - 1) * η +
      (if TailOK E V i B hB γ ε s then 0 else if GoodC E V i B hB γ ε s cand then r else 0)
      with hX
    have hX0 : ∀ cand, 0 ≤ X cand := by
      intro cand
      simp only [hX]
      refine add_nonneg (mul_nonneg (by linarith) hη0) ?_
      split
      · exact le_rfl
      split
      · exact hr0
      · exact le_rfl
    have hXge : ∀ cand, ((m : ℝ) - 1) * η ≤ X cand := by
      intro cand
      simp only [hX]
      refine le_add_of_nonneg_right ?_
      split
      · exact le_rfl
      split
      · exact hr0
      · exact le_rfl
    have hkk : m + 1 ≤ i.k := by
      rw [hm, hs.ne]
      exact (List.length_filter_le _ _).trans (by simp)
    -- for accurate estimates
    have key : ∀ cand : Bits, cand.length = vcI V i → ∀ recs : List Rec,
        Acc E V i B hB aε s cand (γ / 8) recs →
        1 - n * δ - X cand ≤
          Vf E V i B hB (Good E V i B hB γ ε) aν aε n (step E V i aν aε s cand recs) := by
      intro cand hcand recs hacc
      have hnfr : frozen i s = false := by
        unfold frozen
        rw [Bool.or_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not, ← hm, ← hM1]
        omega
      have f1 := fire_spec E V i B hB aν aε γ ν ε hP s cand hkk s.t recs hacc.1
      have f2 := fire_spec E V i B hB aν aε γ ν ε hP s cand hkk (s.t - 1) recs hacc.2
      -- after removing the first coordinate
      have removed : ∀ thr : ℕ, thr ≤ i.t → (1 ≤ i.t → 1 ≤ thr) →
          fire E V i aν aε s thr recs = true →
          Close E V i B hB aε s cand (γ / 8) thr recs →
          1 - n * δ - X cand ≤ Vf E V i B hB (Good E V i B hB γ ε) aν aε n
            ⟨newMask i s, thr, 0, newR i s cand⟩ := by
        intro thr ht ht1 hfire hcl
        set s' : St := ⟨newMask i s, thr, 0, newR i s cand⟩ with hs'
        have w := wf_new V i s hs hkp cand hcand thr 0 ht ht1
        have hlen : (keptS i.k s'.mask).length = m := w.2
        have hInv' : Inv E V i B hB γ ε s' := by
          unfold Inv
          rw [hlen]
          have e : prS E V i B hB s' s'.t = prC E V i B hB s cand thr :=
            prS_new E V i B hB s cand thr 0 thr
          rw [e]
          have h := (fire_spec E V i B hB aν aε γ ν ε hP s cand hkk thr recs hcl).1 hfire
          exact h
        have hkp' : kpm i s' = m - 1 := by rw [kpm_eq, hlen]
        have hn0 : (0 : ℝ) ≤ n * δ := mul_nonneg (Nat.cast_nonneg _) hδ0
        rcases eq_or_lt_of_le hkp with h1 | h2
        · have hfr : frozen i s' = true := by
            unfold frozen
            rw [hkp', ← h1]
            simp
          rw [Vf_frozen E V i B hB _ aν aε s' hfr ⟨hInv', Or.inl (by rw [hlen, ← h1])⟩]
          linarith [hX0 cand]
        · have hn' : (kpm i s' - 1) * M1 + (M1 - s'.c) ≤ n := by
            show (kpm i s' - 1) * M1 + (M1 - 0) ≤ n
            rw [hkp', Nat.sub_zero]
            have e : (m - 1 - 1) * M1 + M1 = (m - 1) * M1 := by
              have : m - 1 = (m - 1 - 1) + 1 := by omega
              conv_rhs => rw [this, Nat.add_mul, one_mul]
            rw [e]
            omega
          have h := ih s' w.1 hInv' (by omega) (by show 0 < M1; omega) hn'
          refine le_trans ?_ h
          have e : ((kpm i s' : ℝ) - 1) * η = ((m : ℝ) - 1) * η - η := by
            rw [hkp', Nat.cast_sub hkp]
            push_cast
            ring
          have ht' : (if TailOK E V i B hB γ ε s' then (0 : ℝ) else (1 - γ) ^ (M1 - s'.c)) ≤ η := by
            split
            · exact hη0
            · exact le_rfl
          have := hXge cand
          linarith
      unfold step
      rw [hnfr, if_neg Bool.false_ne_true]
      split
      · rename_i h
        exact removed s.t hs.t hs.t1 h hacc.1
      rename_i hf1
      split
      · rename_i h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        have h2 := h.1
        exact removed (s.t - 1) ((Nat.sub_le _ _).trans hs.t) (fun _ => by omega) h.2 hacc.2
      rename_i hf2
      -- no test fired: the candidate has small tails
      have hG : GoodC E V i B hB γ ε s cand := by
        constructor
        · exact le_of_not_gt fun h => hf1 (f1.2 h)
        · by_cases ht : 2 ≤ s.t
          · have e : ((s.t - 1 : ℕ) : ℤ) = (s.t : ℤ) - 1 := by omega
            rw [← e]
            refine le_of_not_gt fun h => hf2 ?_
            rw [Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨ht, f2.2 h⟩
          · exact low_tail E V i B hB aν aε γ ν ε hP s cand _ (by omega)
      set s' : St := ⟨s.mask, s.t, s.c + 1, s.R⟩ with hs'
      have hInv' : Inv E V i B hB γ ε s' := hInv
      have hT : TailOK E V i B hB γ ε s' ↔ TailOK E V i B hB γ ε s := Iff.rfl
      have hn0 : (0 : ℝ) ≤ n * δ := mul_nonneg (Nat.cast_nonneg _) hδ0
      by_cases hc' : s.c + 1 < M1
      · have h := ih s' (wf_c V i s hs _) hInv' hkp hc' (by
          show (m - 1) * M1 + (M1 - (s.c + 1)) ≤ n
          omega)
        refine le_trans ?_ h
        have e : (if TailOK E V i B hB γ ε s' then (0 : ℝ) else (1 - γ) ^ (M1 - s'.c)) =
            if TailOK E V i B hB γ ε s then 0 else if GoodC E V i B hB γ ε s cand then r else 0 := by
          refine if_congr hT rfl ?_
          rw [if_pos hG, hr, Nat.sub_sub]
        have e2 : kpm i s' = m := rfl
        rw [e, e2]
      · have hcM : M1 - s.c - 1 = 0 := by omega
        have hfr : frozen i s' = true := by
          unfold frozen
          rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]
          right
          show M1 ≤ s.c + 1
          omega
        by_cases hTs : TailOK E V i B hB γ ε s
        · rw [Vf_frozen E V i B hB _ aν aε s' hfr ⟨hInv', Or.inr hTs⟩]
          linarith [hX0 cand]
        · have : 1 ≤ X cand := by
            have h0 : 0 ≤ ((m : ℝ) - 1) * η := mul_nonneg (by linarith) hη0
            simp only [hX, if_neg hTs, if_pos hG, hr, hcM, pow_zero]
            linarith
          have := Vf_nonneg E V i B hB (Good E V i B hB γ ε) aν aε n s'
          linarith
    -- integrate over the samples
    have mid : ∀ cand : Bits, cand.length = vcI V i →
        1 - n * δ - δ - X cand ≤ ((DEx E V i B hB s cand).iid (m2I i)).E fun recs =>
          Vf E V i B hB (Good E V i B hB γ ε) aν aε n (step E V i aν aε s cand recs) := by
      intro cand hcand
      set D := (DEx E V i B hB s cand).iid (m2I i) with hD
      have hpt : ∀ recs : List Rec,
          (1 - n * δ - X cand) +
              (-1) * (if Acc E V i B hB aε s cand (γ / 8) recs then (0 : ℝ) else 1) ≤
            Vf E V i B hB (Good E V i B hB γ ε) aν aε n (step E V i aν aε s cand recs) := by
        intro recs
        split
        · rename_i h
          have := key cand hcand recs h
          linarith
        · have := Vf_nonneg E V i B hB (Good E V i B hB γ ε) aν aε n
            (step E V i aν aε s cand recs)
          have := hX0 cand
          have : (0 : ℝ) ≤ n * δ := mul_nonneg (Nat.cast_nonneg _) hδ0
          linarith
      refine le_trans ?_ (D.mono _ _ hpt)
      rw [D.add, D.smul, D.const]
      have h := prob_not_acc E V i B hB aε s cand (γ / 8) (by linarith [hP.γ0])
        (by linarith [hP.γ1])
      have := h.trans (hδ s cand)
      rw [← hD] at this
      linarith
    show _ ≤ avgCoins (vcI V i) (fun cand =>
      ((DEx E V i B hB s cand).iid (m2I i)).E fun recs =>
        Vf E V i B hB (Good E V i B hB γ ε) aν aε n (step E V i aν aε s cand recs))
    refine le_trans ?_ (avg_mono _ mid)
    -- average over the candidate
    set D := unif (vcI V i) with hD
    show _ ≤ D.E (fun cand => 1 - n * δ - δ - X cand)
    have e : (fun cand => 1 - n * δ - δ - X cand) =
        fun cand => (1 - n * δ - δ) + (-1) * X cand := by
      funext cand; ring
    rw [e, D.add, D.smul, D.const]
    have hXavg : D.E X ≤ ((m : ℝ) - 1) * η +
        (if TailOK E V i B hB γ ε s then 0 else (1 - γ) ^ (M1 - s.c)) := by
      by_cases hTs : TailOK E V i B hB γ ε s
      · have e : X = fun _ => ((m : ℝ) - 1) * η := by
          funext cand
          simp only [hX, if_pos hTs, add_zero]
        rw [e, D.const, if_pos hTs, add_zero]
      · have e : X = fun cand => ((m : ℝ) - 1) * η +
            r * (if GoodC E V i B hB γ ε s cand then 1 else 0) := by
          funext cand
          simp only [hX, if_neg hTs, mul_ite, mul_one, mul_zero]
        rw [e, D.add, D.const, D.smul, if_neg hTs]
        have hg : D.E (fun cand => if GoodC E V i B hB γ ε s cand then (1 : ℝ) else 0) ≤ 1 - γ := by
          unfold TailOK fracG at hTs
          exact (not_le.1 hTs).le
        have hpw : (1 - γ) ^ (M1 - s.c) = r * (1 - γ) := by
          rw [hr, ← pow_succ]
          congr 1
          omega
        rw [hpw]
        have := mul_le_mul_of_nonneg_left hg hr0
        linarith
    have hif : (if TailOK E V i B hB γ ε s then (0 : ℝ) else (1 - γ) ^ (M1 - s.c)) =
        @ite ℝ (TailOK E V i B hB γ ε s) (Classical.propDecidable _) 0 ((1 - γ) ^ (M1 - s.c)) := by
      congr
    push_cast
    linarith

end Analysis

/-! ## Assembly -/

lemma Vf_congr (i : PreIndex) (B : Strategy) (hB : B.Valid) (aν aε : ℕ) (g g' : St → Prop)
    (h : ∀ s, WF V i s → (g s ↔ g' s)) (n : ℕ) :
    ∀ s, WF V i s → Vf E V i B hB g aν aε n s = Vf E V i B hB g' aν aε n s := by
  classical
  induction n with
  | zero =>
    intro s hs
    unfold Vf
    exact if_congr (h s hs) rfl rfl
  | succ n ih =>
    intro s hs
    show avgCoins (vcI V i) (fun cand =>
        ((DEx E V i B hB s cand).iid (m2I i)).E fun recs =>
          Vf E V i B hB g aν aε n (step E V i aν aε s cand recs)) =
      avgCoins (vcI V i) (fun cand =>
        ((DEx E V i B hB s cand).iid (m2I i)).E fun recs =>
          Vf E V i B hB g' aν aε n (step E V i aν aε s cand recs))
    refine avg_congr _ fun cand hc => ?_
    refine Ex.iid_congr _ _ _ _ fun recs _ => ?_
    exact ih _ (wf_step E V i aν aε s hs cand hc recs)

lemma exp_neg_le_half (n : ℕ) : Real.exp (-(n : ℝ)) ≤ (1 / 2) ^ n := by
  have h : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, one_div]
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ)
      linarith
    exact inv_anti₀ two_pos h2
  have e : Real.exp (-(n : ℝ)) = Real.exp (-1) ^ n := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [e]
  exact pow_le_pow_left₀ (Real.exp_pos _).le h n

section Numbers

variable (i : PreIndex) (γ : ℝ)

lemma err_samples (hk : 1 ≤ i.k) (hγ : 1 ≤ γ * (10 * i.k * i.N)) (γ0 : 0 < γ) :
    (kbI i : ℝ) * (8 * Real.exp (-(m2I i * (γ / 8) ^ 2 / 4))) ≤ (1 / 2) ^ (i.lam + 1) := by
  set K := kbI i with hK
  set Y := i.lam + 16 * K + 4 with hY
  have hm : m0I i ≤ m2I i := by
    have : 0 < i.k * 2 ^ prI i := Nat.mul_pos hk (by positivity)
    unfold m2I
    exact Nat.le_mul_of_pos_left _ this
  have hm0 : (m0I i : ℝ) = 25600 * ((i.k : ℝ) + 1) ^ 2 * ((i.N : ℝ) + 1) ^ 2 * Y := by
    unfold m0I
    rw [← hK, ← hY]
    push_cast
    ring
  have hx : 1 ≤ 10 * ((i.k : ℝ) + 1) * ((i.N : ℝ) + 1) * γ := by
    refine hγ.trans ?_
    have : (i.k : ℝ) * i.N ≤ ((i.k : ℝ) + 1) * ((i.N : ℝ) + 1) :=
      mul_le_mul (by linarith) (by linarith) (Nat.cast_nonneg _) (by positivity)
    nlinarith
  have hexp : (Y : ℝ) ≤ m2I i * (γ / 8) ^ 2 / 4 := by
    have h1 : (m0I i : ℝ) * (γ / 8) ^ 2 / 4 ≤ m2I i * (γ / 8) ^ 2 / 4 := by
      have : (m0I i : ℝ) ≤ m2I i := by exact_mod_cast hm
      gcongr
    refine le_trans ?_ h1
    have e : (m0I i : ℝ) * (γ / 8) ^ 2 / 4 =
        Y * (10 * ((i.k : ℝ) + 1) * ((i.N : ℝ) + 1) * γ) ^ 2 := by
      rw [hm0]
      ring
    rw [e]
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ hx)
  have h2 : Real.exp (-(m2I i * (γ / 8) ^ 2 / 4)) ≤ (1 / 2) ^ Y :=
    (Real.exp_le_exp.2 (neg_le_neg hexp)).trans (exp_neg_le_half Y)
  have h3 : (K : ℝ) * (1 / 2) ^ (16 * K) ≤ 1 := by
    have : K ≤ 2 ^ (16 * K) :=
      (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right two_pos (by omega))
    have h : (K : ℝ) ≤ 2 ^ (16 * K) := by exact_mod_cast this
    rw [div_pow, one_pow, mul_one_div, div_le_one (by positivity)]
    exact h
  have e : (1 / 2 : ℝ) ^ Y = (1 / 2) ^ i.lam * (1 / 2) ^ (16 * K) * (1 / 16) := by
    rw [hY, pow_add, pow_add]
    norm_num
  calc (K : ℝ) * (8 * Real.exp (-(m2I i * (γ / 8) ^ 2 / 4)))
      ≤ K * (8 * (1 / 2) ^ Y) := by gcongr
    _ = (1 / 2) ^ (i.lam + 1) * (K * (1 / 2) ^ (16 * K)) := by
        rw [e, pow_succ]
        ring
    _ ≤ (1 / 2) ^ (i.lam + 1) * 1 := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = (1 / 2) ^ (i.lam + 1) := mul_one _

lemma err_miss (hγ : 1 ≤ γ * (10 * i.k * i.N)) (γ0 : 0 < γ) (γ1 : γ ≤ 1) :
    (i.k : ℝ) * (1 - γ) ^ m1I i ≤ (1 / 2) ^ (i.lam + 2) := by
  set Y := i.lam + i.k + 2 with hY
  have hx : 1 ≤ 10 * ((i.k : ℝ) + 1) * ((i.N : ℝ) + 1) * γ := by
    refine hγ.trans ?_
    have : (i.k : ℝ) * i.N ≤ ((i.k : ℝ) + 1) * ((i.N : ℝ) + 1) :=
      mul_le_mul (by linarith) (by linarith) (Nat.cast_nonneg _) (by positivity)
    nlinarith
  have hm : (m1I i : ℝ) = 10 * ((i.k : ℝ) + 1) * ((i.N : ℝ) + 1) * Y := by
    unfold m1I
    rw [← hY]
    push_cast
    ring
  have hexp : (Y : ℝ) ≤ m1I i * γ := by
    have e : (m1I i : ℝ) * γ = Y * (10 * ((i.k : ℝ) + 1) * ((i.N : ℝ) + 1) * γ) := by
      rw [hm]
      ring
    rw [e]
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) hx
  have h1 : (1 - γ) ^ m1I i ≤ (1 / 2) ^ Y := by
    have a : (1 - γ) ^ m1I i ≤ Real.exp (-γ) ^ m1I i :=
      pow_le_pow_left₀ (by linarith) (by
        have := Real.add_one_le_exp (-γ)
        linarith) _
    refine a.trans ?_
    rw [← Real.exp_nat_mul]
    refine (Real.exp_le_exp.2 ?_).trans (exp_neg_le_half Y)
    nlinarith
  have h2 : (i.k : ℝ) * (1 / 2) ^ i.k ≤ 1 := by
    have h : (i.k : ℝ) ≤ 2 ^ i.k := by exact_mod_cast (Nat.lt_two_pow_self).le
    rw [div_pow, one_pow, mul_one_div, div_le_one (by positivity)]
    exact h
  have e : (1 / 2 : ℝ) ^ Y = (1 / 2) ^ (i.lam + 2) * (1 / 2) ^ i.k := by
    rw [hY, ← pow_add]
    congr 1
    omega
  calc (i.k : ℝ) * (1 - γ) ^ m1I i ≤ i.k * (1 / 2) ^ Y :=
        mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    _ = (1 / 2) ^ (i.lam + 2) * (i.k * (1 / 2) ^ i.k) := by
        rw [e]
        ring
    _ ≤ (1 / 2) ^ (i.lam + 2) * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (1 / 2) ^ (i.lam + 2) := mul_one _

end Numbers

/-- The probabilistic part of Lemma 3.7. -/
lemma correctness (p : PreParams) (B : Strategy) (hB : B.Valid) (hk : 1 ≤ p.k) (htk : p.t ≤ p.k)
    (hν0 : 0 < p.ν) (hν1 : p.ν ≤ 1) (hε0 : 0 ≤ p.ε) (hε1 : p.ε ≤ 1) (aν aε : Bits)
    (haν : IsApprox p.ν ((TP E V).prec p.index) aν)
    (haε : IsApprox p.ε ((TP E V).prec p.index) aε) :
    (TP E V).outputProb E V p aν aε B (fun o => o.IsWellFormed V p) = 1 ∧
      (binomTail p.k p.t p.ε + p.ν ≤ B.acceptProb (hatPar E V p.k p.t) p.lam →
        1 - (1 / 2 : ℝ) ^ p.lam ≤
          (TP E V).outputProb E V p aν aε B (fun o => o.IsGood E V B p)) := by
  classical
  set i := p.index with hi
  have ik : p.k = i.k := rfl
  have it' : p.t = i.t := rfl
  have il : p.lam = i.lam := rfl
  have lν : aν.length = prI i + 2 := haν.1
  have lε : aε.length = prI i + 2 := haε.1
  have hki : 1 ≤ i.k := hk
  obtain ⟨w0, hlen0⟩ := init_wf V i hki
  have O := outputProb_eq E V i B hB p hi.symm ik il aν aε lν lε
  constructor
  · rw [O]
    exact Vf_one E V i B hB _ _ _ (fun s hs => wf_output V i p ik it' il s hs) _ _ w0
  intro hacc
  rw [O]
  set γ : ℝ := p.ν / (10 * i.k) with hγ
  have hkr : (1 : ℝ) ≤ i.k := by exact_mod_cast hki
  have hk0 : (0 : ℝ) < i.k := by linarith
  have γ0 : 0 < γ := div_pos hν0 (by positivity)
  have γ1 : γ ≤ 1 := by
    rw [hγ, div_le_one (by positivity)]
    linarith
  have γν : γ * (10 * i.k) = p.ν := by
    rw [hγ]
    field_simp
  have hN : 1 / p.ν ≤ (i.N : ℝ) := Nat.le_ceil _
  have hNν : 1 ≤ p.ν * i.N := by
    rw [div_le_iff₀ hν0] at hN
    linarith
  have hγN : 1 ≤ γ * (10 * i.k * i.N) := by
    have e : γ * (10 * i.k * i.N) = p.ν * i.N := by
      rw [← γν]
      ring
    rw [e]
    exact hNν
  have hP : Params i (bitsVal aν) (bitsVal aε) γ p.ν p.ε := by
    refine ⟨γ0, γ1, γν, hε0, hε1, by unfold m2I; rfl, ?_, hki, ?_, haν.2, haε.2⟩
    · unfold m0I
      positivity
    · have h2 : 80 * (i.k + 1) ^ 2 * (i.N + 1) < 2 ^ prI i := by
        unfold prI
        exact Nat.lt_size_self _
      have h2' : 80 * ((i.k : ℝ) + 1) ^ 2 * ((i.N : ℝ) + 1) ≤ 2 ^ prI i := by
        exact_mod_cast h2.le
      have h3 : (i.k : ℝ) * (80 * i.k * i.N) ≤ 2 ^ prI i := by
        refine le_trans ?_ h2'
        have a : (i.k : ℝ) * i.k ≤ ((i.k : ℝ) + 1) ^ 2 := by nlinarith
        have b : (i.N : ℝ) ≤ (i.N : ℝ) + 1 := by linarith
        have := mul_le_mul a b (Nat.cast_nonneg _) (by positivity)
        nlinarith
      rw [div_le_iff₀ (by positivity)]
      have h4 : (i.k : ℝ) * (80 * i.k * i.N) ≤ (γ / 8 * 2 ^ prI i) * (80 * i.k * i.N) := by
        have e : (γ / 8 * 2 ^ prI i) * (80 * i.k * i.N) = 2 ^ prI i * (γ * (10 * i.k * i.N)) := by
          ring
        rw [e]
        exact h3.trans (le_mul_of_one_le_right (by positivity) hγN)
      have hNpos : (0 : ℝ) < i.N := by
        rcases Nat.eq_zero_or_pos i.N with h | h
        · rw [h] at hNν
          simp at hNν
          linarith
        · exact_mod_cast h
      exact le_of_mul_le_mul_right h4 (by positivity)
  -- the final state is good
  have hgood : ∀ s, WF V i s →
      ((outOf i s s.t).IsGood E V B p ↔ Good E V i B hB γ p.ε s) := by
    intro s hs
    have hne : 1 ≤ (keptS i.k s.mask).length := by
      have := hs.ne
      omega
    have hacc' := sim_accept E V i B s s.t hB hs.R
    have hkp : kpm i s = (keptS i.k s.mask).length - 1 := kpm_eq i s
    have hkr' : ((kpm i s : ℕ) : ℝ) = ((keptS i.k s.mask).length : ℝ) - 1 := by
      rw [hkp, Nat.cast_sub hne, Nat.cast_one]
    have e1 : (10 * ((keptS i.k s.mask).length : ℝ) - 1) / (10 * i.k) * p.ν =
        (10 * ((keptS i.k s.mask).length : ℝ) - 1) * γ := by
      rw [hγ]
      ring
    have e2 : (10 * (((keptS i.k s.mask).length : ℝ) - 1) + 1) / (10 * i.k) * p.ν =
        (10 * (kpm i s : ℝ) + 1) * γ := by
      rw [hγ, hkr']
      ring
    have e3 : p.ν / (10 * i.k) = γ := hγ.symm
    have htail : TailBounds E V (simAdversary E V i.lam i.k B (outOf i s s.t)) i.lam i.k
        (keptS i.k s.mask).length s.t p.ν p.ε ↔ TailOK E V i B hB γ p.ε s := by
      unfold TailBounds TailOK fracG
      have evc : V.coins i.lam = vcI V i := by unfold vcI; rfl
      rw [e3, e2, ← hkp, evc]
      refine iff_of_eq (congrArg _ (avg_congr _ fun rstar hr => ?_))
      have t1 := sim_tail E V i B s s.t hB hs.R hne rstar hr (s.t : ℤ)
      have t2 := sim_tail E V i B s s.t hB hs.R hne rstar hr ((s.t : ℤ) - 1)
      refine if_congr ?_ rfl rfl
      unfold GoodC
      rw [t1, t2]
    show (binomTail (keptS i.k s.mask).length s.t p.ε +
          (10 * ((keptS i.k s.mask).length : ℝ) - 1) / (10 * i.k) * p.ν ≤
        (simAdversary E V i.lam i.k B (outOf i s s.t)).acceptProb
          (hatPar E V (keptS i.k s.mask).length s.t) i.lam ∧
      ((keptS i.k s.mask).length = 1 ∨
        TailBounds E V (simAdversary E V i.lam i.k B (outOf i s s.t)) i.lam i.k
          (keptS i.k s.mask).length s.t p.ν p.ε)) ↔ _
    unfold Good Inv
    rw [e1, hacc', htail]
  rw [Vf_congr E V i B hB _ _ _ _ hgood _ _ w0]
  have hInv : Inv E V i B hB γ p.ε (init i) := by
    unfold Inv
    rw [hlen0]
    have e : prS E V i B hB (init i) (init i).t =
        B.acceptProb (hatPar E V i.k i.t) i.lam := prS_init E V i B hB
    rw [e]
    refine le_trans ?_ hacc
    show binomTail i.k i.t p.ε + (10 * (i.k : ℝ) - 1) * γ ≤ binomTail i.k i.t p.ε + p.ν
    have : (10 * (i.k : ℝ) - 1) * γ = p.ν - γ := by
      rw [← γν]
      ring
    linarith
  have hkp0 : kpm i (init i) = i.k - 1 := by rw [kpm_eq, hlen0]
  have hm1 : 0 < m1I i := by
    unfold m1I
    positivity
  rw [il]
  rcases eq_or_lt_of_le hki with h1 | h2
  · have hfr : frozen i (init i) = true := by
      unfold frozen
      rw [hkp0, ← h1]
      simp
    rw [Vf_frozen E V i B hB _ _ _ _ hfr ⟨hInv, Or.inl (by rw [hlen0, ← h1])⟩]
    have : (0 : ℝ) ≤ (1 / 2) ^ i.lam := by positivity
    linarith
  · set δ : ℝ := 8 * Real.exp (-(m2I i * (γ / 8) ^ 2 / 4)) with hδ
    have hkb : kbI i = i.k * m1I i := by unfold kbI; rfl
    have hn : (kpm i (init i) - 1) * m1I i + (m1I i - (init i).c) ≤ kbI i := by
      show (kpm i (init i) - 1) * m1I i + (m1I i - 0) ≤ kbI i
      rw [hkp0, Nat.sub_zero, hkb]
      have e : (i.k - 1 - 1) * m1I i + m1I i = (i.k - 1) * m1I i := by
        have : i.k - 1 = (i.k - 1 - 1) + 1 := by omega
        conv_rhs => rw [this, Nat.add_mul, one_mul]
      rw [e]
      exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    have M := main_induction E V i B hB (bitsVal aν) (bitsVal aε) γ p.ν p.ε hP δ
      (fun _ _ => le_rfl) (kbI i) (init i) w0 hInv (by omega) hm1 hn
    refine le_trans ?_ M
    have h1γ : (0 : ℝ) ≤ 1 - γ := by linarith
    set η : ℝ := (1 - γ) ^ m1I i with hη
    have hη0 : 0 ≤ η := pow_nonneg h1γ _
    have a := err_samples i γ hki hγN γ0
    have b := err_miss i γ hγN γ0 γ1
    rw [← hδ] at a
    rw [← hη] at b
    have hif : (if TailOK E V i B hB γ p.ε (init i) then (0 : ℝ)
        else (1 - γ) ^ (m1I i - (init i).c)) ≤ η := by
      split
      · exact hη0
      · exact le_rfl
    have hkm : ((kpm i (init i) : ℝ) - 1) * η + η ≤ (i.k : ℝ) * η := by
      have : (kpm i (init i) : ℝ) ≤ i.k := by
        rw [hkp0]
        exact_mod_cast Nat.sub_le _ _
      have := mul_le_mul_of_nonneg_right this hη0
      linarith
    have hsum : (1 / 2 : ℝ) ^ (i.lam + 1) + (1 / 2) ^ (i.lam + 2) ≤ (1 / 2) ^ i.lam := by
      rw [pow_succ, pow_add]
      have : (0 : ℝ) ≤ (1 / 2) ^ i.lam := by positivity
      nlinarith
    linarith

end TightPQRepetition.Main.Dev.L37

namespace TightPQRepetition.Main

open TightPQRepetition.Main.PreImpl

theorem chk_preprocessor_correct (E : EncScheme) (V : Verifier) (p : PreParams) (B : Strategy)
    (hB : B.Valid) (hk : 1 ≤ p.k) (htk : p.t ≤ p.k) (hν0 : 0 < p.ν) (hν1 : p.ν ≤ 1)
    (hε0 : 0 ≤ p.ε) (hε1 : p.ε ≤ 1) (aν aε : Bits)
    (haν : IsApprox p.ν ((TP E V).prec p.index) aν)
    (haε : IsApprox p.ε ((TP E V).prec p.index) aε) :
    (TP E V).outputProb E V p aν aε B (fun o => o.IsWellFormed V p) = 1 ∧
      (binomTail p.k p.t p.ε + p.ν ≤ B.acceptProb (hatPar E V p.k p.t) p.lam →
        1 - (1 / 2 : ℝ) ^ p.lam ≤
          (TP E V).outputProb E V p aν aε B (fun o => o.IsGood E V B p)) :=
  Dev.L37.correctness E V p B hB hk htk hν0 hν1 hε0 hε1 aν aε haν haε

end TightPQRepetition.Main
end

theorem solution : type_of% @TightPQRepetition.Main.chk_preprocessor_correct := @TightPQRepetition.Main.chk_preprocessor_correct
