-- Prove2me | solution 2 for SqueezeSense.theorem_39
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-13T19:12:31.411558+00:00
-- url     : https://prove2.me/submissions/5e810944-8257-456a-a856-43fb73a8654b

import Mathlib
import Definitions.hex_f5.hex_b8.Def_SqueezeSense_Basic
import Definitions.hex_13.hex_d4.Def_SqueezeSense_Signal
import Definitions.hex_b0.hex_c0.Def_SqueezeSense_GaussProtocol
import Definitions.hex_30.hex_56.Def_SqueezeSense_Protocols
import Definitions.hex_9e.hex_c9.Def_SqueezeSense_Simplified

namespace SqueezeSense
open MeasureTheory ProbabilityTheory

def L27 : Prop :=
  ∀ (T : ℕ) (_hT : 1 ≤ T) (z : ℝ) (_hz : 1 ≤ z)
    (q : (Fin T → Bool) → ProbabilityMeasure (Fin T → ℝ)) (τ : ℕ) (_hτ : 1 ≤ τ)
    (a b : Fin τ → Fin T → ℝ) (_hab : ∀ i j, a i j ^ 2 + b i j ^ 2 ≤ 1), avgNonzero (T := T) (fun s => (1 / 2 : ENNReal) * ∫⁻ y : E2,
        ediff
          (∫⁻ ms, ENNReal.ofReal (g2 (vec2 (∑ i, a i ⬝ᵥ ms i) (∑ i, b i ⬝ᵥ ms i)) (vz z) y)
            ∂(Measure.pi fun _ : Fin τ => ((q s : ProbabilityMeasure (Fin T → ℝ)) : Measure (Fin T → ℝ))))
          (∫⁻ ms, ENNReal.ofReal (g2 (vec2 (∑ i, a i ⬝ᵥ ms i) (∑ i, b i ⬝ᵥ ms i)) (vz z) y)
            ∂(Measure.pi fun _ : Fin τ =>
              ((q (zeroStr T) : ProbabilityMeasure (Fin T → ℝ)) : Measure (Fin T → ℝ))))) ≤
      (τ : ENNReal) *
        ⨆ (a' : Fin T → ℝ) (b' : Fin T → ℝ) (_ : ∀ j, a' j ^ 2 + b' j ^ 2 ≤ 1),
          avgNonzero (T := T) (fun s => (1 / 2 : ENNReal) * ∫⁻ y : E2,
            ediff
              (∫⁻ m, ENNReal.ofReal (g2 (vec2 (a' ⬝ᵥ m) (b' ⬝ᵥ m)) (vz z) y)
                ∂((q s : ProbabilityMeasure (Fin T → ℝ)) : Measure (Fin T → ℝ)))
              (∫⁻ m, ENNReal.ofReal (g2 (vec2 (a' ⬝ᵥ m) (b' ⬝ᵥ m)) (vz z) y)
                ∂((q (zeroStr T) : ProbabilityMeasure (Fin T → ℝ)) : Measure (Fin T → ℝ))))

def L30 : Prop :=
  ∀ (T : ℕ) (_hT : 1 ≤ T) (z : ℝ) (_hz : 1 ≤ z) (B : TTree) (_hB : B.IsTTimeTree T)
    (l : List TOut), avgNonzero (T := T) (fun s =>
        ediff (B.leafLaw (vz z) (parityLaw T s) l) (B.leafLaw (vz z) (parityLaw T (zeroStr T)) l)) ≤
      ENNReal.ofReal (1 / (1 - (2 : ℝ)⁻¹ ^ T) * B.fProd (vz z) l)

def L31 : Prop :=
  ∀ (z : ℝ) (_hz : 1 ≤ z) (U : UTree) (_hU : U.Valid 1 1 0), uInt (fun ys => ENNReal.ofReal (localF (pParityUnit (vz z) U) ys)) ≤
      ENNReal.ofReal (Real.exp (-(1 / 12) * Real.exp (-5 * z ^ 2 / 2)))

def L32 : Prop :=
  ∀ (z : ℝ) (_hz : 1 ≤ z) (t : ℕ) (_ht : 2 ≤ t) (a b : Fin t → ℝ) (_hab : ∀ j, a j ^ 2 + b j ^ 2 ≤ 1), avgNonzero (T := t) (fun σ => eLpNorm (walsh (pParity (vz z) a b) σ) 2 volume) ≤
      ENNReal.ofReal (Real.sqrt (5 / Real.pi) * z / (2 : ℝ) ^ ((t : ℝ) / 2))

def L33 : Prop :=
  ∀ (z : ℝ) (_hz : 1 ≤ z) (t : ℕ) (_ht : 2 ≤ t) (a b : Fin t → ℝ) (_hab : ∀ j, a j ^ 2 + b j ^ 2 ≤ 1), avgNonzero (T := t) (fun σ => eLpNorm (walsh (pParity (vz z) a b) σ) 1 volume) ≤
      ENNReal.ofReal (4 * Real.sqrt 5 * t * z / (Real.sqrt Real.pi * (2 : ℝ) ^ ((t : ℝ) / 2)) +
        2 * Real.exp (-(t : ℝ) ^ 2 / 2))

def L34 : Prop :=
  ∀ (z : ℝ) (_hz : 1 ≤ z) (t : ℕ) (_ht : 2 ≤ t) (a b : Fin t → ℝ) (_hab : ∀ j, a j ^ 2 + b j ^ 2 ≤ 1), avgNonzero (T := t) (fun σ => eLpNorm (walsh (pParity (vz z) a b) σ) 1 volume) ≤
      ENNReal.ofReal (Real.exp (-(1 / 3) * Real.exp (-5 * z ^ 2 / 2)))

def L35 : Prop :=
  ∀ (z : ℝ) (_hz : 1 ≤ z) (t : ℕ) (_ht : 2 ≤ t) (a b : Fin t → ℝ) (_hab : ∀ j, a j ^ 2 + b j ^ 2 ≤ 1), eLpNorm (localF (pParity (vz z) a b)) 1 volume ≤
      ENNReal.ofReal (Real.exp (-(Real.exp (-3 * z ^ 2)) * t / 90))

def L36 : Prop :=
  ∀ (z : ℝ) (_hz : 1 ≤ z), (∀ U : UTree, U.Valid 1 1 0 →
      uInt (fun ys => ENNReal.ofReal (localF (pParityUnit (vz z) U) ys)) ≤
        ENNReal.ofReal (Real.exp (-(Real.exp (-3 * z ^ 2)) * 1 / 90))) ∧
    (∀ (t : ℕ), 2 ≤ t → ∀ a b : Fin t → ℝ, (∀ j, a j ^ 2 + b j ^ 2 ≤ 1) →
      eLpNorm (localF (pParity (vz z) a b)) 1 volume ≤
        ENNReal.ofReal (Real.exp (-(Real.exp (-3 * z ^ 2)) * t / 90))) ∧
    intE2 (fun y => ENNReal.ofReal (coinDens y)) ≤
      ENNReal.ofReal (Real.exp (-(Real.exp (-3 * z ^ 2)) * 0 / 90))

def L40 : Prop :=
  ∀ (T : ℕ) (_hT : 1 ≤ T) (z : ℝ) (_hz : 1 ≤ z) (c : ℕ) (_hc : 1 ≤ c ∧ c ≤ T) (p q : PMF (Fin T → Bool))
    (_hpq : MatchingMarginals (T - c) p q)
    (B : TTree) (_hB : B.IsTTimeTree T) (l : List TOut), ediff (B.leafLaw (vz z) (htLaw p) l) (B.leafLaw (vz z) (htLaw q) l) ≤
      ENNReal.ofReal (l1Dist p q *
        ∑ s ∈ Finset.univ.filter (fun s : Fin T → Bool => T - c < hw s),
          B.walshProdHT (vz z) (extendBits s) 0 l)

def L41 : Prop :=
  ∀ (z : ℝ) (_hz : 1 ≤ z) (U : UTree) (_hU : U.Valid 1 1 0) (σ : Fin 1 → Bool), uInt (fun ys => ENNReal.ofReal |walsh (pHTUnit (vz z) U) σ ys|) ≤
      ENNReal.ofReal (Real.exp (-(1 / 6) * Real.exp (-45 * z ^ 2 / 2) * hw σ))

end SqueezeSense

-- Move
section
namespace SqueezeSense
abbrev SignalVec := ℕ → ℝ
abbrev Response := SignalVec → E2
inductive Move (T : ℕ) : ℝ → ℝ → Response → Prop
  | part (j : ℕ) (t u a b : ℝ) (hj : (j : ℝ) ≤ t) (htu : t < u)
      (hu : u ≤ ((j+1:ℕ) : ℝ)) (hab : Real.sqrt (a^2 + b^2) ≤ u-t) :
      Move T t u (fun m => vec2 (m j * a) (m j * b))
  | cells (k i τ : ℕ) (a b : Fin τ → ℝ)
      (hi : k*T ≤ i) (hτ : 2 ≤ τ) (hu : i+τ ≤ (k+1)*T)
      (hab : ∀ j, a j ^ 2 + b j ^ 2 ≤ 1) :
      Move T i ((i+τ:ℕ) : ℝ) (fun m =>
        vec2 (∑ j, a j * m (i+j)) (∑ j, b j * m (i+j)))
  | blocks (k τ : ℕ) (a b : Fin τ → Fin T → ℝ) (hτ : 2 ≤ τ)
      (hab : ∀ i j, a i j ^ 2 + b i j ^ 2 ≤ 1) :
      Move T ((k*T:ℕ) : ℝ) (((k+τ)*T:ℕ) : ℝ) (fun m =>
        vec2 (∑ i, ∑ j, a i j * m ((k+i)*T+j)) (∑ i, ∑ j, b i j * m ((k+i)*T+j)))

inductive Moves (T : ℕ) : ℝ → ℝ → List Response → Prop
  | nil (t : ℝ) : Moves T t t []
  | cons {t u v : ℝ} {M : Response} {ms : List Response}
      (hM : Move T t u M) (hms : Moves T u v ms) : Moves T t v (M :: ms)
end SqueezeSense
end

-- Strategy
section
namespace SqueezeSense
open MeasureTheory

abbrev Pay (α : Type) := (α → Bool) → SignalVec → ENNReal

noncomputable def score {α : Type} (G : GTree α) (φ : ℝ → ℝ) (t : ℝ) : Pay α :=
  fun g m => G.acc (pulsedSig φ m) ({a | g a = true}.indicator 1) t

inductive Strategy (T : ℕ) (z : ℝ) (D : ℝ) {α : Type} : ℝ → Pay α → Prop
  | stop (t : ℝ) (a : α) (ht : t ≤ D) : Strategy T z D t (fun g _ => if g a then 1 else 0)
  | coin (t : ℝ) (V : E2 → Pay α)
      (hm : ∀ g, Measurable (fun p : E2 × SignalVec => V p.1 g p.2))
      (hV : ∀ y, Strategy T z D t (V y)) :
      Strategy T z D t (fun g m => intE2 fun y => ENNReal.ofReal (coinDens y) * V y g m)
  | sense {t u : ℝ} {M : Response} (h : Move T t u M) (hu : u ≤ D) (V : E2 → Pay α)
      (hm : ∀ g, Measurable (fun p : E2 × SignalVec => V p.1 g p.2))
      (hV : ∀ y, Strategy T z D u (V y)) :
      Strategy T z D t (fun g m => intE2 fun y => ENNReal.ofReal (g2 (M m) (vz z) y) * V y g m)
end SqueezeSense
end

-- TreeIntegral
section
namespace SqueezeSense
open MeasureTheory

/-- Properties of lower integration that hold even when branch choices
are not measurable. In particular the direction of additivity is essential. -/
structure Lower {X : Type} (I : (X → ENNReal) → ENNReal) : Prop where
  mono : ∀ {f g : X → ENNReal}, (∀ x, f x ≤ g x) → I f ≤ I g
  zero : I (fun _ => 0) = 0
  const_mul : ∀ (c : ENNReal) (f : X → ENNReal), c ≠ ⊤ → I (fun x => c * f x) = c * I f
  add_le : ∀ (f g : X → ENNReal), I f + I g ≤ I (fun x => f x + g x)

variable {X Y : Type} {I : (X → ENNReal) → ENNReal} {J : (Y → ENNReal) → ENNReal}

namespace Lower

theorem mul_const (h : Lower I) (c : ENNReal) (f : X → ENNReal) (hc : c ≠ ⊤) :
    I (fun x => f x * c) = I f * c := by
  simpa only [mul_comm c] using h.const_mul c f hc

theorem sum_le (h : Lower I) {ι : Type*} (s : Finset ι) (f : ι → X → ENNReal) :
    (∑ i ∈ s, I (f i)) ≤ I (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty, h.zero, le_refl]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (add_le_add le_rfl ih).trans (h.add_le (f i) (fun x => ∑ j ∈ s, f j x))

theorem tsum_le (h : Lower I) {ι : Type*} (f : ι → X → ENNReal) :
    (∑' i, I (f i)) ≤ I (fun x => ∑' i, f i x) := by
  rw [ENNReal.tsum_eq_iSup_sum]
  exact iSup_le fun s => (h.sum_le s f).trans (h.mono fun _ => ENNReal.sum_le_tsum s)

theorem intSum (h : Lower I) (h' : Lower J) : Lower (SqueezeSense.intSum I J) where
  mono := fun hfg => add_le_add (h.mono fun x => hfg (.inl x)) (h'.mono fun y => hfg (.inr y))
  zero := by simp only [SqueezeSense.intSum, Function.comp_def, h.zero, h'.zero, add_zero]
  const_mul := by
    intro c f hc
    simp only [SqueezeSense.intSum, Function.comp_def, h.const_mul c _ hc, h'.const_mul c _ hc,
      mul_add]
  add_le := by
    intro f g
    unfold SqueezeSense.intSum
    rw [add_add_add_comm]
    exact add_le_add (h.add_le _ _) (h'.add_le _ _)

theorem iterInt (h : Lower I) (n : ℕ) : Lower (SqueezeSense.iterInt I n) := by
  induction n with
  | zero =>
    exact ⟨fun hfg => hfg [], rfl, fun c f _ => rfl, fun f g => le_rfl⟩
  | succ n ih =>
    constructor
    · intro f g hfg
      rw [SqueezeSense.iterInt, SqueezeSense.iterInt]
      exact h.mono fun x => ih.mono fun l => hfg (x :: l)
    · simp only [SqueezeSense.iterInt, ih.zero, h.zero]
    · intro c f hc
      simp only [SqueezeSense.iterInt, ih.const_mul c _ hc, h.const_mul c _ hc]
    · intro f g
      simp only [SqueezeSense.iterInt]
      exact (h.add_le _ _).trans (h.mono fun _ => ih.add_le _ _)

theorem intList (h : Lower I) : Lower (SqueezeSense.intList I) where
  mono := fun hfg => ENNReal.tsum_le_tsum fun n => (h.iterInt n).mono hfg
  zero := by
    have H (n : ℕ) := (h.iterInt n).zero
    simp only [SqueezeSense.intList, H, tsum_zero]
  const_mul := by
    intro c f hc
    have H (n : ℕ) := (h.iterInt n).const_mul c f hc
    simp only [SqueezeSense.intList, H, ENNReal.tsum_mul_left]
  add_le := by
    intro f g
    unfold SqueezeSense.intList
    rw [← ENNReal.tsum_add]
    exact ENNReal.tsum_le_tsum fun n => (h.iterInt n).add_le f g

end Lower

theorem lower_lintegral [MeasurableSpace X] (μ : Measure X) :
    Lower (fun g : X → ENNReal => ∫⁻ x, g x ∂μ) :=
  ⟨fun h => lintegral_mono h, lintegral_zero, fun c f hc => lintegral_const_mul' c f hc,
    fun f g => le_lintegral_add f g⟩

theorem lower_intE2 : Lower intE2 := lower_lintegral volume
theorem lower_uInt : Lower uInt := lower_intE2.intList
theorem lower_tInt : Lower tInt := (lower_intE2.intSum lower_uInt).intList
theorem lower_fInt : Lower fInt := (lower_intE2.intSum lower_tInt).intList

/-- Split off the empty transcript and integrate the first symbol. The
sum over remaining lengths can move inside the lower integral as an upper bound. -/
theorem intList_cons_le (h : Lower I) (g : List X → ENNReal) :
    intList I g ≤ g [] + I (fun x => intList I fun l => g (x :: l)) := by
  unfold intList
  rw [tsum_eq_zero_add' (f := fun n => iterInt I n g) ENNReal.summable]
  simp only [iterInt]
  exact add_le_add le_rfl (h.tsum_le (fun n x => iterInt I n fun l => g (x :: l)))

theorem uInt_cons_le (g : List E2 → ENNReal) :
    uInt g ≤ g [] + intE2 (fun x => uInt fun l => g (x :: l)) :=
  intList_cons_le lower_intE2 g

theorem tInt_cons_le (g : List TOut → ENNReal) :
    tInt g ≤ g [] + (intE2 (fun x => tInt fun l => g (.inl x :: l)) +
      uInt (fun y => tInt fun l => g (.inr y :: l))) :=
  intList_cons_le (lower_intE2.intSum lower_uInt) g

theorem fInt_cons_le (g : List FOut → ENNReal) :
    fInt g ≤ g [] + (intE2 (fun x => fInt fun l => g (.inl x :: l)) +
      tInt (fun y => fInt fun l => g (.inr y :: l))) :=
  intList_cons_le (lower_intE2.intSum lower_tInt) g

end SqueezeSense
end

-- RecInt
section
namespace SqueezeSense

noncomputable def UTree.runI : UTree → (List E2 → ENNReal) → ENNReal
  | .leaf, f => f []
  | .coin N, f => intE2 fun y => (N y).runI fun l => f (y :: l)
  | .exp _ _ _ N, f => intE2 fun y => (N y).runI fun l => f (y :: l)

noncomputable def TTree.runI : TTree → (List TOut → ENNReal) → ENNReal
  | .leaf, f => f []
  | .coin N, f => intE2 fun y => (N y).runI fun l => f (.inl y :: l)
  | .cond2 _ _ _ N, f => intE2 fun y => (N y).runI fun l => f (.inl y :: l)
  | .unit U N, f => U.runI fun y => (N y).runI fun l => f (.inr y :: l)

noncomputable def FTree.runI {T : ℕ} {α : Type} :
    FTree T α → (List FOut → ENNReal) → ENNReal
  | .stop _, f => f []
  | .coin N, f => intE2 fun y => (N y).runI fun l => f (.inl y :: l)
  | .cond3 _ _ _ N, f => intE2 fun y => (N y).runI fun l => f (.inl y :: l)
  | .block B N, f => B.runI fun y => (N y).runI fun l => f (.inr y :: l)

private theorem run_node {X Y Z : Type} {I : (X → ENNReal) → ENNReal}
    {J : X → (Y → ENNReal) → ENNReal} (h : Lower I) (hJ : ∀ x, Lower (J x))
    (c : X → Y → Z) : Lower (fun f => I fun x => J x fun y => f (c x y)) where
  mono := fun hg => h.mono fun x => (hJ x).mono fun y => hg (c x y)
  zero := by simp only [(hJ _).zero, h.zero]
  const_mul := by
    intro k f hk
    simp only [(hJ _).const_mul _ _ hk, h.const_mul _ _ hk]
  add_le := fun f g => (h.add_le _ _).trans (h.mono fun x => (hJ x).add_le _ _)

private theorem run_leaf {X : Type} (x : X) : Lower (fun f => f x) :=
  ⟨fun h => h x, rfl, fun _ _ _ => rfl, fun _ _ => le_rfl⟩

theorem lower_runU (U : UTree) : Lower U.runI := by
  induction U with
  | leaf => exact run_leaf []
  | coin N ih | exp _ _ _ N ih => exact run_node lower_intE2 ih List.cons

theorem lower_runT (B : TTree) : Lower B.runI := by
  induction B with
  | leaf => exact run_leaf []
  | coin N ih | cond2 _ _ _ N ih =>
    exact run_node lower_intE2 ih fun y l => (Sum.inl y : TOut) :: l
  | unit U N ih => exact run_node (lower_runU U) ih fun y l => (Sum.inr y : TOut) :: l

theorem lower_runF {T : ℕ} {α : Type} (F : FTree T α) : Lower F.runI := by
  induction F with
  | stop _ => exact run_leaf []
  | coin N ih | cond3 _ _ _ N ih =>
    exact run_node lower_intE2 ih fun y l => (Sum.inl y : FOut) :: l
  | block B N ih => exact run_node (lower_runT B) ih fun y l => (Sum.inr y : FOut) :: l
end SqueezeSense
end

-- RecBlock
section
namespace SqueezeSense
open MeasureTheory
def RBlockBudget {T : ℕ} (z : ℝ)
    (q : (Fin T → Bool) → ProbabilityMeasure (Fin T → ℝ)) (C : ℝ) : Prop :=
  ∀ B : TTree, B.IsTTimeTree T →
    ∀ (a : ENNReal) (b : (Fin T → Bool) → ENNReal), a ≠ ⊤ → (∀ s, b s ≠ ⊤) →
    B.runI (fun l =>
      a * (∑ s ∈ nonzeroStrs T, ediff (B.leafLaw (vz z) (q s) l) (B.leafLaw (vz z) (q (zeroStr T)) l)) +
      ∑ s, b s * B.leafLaw (vz z) (q s) l) ≤
    a * (2 * (nonzeroStrs T).card * ENNReal.ofReal C) + ∑ s, b s
namespace FTree
variable {T : ℕ} {α : Type}
noncomputable def runProb (v : ℝ) (F : FTree T α) (q : ProbabilityMeasure (Fin T → ℝ))
    (good : α → Bool) : ENNReal :=
  F.runI fun l => F.leafLaw v q l * F.ansInd good l
end FTree
noncomputable def run26 (v : ℝ) {T : ℕ} (F : FTree T ((Fin T → Bool) → Bool))
    (q : (Fin T → Bool) → ProbabilityMeasure (Fin T → ℝ)) : ENNReal :=
  avgNonzero (T := T) fun sbar =>
    (1 / 2 : ENNReal) *
      (F.runProb v (q (zeroStr T)) (fun a => !(a sbar)) + F.runProb v (q sbar) fun a => a sbar)
end SqueezeSense
end

-- Can
section
namespace SqueezeSense.Sim
open MeasureTheory
variable {α : Type} {T n k i : ℕ} {t z : ℝ}
abbrev Wt := SignalVec → ENNReal
abbrev Obj (α : Type) := Measure SignalVec → Wt → (α → Bool) → ENNReal
def Wins (J : Obj α) (V : Pay α) : Prop :=
  ∀ (μ : Measure SignalVec) [SFinite μ] (w : Wt), Measurable w → ∀ g,
    (∫⁻ m, w m * V g m ∂μ) ≤ J μ w g

structure Full (α : Type) (T n k : ℕ) where
  F : FTree T α
  valid : F.Valid ((n*T : ℕ) : ℝ) n k

structure Block (α : Type) (T n k i : ℕ) where
  B : TTree
  valid : B.Valid ((n*T : ℕ) : ℝ) ((k+1)*T) i
  next : List TOut → Full α T n (k+1)

structure Cell (α : Type) (T n k i : ℕ) (t : ℝ) where
  U : UTree
  valid : U.Valid ((n*T : ℕ) : ℝ) ((i+1:ℕ) : ℝ) t
  next : List E2 → Block α T n k (i+1)

noncomputable def Full.eval (P : Full α T n k) (z : ℝ) : Obj α := fun μ w g =>
  P.F.runI fun l => (∫⁻ m, w m * ENNReal.ofReal (P.F.dens (vz z) m k l) ∂μ) * P.F.ansInd g l
noncomputable def Block.eval (P : Block α T n k i) (z : ℝ) : Obj α := fun μ w g =>
  P.B.runI fun l => (P.next l).eval z μ
    (fun m => w m * ENNReal.ofReal (P.B.dens (vz z) m i l)) g
noncomputable def Cell.eval (P : Cell α T n k i t) (z : ℝ) : Obj α := fun μ w g =>
  P.U.runI fun l => (P.next l).eval z μ
    (fun m => w m * ENNReal.ofReal (P.U.dens (vz z) (m i) l)) g

def CanF (T n k : ℕ) (z : ℝ) (V : Pay α) : Prop := ∃ P : Full α T n k, Wins (P.eval z) V
def CanB (T n k i : ℕ) (z : ℝ) (V : Pay α) : Prop := ∃ P : Block α T n k i, Wins (P.eval z) V
def CanU (T n k i : ℕ) (t z : ℝ) (V : Pay α) : Prop := ∃ P : Cell α T n k i t, Wins (P.eval z) V

noncomputable def obs (z : ℝ) (M : Response) (V : E2 → Pay α) : Pay α :=
  fun g m => intE2 fun y => ENNReal.ofReal (g2 (M m) (vz z) y) * V y g m
noncomputable def flipCoin (V : E2 → Pay α) : Pay α :=
  fun g m => intE2 fun y => ENNReal.ofReal (coinDens y) * V y g m
def Joint (V : E2 → Pay α) := ∀ g, Measurable (fun p : E2 × SignalVec => V p.1 g p.2)
end SqueezeSense.Sim
end

-- Bridge
section
namespace SqueezeSense
open MeasureTheory

/-- Dominate the success of each decision rule by the same recursive tree. -/
def Bridge : Prop :=
  ∀ (T : ℕ), 1 ≤ T → ∀ (z : ℝ), 1 ≤ z → ∀ (φ : ℝ → ℝ), IsPulseShape φ →
    ∀ {α : Type} (S : ℝ) (G : GTree α), IsGaussProtocol z S (pulsedSig φ) G →
      ∃ F : FTree T α, F.Valid ((⌈S / T⌉₊ * T : ℕ) : ℝ) ⌈S / T⌉₊ 0 ∧
        ∀ (q : ProbabilityMeasure (Fin T → ℝ)) (good : α → Bool),
          success G (pulsedSig φ) (blockSignal T q) {a | good a = true} ≤ F.runProb (vz z) q good

end SqueezeSense
end

-- StepCov
section
namespace SqueezeSense

namespace StepCov

private theorem orthogonal (θ : ℝ) : rot θ * (rot θ).transpose = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rot, Matrix.mul_apply, Fin.sum_univ_two] <;>
    nlinarith [Real.sin_sq_add_cos_sq θ]

private theorem congruence {A R : Matrix (Fin 2) (Fin 2) ℝ} {a : ℝ}
    (hR : R * R.transpose = 1) (h : (A - a • 1).PosSemidef) :
    (R * A * R.transpose - a • 1).PosSemidef := by
  have h' := h.mul_mul_conjTranspose_same R
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial, mul_sub, sub_mul, Matrix.mul_smul,
    mul_one, Matrix.smul_mul, hR] at h'

private theorem shifted {ν θ w a : ℝ} (hν : 0 ≤ ν)
    (h1 : a ≤ w⁻¹ ^ 2) (h2 : a ≤ w ^ 2) :
    (covOf ν θ w - a • 1).PosSemidef := by
  unfold covOf
  rw [← Matrix.smul_mul, ← Matrix.mul_smul]
  apply congruence (orthogonal θ)
  have hd : (2 * ν + 1) • !![w⁻¹ ^ 2, 0; 0, w ^ 2] - a • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.diagonal ![(2 * ν + 1) * w⁻¹ ^ 2 - a, (2 * ν + 1) * w ^ 2 - a] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]
  rw [hd, Matrix.posSemidef_diagonal_iff]
  intro i
  fin_cases i <;> simp [-inv_pow] <;>
    nlinarith [mul_nonneg hν (sq_nonneg w), mul_nonneg hν (sq_nonneg w⁻¹)]

private theorem rotation (cs : List Ctrl) (R : Matrix (Fin 2) (Fin 2) ℝ)
    (hR : R * R.transpose = 1) :
    ∃ Q : Matrix (Fin 2) (Fin 2) ℝ, Q * Q.transpose = 1 ∧
      ∀ f t prev μ, (GaussExp.evolveAux f t cs prev μ R).2.2 = Q := by
  induction cs generalizing R with
  | nil => exact ⟨R, hR, fun _ _ _ _ => rfl⟩
  | cons c cs ih =>
    have h : rot c.angle * R * (rot c.angle * R).transpose = 1 := by
      rw [Matrix.transpose_mul, ← mul_assoc, mul_assoc (rot c.angle) R, hR,
        mul_one, orthogonal]
    obtain ⟨Q,hQ,h⟩ := ih _ h
    exact ⟨Q,hQ,fun f t prev μ => by rw [GaussExp.evolveAux, h]⟩

end StepCov

theorem covOf_psd {ν θ w : ℝ} (hν : 0 ≤ ν) (hw : 1 ≤ w) :
    (covOf ν θ w).PosSemidef := by
  have hw' : 0 < w := zero_lt_one.trans_le hw
  simpa using StepCov.shifted (θ := θ) hν (sq_pos_of_pos (inv_pos.mpr hw')).le (sq_nonneg w)

theorem step_cov {z : ℝ} (hz : 1 ≤ z) (e : GaussExp) (he : e.ValidSq z) :
    ∃ V : Matrix (Fin 2) (Fin 2) ℝ, (∀ t f, e.outCov t f = V) ∧
      (V - (1 / z ^ 2 : ℝ) • 1).PosSemidef := by
  obtain ⟨R,hR,h⟩ := StepCov.rotation e.ctrls 1 (by simp)
  refine ⟨R * covOf e.nu e.theta e.sq * R.transpose, ?_, ?_⟩
  · intro t f
    simp only [GaussExp.outCov, h]
  · apply StepCov.congruence hR
    apply StepCov.shifted he.2.1
    · rw [inv_pow, ← one_div]
      have hs := he.2.2.1
      exact one_div_le_one_div_of_le (by nlinarith) (by nlinarith [he.2.2.2.1])
    · exact (div_le_self (by norm_num) (by nlinarith : 1 ≤ z ^ 2)).trans
        (by nlinarith [he.2.2.1])

end SqueezeSense
end

-- AddKernel
section
namespace SqueezeSense
open MeasureTheory ProbabilityTheory

private theorem add_noise_meas (ν : Measure E2) [IsProbabilityMeasure ν] :
    Measurable (fun x : E2 => ν.map (fun y => x + y)) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  simp_rw [fun x : E2 => Measure.map_apply (μ := ν) (by fun_prop : Measurable (fun y : E2 => x + y)) hs]
  exact measurable_measure_prodMk_left (ν := ν)
    (show MeasurableSet ((fun p : E2 × E2 => p.1 + p.2) ⁻¹' s) from
      (by fun_prop : Measurable (fun p : E2 × E2 => p.1 + p.2)) hs)

private theorem add_noise_kernel (ν : Measure E2) [IsProbabilityMeasure ν] :
    ∃ κ : Kernel E2 E2, IsMarkovKernel κ ∧ ∀ μ : Measure E2, μ.bind κ = μ.conv ν := by
  let κ : Kernel E2 E2 := ⟨_, add_noise_meas ν⟩
  refine ⟨κ, ⟨fun x => Measure.isProbabilityMeasure_map (by fun_prop :
    Measurable (fun y : E2 => x + y)).aemeasurable⟩, ?_⟩
  intro μ
  ext s hs
  rw [Measure.bind_apply hs κ.measurable.aemeasurable, Measure.conv,
    Measure.map_apply (by fun_prop) hs, Measure.prod_apply (by measurability)]
  refine lintegral_congr fun x => ?_
  exact Measure.map_apply (by fun_prop : Measurable (fun y : E2 => x + y)) hs

/-- A shifted multivariate Gaussian with larger covariance can be simulated
by adding independent Gaussian noise. The kernel works for every input mean. -/
theorem add_gaussian_kernel (d : E2) (V W : Matrix (Fin 2) (Fin 2) ℝ)
    (hV : V.PosSemidef) (hWV : (W - V).PosSemidef) :
    ∃ κ : Kernel E2 E2, IsMarkovKernel κ ∧ ∀ u : E2,
      (multivariateGaussian u V).bind κ = multivariateGaussian (d + u) W := by
  have hW := hWV.add hV
  rw [sub_add_cancel] at hW
  obtain ⟨κ, hκ, h⟩ := add_noise_kernel (multivariateGaussian d (W-V))
  refine ⟨κ, hκ, fun u => ?_⟩
  rw [h]
  apply Measure.ext_of_charFun
  funext x
  rw [charFun_conv, charFun_multivariateGaussian hV, charFun_multivariateGaussian hWV,
    charFun_multivariateGaussian hW, ← Complex.exp_add, inner_add_right, Matrix.sub_mulVec,
    dotProduct_sub, Complex.ofReal_add, Complex.ofReal_sub]
  congr 1
  ring

end SqueezeSense
end

-- HomKernel
section
open MeasureTheory ProbabilityTheory
namespace SqueezeSense

private theorem hom_gaussian_proj (m : E2) (W : Matrix (Fin 2) (Fin 2) ℝ)
    (hW : ((1/2:ℝ) • W).PosSemidef) (r : Fin 2 → ℝ) :
    (multivariateGaussian m ((1/2:ℝ) • W)).map (innerSL ℝ (WithLp.toLp 2 r : E2)) =
      gaussianReal (r ⬝ᵥ m.ofLp) (Real.toNNReal (r ⬝ᵥ W.mulVec r / 2)) := by
  let x := (WithLp.toLp 2 r : E2)
  have hv := covarianceBilin_self
    (μ := multivariateGaussian m ((1/2:ℝ) • W)) IsGaussian.memLp_two_id x
  rw [covarianceBilin_multivariateGaussian hW] at hv
  rw [IsGaussian.map_eq_gaussianReal, ContinuousLinearMap.integral_comp_id_comm
    IsGaussian.integrable_id, integral_id_multivariateGaussian]
  congr 1
  · rw [innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct_comm]
  · apply congrArg Real.toNNReal
    change Var[fun z => inner ℝ x z; multivariateGaussian m ((1/2:ℝ) • W)] = _
    rw [← hv, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    change (1/2:ℝ) * (r ⬝ᵥ W.mulVec r) = _
    ring

theorem hom_gaussian_kernel (d : E2) (V W : Matrix (Fin 2) (Fin 2) ℝ)
    (hV : V.PosSemidef) (hWV : ((1/2:ℝ) • W - V).PosSemidef) (θ : ℝ) :
    ∃ κ : Kernel E2 E2, IsMarkovKernel κ ∧ ∀ u : E2,
      (multivariateGaussian u V).bind κ =
        (gaussianReal ((![Real.cos θ, Real.sin θ]) ⬝ᵥ (d+u).ofLp)
          (Real.toNNReal ((![Real.cos θ, Real.sin θ]) ⬝ᵥ
            (W.mulVec ![Real.cos θ, Real.sin θ]) / 2))).map (fun x => vec2 x 0) := by
  obtain ⟨κ, hκ, hbind⟩ := add_gaussian_kernel d V ((1/2:ℝ) • W) hV hWV
  have hW : ((1/2:ℝ) • W).PosSemidef := by
    simpa only [sub_add_cancel] using hWV.add hV
  let r := ![Real.cos θ, Real.sin θ]
  let L := innerSL ℝ (WithLp.toLp 2 r : E2)
  let f := fun x : ℝ => vec2 x 0
  have hf : Measurable f := by
    unfold f vec2
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).measurable.comp
      (f := fun x : ℝ => ![x, 0])
    apply measurable_pi_lambda
    intro i
    fin_cases i <;> simp
    fun_prop
  have hm := hf.comp L.measurable
  refine ⟨κ.map (f ∘ L), Kernel.IsMarkovKernel.map _ hm, fun u => ?_⟩
  rw [← Measure.map_comp _ κ hm, hbind, ← Measure.map_map hf L.measurable]
  exact congrArg (Measure.map f) (hom_gaussian_proj (d+u) W hW r)

end SqueezeSense
end

-- BrPhase
section
open MeasureTheory
open scoped Real RealInnerProductSpace

namespace SqueezeSense.BrPhase
noncomputable def wave (x : ℝ) : ℂ := Complex.exp (↑x * Complex.I)
lemma wave_norm (t : ℝ) : ‖wave t‖ = 1 := Complex.norm_exp_ofReal_mul_I t
lemma wave_add (t u : ℝ) : wave (t + u) = wave t * wave u := by
  rw [wave, wave, wave, Complex.ofReal_add, add_mul, Complex.exp_add]
lemma wave_sub (t : ℝ) :
    wave t - wave (-t) = ((Real.sin t : ℂ) * Complex.I) * 2 := by
  simp only [wave, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_sin]
  ring
lemma wave_sum {r : ℕ} (f : Fin r → ℝ) : wave (∑ i, f i) = ∏ i, wave (f i) := by
  simp only [wave, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]

noncomputable def aWave (t : ℝ) (η : Bool) : ℂ :=
  ∫ b, wave (sgn η * (b * t)) ∂(ampLaw : Measure ℝ)

private lemma aw_diff (t : ℝ) : aWave t false - aWave t true =
    ((↑(∫ b, Real.sin (b*t) ∂(ampLaw : Measure ℝ)) : ℂ) * Complex.I) * 2 := by
  have hi (η : Bool) : Integrable (fun b => wave (sgn η * (b*t))) (ampLaw : Measure ℝ) := by
    have hc : Continuous (fun b : ℝ => wave (sgn η * (b*t))) := by unfold wave; fun_prop
    exact hc.integrableOn_Icc
  unfold aWave
  rw [← integral_sub (hi _) (hi _), ← integral_complex_ofReal, ← integral_mul_const,
    ← integral_mul_const]
  apply integral_congr_ae
  refine ae_of_all _ fun b => ?_
  simpa [sgn] using wave_sub (b*t)

lemma aw_bound (h : ∀ t : ℝ, |∫ b : ℝ, Real.sin (b*t) ∂(ampLaw : Measure ℝ)| ≤ (0.91:ℝ))
    (t : ℝ) : ‖∑ η : Bool, (sgn η : ℂ) * aWave t η‖ ≤ 2 * (0.91:ℝ) := by
  have he : (∑ η : Bool, (sgn η : ℂ) * aWave t η) = aWave t false - aWave t true := by
    simp [sgn]; ring
  rw [he, aw_diff]
  simpa [norm_mul, Real.norm_eq_abs, mul_comm] using (mul_le_mul_of_nonneg_left (h t) (by norm_num : (0:ℝ) ≤ 2))

noncomputable def phase (x ξ : E2) : ℂ := wave (-2*Real.pi*⟪x,ξ⟫)
noncomputable def shift {r : ℕ} (w : Fin r → E2) (η : Fin r → Bool) (β : Fin r → ℝ) : E2 :=
  ∑ j, (sgn (η j) * β j) • w j

lemma phase_shift {r : ℕ} (w : Fin r → E2) (η : Fin r → Bool) (ξ : E2) :
    (∫ β, phase (shift w η β) ξ ∂ampBox r) =
      ∏ i, aWave (-2*Real.pi*⟪w i,ξ⟫) (η i) := by
  let f := fun i b => wave (sgn (η i) * (b * (-2*Real.pi*⟪w i,ξ⟫)))
  have he (β : Fin r → ℝ) : phase (shift w η β) ξ = ∏ i, f i (β i) := by
    rw [phase, shift, sum_inner, Finset.mul_sum, wave_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    dsimp [f]
    rw [real_inner_smul_left]
    congr 1
    ring
  simp_rw [he]
  exact integral_fintype_prod_eq_prod (E := fun _ : Fin r => ℝ)
    (μ := fun _ => (ampLaw : Measure ℝ)) f

lemma sign_prod {r : ℕ} (η : Fin r → Bool) :
    (-1 : ℂ)^hw η = ∏ i, (sgn (η i) : ℂ) := by
  have he (i : Fin r) : (sgn (η i) : ℂ) = if η i then (-1:ℂ) else 1 := by
    cases hi : η i <;> simp [sgn]
  simp_rw [he, ← Finset.prod_filter, Finset.prod_const]
  rfl

lemma weighted_phase_bound
    (h : ∀ t : ℝ, |∫ b : ℝ, Real.sin (b*t) ∂(ampLaw : Measure ℝ)| ≤ (0.91:ℝ))
    (r : ℕ) (w : Fin r → E2) (ξ : E2) :
    ‖(∑ η : Fin r → Bool, (-1 : ℂ) ^ hw η * (∫ β, phase (shift w η β) ξ ∂ampBox r)) /
        (2:ℂ)^r‖ ≤ (0.91:ℝ)^r := by
  simp_rw [phase_shift, sign_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ : Fin r => Bool)
    (fun i η => (sgn η : ℂ) * aWave (-2*Real.pi*⟪w i,ξ⟫) η), norm_div, norm_pow]
  rw [show ‖(2:ℂ)‖ = 2 by norm_num]
  rw [div_le_iff₀ (by positivity), norm_prod]
  calc
    _ ≤ ∏ _ : Fin r, (2 * (0.91:ℝ)) :=
      Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun _ _ => aw_bound h _)
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, mul_comm]

end SqueezeSense.BrPhase
end

-- NormGauss
section
open MeasureTheory

namespace SqueezeSense

theorem gauss_total (μ : E2) (v : ℝ) (hv : 0 < v) :
    intE2 (fun y => ENNReal.ofReal (g2 μ v y)) = 1 := by
  let b := (2 * v)⁻¹
  have hb : 0 < b := by unfold b; positivity
  have hn : ∫ y, g2 μ v y = 1 := by
    have h (y : E2) : -(‖y - μ‖ ^ 2) / (2 * v) = -b * ‖y - μ‖ ^ 2 := by
      unfold b
      ring
    simp only [g2, h]
    rw [integral_const_mul, integral_sub_right_eq_self (fun y : E2 => Real.exp (-b * ‖y‖ ^ 2)) μ,
      GaussianFourier.integral_rexp_neg_mul_sq_norm hb]
    norm_num [E2, finrank_euclideanSpace, b]
    field_simp
  have hi : Integrable (g2 μ v) volume := by
    by_contra h
    have h0 := integral_undef h
    rw [hn] at h0
    exact one_ne_zero h0
  have hp : 0 ≤ᵐ[volume] (g2 μ v) := by
    refine ae_of_all _ fun y => ?_
    change 0 ≤ g2 μ v y
    unfold g2
    positivity
  rw [intE2, ← ofReal_integral_eq_lintegral_ofReal hi hp, hn, ENNReal.ofReal_one]

theorem coin_total : intE2 (fun y => ENNReal.ofReal (coinDens y)) = 1 := by
  let S := Set.Icc (0 : Fin 2 → ℝ) 1
  have hs : MeasurableSet S := measurableSet_Icc
  let C := WithLp.ofLp (p := 2) ⁻¹' S
  have hc : MeasurableSet C := hs.preimage (PiLp.volume_preserving_ofLp (Fin 2)).measurable
  have h (y : E2) : ENNReal.ofReal (coinDens y) = C.indicator (fun _ => (1 : ENNReal)) y := by
    have he : y ∈ C ↔ (0 ≤ y 0 ∧ y 0 ≤ 1 ∧ 0 ≤ y 1 ∧ y 1 ≤ 1) := by
      change (∀ i, 0 ≤ y i) ∧ (∀ i, y i ≤ 1) ↔ _
      simp only [Fin.forall_fin_two]
      tauto
    simp [Set.indicator, he, coinDens, apply_ite ENNReal.ofReal]
  simp only [intE2, h]
  rw [lintegral_indicator hc, setLIntegral_one]
  rw [show volume C = volume S from
    (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage hs.nullMeasurableSet]
  simp [S, Real.volume_Icc_pi]

end SqueezeSense
end

-- BrGaussian
section
open MeasureTheory
open scoped FourierTransform Real RealInnerProductSpace
namespace SqueezeSense.BrPhase

lemma phaseFourier (f : E2 → ℂ) (ξ : E2) :
    𝓕 f ξ = ∫ y, phase y ξ * f y := by
  change VectorFourier.fourierIntegral 𝐞 volume (innerₗ E2) f ξ = _
  rw [Real.vector_fourierIntegral_eq_integral_exp_smul]
  rfl

lemma phase_norm (y ξ : E2) : ‖phase y ξ‖ = 1 := wave_norm _
lemma phase_continuous (ξ : E2) : Continuous (fun y => phase y ξ) := by
  unfold phase wave
  fun_prop

lemma shift_continuous {r : ℕ} (w : Fin r → E2) (η : Fin r → Bool) : Continuous (shift w η) := by
  unfold shift
  fun_prop

lemma gaussFourier (v : ℝ) (hv : 0 < v) (ξ : E2) :
    𝓕 (fun y : E2 => (g2 0 v y : ℂ)) ξ =
      ↑(Real.exp (-(2 * Real.pi ^ 2 * v) * ‖ξ‖^2)) := by
  let b : ℂ := ↑((2*v)⁻¹)
  have hb : 0 < b.re := by simp only [b, Complex.ofReal_re]; positivity
  have he (x : E2) : (g2 0 v x : ℂ) =
      ↑((2*Real.pi*v)⁻¹) * Complex.exp (-b * ↑‖x‖^2) := by
    simp only [g2, sub_zero, Complex.ofReal_mul, Complex.ofReal_exp]
    push_cast
    unfold b
    push_cast
    ring_nf
  simp_rw [he]
  rw [phaseFourier]
  simp_rw [mul_left_comm (phase _ _) (↑((2*Real.pi*v)⁻¹) : ℂ)]
  rw [integral_const_mul, ← phaseFourier, fourier_gaussian_innerProductSpace hb,
    Complex.ofReal_exp]
  have hdim : ((Module.finrank ℝ E2 : ℂ) / 2) = 1 := by
    simp [E2, finrank_euclideanSpace]
  rw [hdim, Complex.cpow_one, ← mul_assoc]
  have hx : ((↑((2*Real.pi*v)⁻¹)) : ℂ) * (↑Real.pi / b) = 1 := by
    have hv' : (v:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv.ne'
    have hp' : (Real.pi:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    unfold b
    push_cast
    field_simp
  rw [hx, one_mul]
  congr 1
  unfold b
  push_cast
  rw [div_inv_eq_mul]
  ring

lemma phase_gauss (μ : E2) (v : ℝ) (hv : 0 < v) (ξ : E2) :
    (∫ y, phase y ξ * (g2 μ v y : ℂ)) =
      phase μ ξ * ↑(Real.exp (-(2 * Real.pi ^ 2 * v) * ‖ξ‖ ^ 2)) := by
  rw [← gaussFourier _ hv, phaseFourier, ← integral_const_mul]
  rw [← integral_add_right_eq_self (fun y => phase y ξ * (g2 μ v y : ℂ)) μ]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [phase, inner_add_left, mul_add, wave_add, g2, add_sub_cancel_right, sub_zero]
  ring

lemma gauss_norm_one (μ : E2) (v : ℝ) (hv : 0 < v) :
    (∫ y, ‖g2 μ v y‖) = 1 := by
  have he (y : E2) : ‖g2 μ v y‖ = g2 μ v y := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by unfold g2; positivity)]
  have hc : Continuous (g2 μ v) := by unfold g2; fun_prop
  simp_rw [he]
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y =>
    show 0 ≤ g2 μ v y by unfold g2; positivity) hc.aestronglyMeasurable]
  simpa only [intE2, ENNReal.toReal_one] using congrArg ENNReal.toReal (gauss_total μ v hv)

lemma gi (μ : E2) (v : ℝ) (hv : 0 < v) : Integrable (g2 μ v) volume := by
  have hc : Continuous (g2 μ v) := by unfold g2; fun_prop
  by_contra h
  have hx := integral_undef (mt (integrable_norm_iff hc.aestronglyMeasurable).mp h)
  rw [gauss_norm_one μ v hv] at hx
  exact one_ne_zero hx
end SqueezeSense.BrPhase
end

-- GaussDensity
section
namespace SqueezeSense
open MeasureTheory ProbabilityTheory
open scoped Real RealInnerProductSpace

/-- The density used by simplified observations gives precisely the isotropic
Gaussian law with the indicated variance per coordinate. -/
theorem g2_measure (u : E2) (v : ℝ) (hv : 0 < v) :
    volume.withDensity (fun y => ENNReal.ofReal (g2 u v y)) =
      multivariateGaussian u (v • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  have hprob : IsProbabilityMeasure
      (volume.withDensity (fun y => ENNReal.ofReal (g2 u v y))) := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact gauss_total u v hv
  have hm : Measurable (fun y => ENNReal.ofReal (g2 u v y)) := by unfold g2; fun_prop
  apply Measure.ext_of_charFun
  funext t
  let ξ := (-1/(2*π)) • t
  have hp (x : E2) : Complex.exp (↑⟪x,t⟫ * Complex.I) = BrPhase.phase x ξ := by
    simp only [BrPhase.phase, BrPhase.wave, ξ, real_inner_smul_right]
    have he : -2 * π * (-1 / (2 * π) * ⟪x,t⟫) = ⟪x,t⟫ := by
      field_simp
    rw [he]
  have ht : -(2 * π ^ 2 * v) * ‖ξ‖ ^ 2 = -(v * ‖t‖ ^ 2)/2 := by
    rw [show ξ = (-1/(2*π)) • t from rfl, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs]
    field_simp
  have hn : t.ofLp ⬝ᵥ t.ofLp = ‖t‖^2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rw [charFun_apply, integral_withDensity_eq_integral_toReal_smul hm
    (ae_of_all _ fun y => ENNReal.ofReal_lt_top), charFun_multivariateGaussian
      (Matrix.PosSemidef.one.smul hv.le)]
  have he (y : E2) : (ENNReal.ofReal (g2 u v y)).toReal •
      Complex.exp (↑⟪y,t⟫ * Complex.I) = BrPhase.phase y ξ * (g2 u v y : ℂ) := by
    rw [hp, Complex.real_smul, ENNReal.toReal_ofReal (by unfold g2; positivity), mul_comm]
  simp_rw [he]
  rw [BrPhase.phase_gauss u v hv, ht, ← hp, real_inner_comm t u, Complex.ofReal_exp,
    ← Complex.exp_add, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, hn, smul_eq_mul]
  push_cast
  rw [sub_eq_add_neg, neg_div]

theorem g2_lintegral (u : E2) (v : ℝ) (hv : 0 < v) {g : E2 → ENNReal} (hg : Measurable g) :
    intE2 (fun y => ENNReal.ofReal (g2 u v y) * g y) =
      ∫⁻ y, g y ∂multivariateGaussian u (v • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  rw [← g2_measure u v hv, lintegral_withDensity_eq_lintegral_mul _ (by unfold g2; fun_prop) hg]
  rfl

end SqueezeSense
end

-- CoinKernel
section
namespace SqueezeSense
open MeasureTheory ProbabilityTheory Set
open scoped unitInterval

private theorem coin_uniform :
    MeasurePreserving (fun y : E2 => projIcc 0 1 zero_le_one (y 0)) coinLaw volume := by
  let p : E2 → ℝ × ℝ := fun y => (y 0, y 1)
  have hp : MeasurePreserving p volume volume :=
    (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
  have hs : MeasurableSet I := measurableSet_Icc
  have he : coinLaw = volume.restrict (p ⁻¹' (I ×ˢ I)) := by
    unfold coinLaw
    congr 1
    ext y
    change 0 ≤ y 0 ∧ y 0 ≤ 1 ∧ 0 ≤ y 1 ∧ y 1 ≤ 1 ↔
      (0 ≤ y 0 ∧ y 0 ≤ 1) ∧ 0 ≤ y 1 ∧ y 1 ≤ 1
    tauto
  have hp' := hp.restrict_preimage (hs.prod hs)
  rw [← he, Measure.volume_eq_prod, ← Measure.prod_restrict] at hp'
  have hf : MeasurePreserving Prod.fst
      ((volume.restrict I).prod (volume.restrict I)) (volume.restrict I) := by
    constructor
    · exact measurable_fst
    · rw [Measure.map_fst_prod, Measure.restrict_apply_univ,
        show volume I = 1 by simp [unitInterval, Real.volume_Icc], one_smul]
  have hproj : MeasurePreserving (projIcc 0 1 zero_le_one) (volume.restrict I) volume := by
    refine ⟨continuous_projIcc.measurable, ?_⟩
    rw [← unitInterval.measurePreserving_coe.map_eq, Measure.map_map
      continuous_projIcc.measurable measurable_subtype_coe]
    have h : projIcc 0 1 zero_le_one ∘ ((↑) : I → ℝ) = id :=
      funext fun x => projIcc_of_mem _ x.property
    rw [h, Measure.map_id]
  exact hproj.comp (hf.comp hp')

/-- One independent coin draw suffices for a jointly measurable realization
of any Markov postprocessing of a two-dimensional observation. -/
theorem coin_kernel (κ : Kernel E2 E2) [IsMarkovKernel κ] :
    ∃ f : E2 × E2 → E2, Measurable f ∧ ∀ x, coinLaw.map (fun y => f (x,y)) = κ x := by
  obtain ⟨g,hg,h⟩ := κ.exists_measurable_map_eq_unitInterval
  let u := fun y : E2 => projIcc 0 1 zero_le_one (y 0)
  have hu : MeasurePreserving u coinLaw volume := coin_uniform
  refine ⟨fun p => g p.1 (u p.2),
    hg.comp (measurable_fst.prodMk (hu.measurable.comp measurable_snd)), fun x => ?_⟩
  have hx : Measurable (g x) := hg.comp (measurable_const.prodMk measurable_id)
  rw [← h x, ← hu.map_eq, Measure.map_map hx hu.measurable]
  rfl

end SqueezeSense
end

-- GaussSegments
section
namespace SqueezeSense
open MeasureTheory ProbabilityTheory

private theorem iso_conv (u w : E2) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (multivariateGaussian u (a • (1 : Matrix (Fin 2) (Fin 2) ℝ))).conv
      (multivariateGaussian w (b • (1 : Matrix (Fin 2) (Fin 2) ℝ))) =
    multivariateGaussian (u+w) ((a+b) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_conv, charFun_multivariateGaussian (Matrix.PosSemidef.one.smul ha),
    charFun_multivariateGaussian (Matrix.PosSemidef.one.smul hb),
    charFun_multivariateGaussian (Matrix.PosSemidef.one.smul (add_nonneg ha hb)),
    ← Complex.exp_add, inner_add_right, add_smul, Matrix.add_mulVec, dotProduct_add,
    Complex.ofReal_add, Complex.ofReal_add]
  congr 1
  ring

/-- Expectation of a function of the sum of independent two-dimensional
observations with means in the given list. -/
noncomputable def segmentEval (v : ℝ) : List E2 → (E2 → ENNReal) → ENNReal
  | [], g => g 0
  | u :: us, g => intE2 fun y =>
      ENNReal.ofReal (g2 u v y) * segmentEval v us (fun x => g (y + x))

theorem segmentEval_eq {v : ℝ} (hv : 0 < v) (us : List E2) {g : E2 → ENNReal}
    (hg : Measurable g) :
    segmentEval v us g = ∫⁻ y, g y ∂multivariateGaussian us.sum
      (((us.length : ℝ) * v) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  induction us generalizing g with
  | nil =>
    have he : multivariateGaussian (0 : E2) (0 : Matrix (Fin 2) (Fin 2) ℝ) =
        Measure.dirac 0 := by
      apply Measure.ext_of_charFun
      funext t
      rw [charFun_multivariateGaussian Matrix.PosSemidef.zero, charFun_dirac]
      simp
    simp [he, segmentEval, lintegral_dirac]
  | cons u us ih =>
    have hm (y : E2) : Measurable (fun x => g (y + x)) := hg.comp (by fun_prop)
    have hn : (↑(u :: us).length : ℝ) * v = v + us.length * v := by
      simp
      ring
    rw [segmentEval, List.sum_cons, hn, ← iso_conv _ _ hv.le (by positivity),
      Measure.lintegral_conv hg]
    simp_rw [fun y => ih (hm y)]
    apply g2_lintegral _ _ hv
    exact Measurable.lintegral_prod_right (hg.comp (by fun_prop :
      Measurable (fun p : E2 × E2 => p.1 + p.2)))

theorem coin_lintegral (g : E2 → ENNReal) :
    intE2 (fun c => ENNReal.ofReal (coinDens c) * g c) = ∫⁻ c, g c ∂coinLaw := by
  let S := {y : E2 | 0 ≤ y 0 ∧ y 0 ≤ 1 ∧ 0 ≤ y 1 ∧ y 1 ≤ 1}
  have hs : MeasurableSet S := by unfold S; measurability
  have h (c : E2) : ENNReal.ofReal (coinDens c) * g c = S.indicator g c := by
    simp [Set.indicator, coinDens, S, apply_ite ENNReal.ofReal, ite_mul]
  simp_rw [intE2, h]
  exact lintegral_indicator hs g

/-- A single, signal-independent postprocessing kernel implements either
measurement given an isotropic observation of the signal-dependent mean. -/
private theorem generic_outcome_kernel (sig : (ℕ → ℝ) → ℝ → ℝ) {z : ℝ} (hz : 1 ≤ z) (e : GaussExp) (he : e.ValidSq z) (t : ℝ)
    (v : ℝ) (hv : 0 ≤ v) (hv' : v ≤ 1 / (2*z^2)) (d : E2) (u : (ℕ → ℝ) → E2)
    (hm : ∀ m, WithLp.toLp 2 (e.outMean t (sig m)) = d + u m) :
    ∃ κ : Kernel E2 E2, IsMarkovKernel κ ∧ ∀ m : ℕ → ℝ,
      (multivariateGaussian (u m) (v • (1 : Matrix (Fin 2) (Fin 2) ℝ))).bind κ =
        e.outcome t (sig m) := by
  obtain ⟨W,hW,hmin⟩ := step_cov hz e he
  let V := v • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hV : V.PosSemidef := Matrix.PosSemidef.one.smul hv
  have hWV : ((1/2:ℝ) • W - V).PosSemidef := by
    have h := (hmin.smul (show (0:ℝ) ≤ 1/2 by norm_num)).add
      ((Matrix.PosSemidef.one (n := Fin 2) (R := ℝ)).smul (sub_nonneg.mpr hv'))
    rw [smul_sub, smul_smul, show (1/2:ℝ) * (1/z^2) = 1/(2*z^2) by ring,
      sub_smul, sub_add_sub_cancel] at h
    exact h
  cases hc : e.meas with
  | seeded ν θ w =>
    have hparam := he.2.2.2.2.2.2
    rw [hc] at hparam
    have hseed : ((1/2:ℝ) • (W + covOf ν θ w) - V).PosSemidef := by
      rw [smul_add, ← sub_add_eq_add_sub]
      exact hWV.add ((covOf_psd hparam.1 hparam.2).smul (by norm_num))
    obtain ⟨κ, hκ, hbind⟩ := add_gaussian_kernel d V _ hV hseed
    refine ⟨κ, hκ, fun m => ?_⟩
    simp only [GaussExp.outcome, hc, hW, hm]
    exact hbind (u m)
  | homodyne θ =>
    obtain ⟨κ, hκ, hbind⟩ := hom_gaussian_kernel d V W hV hWV θ
    refine ⟨κ, hκ, fun m => ?_⟩
    have hm' : e.outMean t (sig m) = (d + u m).ofLp :=
      congrArg WithLp.ofLp (hm m)
    simp only [GaussExp.outcome, hc, hW, hm']
    exact hbind (u m)

/-- Any decomposition of the signal-dependent mean into at most five
segments can be realized by successive noisy observations and a single coin
draw. The deterministic postprocessing is common to every signal. -/
theorem outcome_segments (sig : (ℕ → ℝ) → ℝ → ℝ) {z : ℝ} (hz : 1 ≤ z) (e : GaussExp) (he : e.ValidSq z) (t : ℝ)
    (d : E2) (us : (ℕ → ℝ) → List E2) (k : ℕ) (hk : k ≤ 5)
    (hlen : ∀ m, (us m).length = k)
    (hm : ∀ m, WithLp.toLp 2 (e.outMean t (sig m)) = d + (us m).sum) :
    ∃ f : E2 × E2 → E2, Measurable f ∧ ∀ m : ℕ → ℝ, ∀ g : E2 → ENNReal, Measurable g →
      segmentEval (vz z) (us m) (fun x =>
        intE2 fun c => ENNReal.ofReal (coinDens c) * g (f (x,c))) =
      ∫⁻ y, g y ∂e.outcome t (sig m) := by
  have hv : 0 < vz z := by unfold vz; positivity
  have hb : (k : ℝ) * vz z ≤ 1 / (2 * z ^ 2) := by
    have heq : 5 * vz z = 1 / (2 * z ^ 2) := by
      unfold vz
      field_simp
      ring
    rw [← heq]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hv.le
  obtain ⟨κ,hκ,hbind⟩ := generic_outcome_kernel sig hz e he t (k * vz z) (by positivity) hb d
    (fun m => (us m).sum) hm
  obtain ⟨f,hf,hmap⟩ := coin_kernel κ
  refine ⟨f, hf, fun m g hg => ?_⟩
  have hcoin (x : E2) :
      intE2 (fun c => ENNReal.ofReal (coinDens c) * g (f (x,c))) = ∫⁻ y, g y ∂κ x := by
    rw [coin_lintegral (fun c => g (f (x,c))), ← hmap x,
      lintegral_map (g := fun y => f (x,y)) hg (hf.comp (measurable_const.prodMk measurable_id))]
  simp_rw [hcoin]
  rw [segmentEval_eq hv _ (g := fun x => ∫⁻ y, g y ∂κ x) ((Measure.measurable_lintegral hg).comp κ.measurable),
    hlen, ← hbind m, Measure.lintegral_bind κ.measurable.aemeasurable hg.aemeasurable]

end SqueezeSense
end

-- MoveCont
section
namespace SqueezeSense

private theorem response_cont {f g : SignalVec → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun m => vec2 (f m) (g m)) := by
  unfold vec2
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
    (f := fun m => ![f m, g m]) ?_
  apply continuous_pi
  intro i
  fin_cases i
  · exact hf
  · exact hg

theorem Move.continuous {T : ℕ} {t u : ℝ} {M : Response} (h : Move T t u M) :
    Continuous M := by
  cases h <;> apply response_cont <;> fun_prop

theorem Move.lt {T : ℕ} {t u : ℝ} {M : Response} (h : Move T t u M) (hT : 1 ≤ T) :
    t < u := by
  cases h with
  | part _ _ _ _ _ _ htu => exact htu
  | cells => exact Nat.cast_lt.mpr (by omega)
  | blocks => exact Nat.cast_lt.mpr (Nat.mul_lt_mul_of_pos_right (by omega) hT)

theorem Move.le {T : ℕ} {t u : ℝ} {M : Response} (h : Move T t u M) (hT : 1 ≤ T) :
    t ≤ u := (h.lt hT).le

theorem Moves.le {T : ℕ} {t u : ℝ} {ms : List Response} (hs : Moves T t u ms) (hT : 1 ≤ T) :
    t ≤ u := by
  induction hs with
  | nil => exact le_rfl
  | cons h _ ih => exact (h.le hT).trans ih

end SqueezeSense
end

-- StrategyMoves
section
namespace SqueezeSense
open MeasureTheory

/-- The continuation is jointly measurable in the current accumulated
observation and the signal, even before the remaining moves are performed. -/
theorem Moves.measurable_segment {T : ℕ} {t u : ℝ} {ms : List Response}
    (hs : Moves T t u ms) (v : ℝ) {F : E2 × SignalVec → ENNReal} (hF : Measurable F) :
    Measurable (fun p : E2 × SignalVec =>
      segmentEval v (ms.map (fun M => M p.2)) (fun x => F (p.1 + x, p.2))) := by
  induction hs with
  | nil =>
    simpa only [List.map_nil, segmentEval, add_zero] using hF
  | @cons t u w M ms hM _ ih =>
    simp only [List.map_cons, segmentEval, intE2, ← add_assoc]
    apply Measurable.lintegral_prod_right
    have hG : Continuous (fun q : (E2 × SignalVec) × E2 =>
        g2 (M q.1.2) v q.2) := by
      unfold g2
      have hc : Continuous (fun q : (E2 × SignalVec) × E2 => M q.1.2) :=
        hM.continuous.comp (continuous_snd.comp continuous_fst)
      exact continuous_const.mul
        ((((continuous_snd.sub hc).norm.pow 2).neg.div_const _).rexp)
    exact hG.measurable.ennreal_ofReal.mul
      (ih.comp (show Measurable (fun q : (E2 × SignalVec) × E2 =>
        (q.1.1 + q.2, q.1.2)) by fun_prop))

theorem strategy_moves {α : Type} {T : ℕ} {z D t u : ℝ} {ms : List Response}
    (hT : 1 ≤ T) (hs : Moves T t u ms) (hu : u ≤ D) (V : E2 → Pay α)
    (hm : ∀ g, Measurable (fun p : E2 × SignalVec => V p.1 g p.2))
    (hV : ∀ y, Strategy T z D u (V y)) :
    Strategy T z D t (fun g m =>
      segmentEval (vz z) (ms.map (fun M => M m)) (fun x => V x g m)) := by
  induction hs generalizing V with
  | nil =>
    simp only [List.map_nil, segmentEval]
    exact hV 0
  | @cons t u w M ms hM hms ih =>
    let W : E2 → Pay α := fun y g m =>
      segmentEval (vz z) (ms.map (fun N => N m)) (fun x => V (y + x) g m)
    refine Strategy.sense hM ((hms.le hT).trans hu) W ?_ ?_
    · exact fun g => hms.measurable_segment (vz z) (hm g)
    · intro y
      refine ih hu (fun x => V (y + x)) ?_ (fun x => hV (y + x))
      exact fun g => (hm g).comp
        (show Measurable (fun p : E2 × SignalVec => (y + p.1, p.2)) by fun_prop)

end SqueezeSense
end

-- MoveCells
section
namespace SqueezeSense
namespace MoveCells

lemma coeff {x : E2} (h : ‖x‖ ≤ 1) : x 0 ^ 2 + x 1 ^ 2 ≤ 1 := by
  have hs : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
  simpa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs] using hs

lemma sum_cells (f : ℕ → E2) (i d : ℕ) :
    ∑ n ∈ Finset.Ico i (i+d), f n = ∑ j : Fin d, f (i+j) := by
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  exact (Fin.sum_univ_eq_sum_range (fun n => f (i+n)) d).symm

lemma sum_blocks (f : ℕ → E2) (k T d : ℕ) :
    ∑ n ∈ Finset.Ico (k*T) ((k+d)*T), f n =
      ∑ i : Fin d, ∑ j : Fin T, f ((k+i)*T+j) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hlo : k*T ≤ (k+d)*T := Nat.mul_le_mul_right T (by omega)
    have hhi : (k+d)*T ≤ (k+d.succ)*T := Nat.mul_le_mul_right T (by omega)
    rw [← Finset.sum_Ico_consecutive f hlo hhi, ih, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ← Nat.add_assoc, Nat.succ_eq_add_one,
      Nat.add_mul (k+d) 1 T, one_mul, sum_cells]

end MoveCells

open MoveCells

theorem move_cells {T : ℕ} (_hT : 1 ≤ T) (W : ℕ → E2) (hW : ∀ i, ‖W i‖ ≤ 1)
    (k i j : ℕ) (hi : k*T ≤ i) (hij : i < j) (hj : j ≤ (k+1)*T) :
    Move T i j (fun m => ∑ n ∈ Finset.Ico i j, m n • W n) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hij.le
  simp_rw [sum_cells]
  by_cases hd : d = 1
  · subst d
    have hn : Real.sqrt (W i 0 ^ 2 + W i 1 ^ 2) ≤ ((i+1:ℕ):ℝ) - i := by
      simpa [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs] using hW i
    have h := Move.part (T := T) i i ((i+1:ℕ):ℝ) _ _ le_rfl
      (by exact_mod_cast hij) le_rfl hn
    convert h using 1
    funext m
    ext j
    fin_cases j <;> simp [vec2]
  · have h := Move.cells (T := T) k i d (fun u => W (i+u) 0) (fun u => W (i+u) 1)
      hi (by omega) hj (fun _ => coeff (hW _))
    convert h using 1
    funext m
    ext j
    change (EuclideanSpace.proj j : E2 →L[ℝ] ℝ) (∑ u : Fin d, m (i+u) • W (i+u)) = _
    rw [map_sum]
    fin_cases j <;> simp [vec2, EuclideanSpace.proj, PiLp.proj_apply, mul_comm]

theorem move_blocks {T : ℕ} (hT : 1 ≤ T) (W : ℕ → E2) (hW : ∀ i, ‖W i‖ ≤ 1)
    (k l : ℕ) (hkl : k < l) :
    Move T ((k*T:ℕ):ℝ) ((l*T:ℕ):ℝ) (fun m => ∑ n ∈ Finset.Ico (k*T) (l*T), m n • W n) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hkl.le
  by_cases hd : d = 1
  · subst d
    exact move_cells hT W hW k _ _ le_rfl (Nat.mul_lt_mul_of_pos_right hkl hT) le_rfl
  · simp_rw [sum_blocks]
    have h := Move.blocks (T := T) k d (fun i j => W ((k+i)*T+j) 0)
      (fun i j => W ((k+i)*T+j) 1) (by omega) (fun _ _ => coeff (hW _))
    convert h using 1
    funext m
    ext j
    change (EuclideanSpace.proj j : E2 →L[ℝ] ℝ)
      (∑ i : Fin d, ∑ u : Fin T, m ((k+i)*T+u) • W ((k+i)*T+u)) = _
    simp only [map_sum]
    fin_cases j <;> simp [vec2, EuclideanSpace.proj, PiLp.proj_apply, mul_comm]

end SqueezeSense
end

-- ShortMoves
section
namespace SqueezeSense
namespace ShortMoves

private def Span (T : ℕ) (W : ℕ → E2) (t u : ℝ) (i j n : ℕ) : Prop :=
  ∃ ms : List Response, Moves T t u ms ∧ ms.length ≤ n ∧
    ∀ m : SignalVec, (ms.map (fun M => M m)).sum = ∑ x ∈ Finset.Ico i j, m x • W x

variable {T : ℕ} {W : ℕ → E2} {t u v : ℝ} {i j k a b : ℕ}

private theorem append {ms ns : List Response} (h : Moves T t u ms) (g : Moves T u v ns) :
    Moves T t v (ms ++ ns) := by
  induction h with
  | nil => exact g
  | cons hm _ ih => exact .cons hm (ih g)

private theorem Span.trans (h : Span T W t u i j a) (g : Span T W u v j k b)
    (hij : i ≤ j) (hjk : j ≤ k) : Span T W t v i k (a+b) := by
  obtain ⟨ms, hm, ha, hs⟩ := h
  obtain ⟨ns, hn, hb, ht⟩ := g
  refine ⟨ms ++ ns, append hm hn, by rw [List.length_append]; omega, fun m => ?_⟩
  rw [List.map_append, List.sum_append, hs, ht, Finset.sum_Ico_consecutive _ hij hjk]

private theorem single (h : Move T t u (fun m => ∑ x ∈ Finset.Ico i j, m x • W x)) :
    Span T W t u i j 1 :=
  ⟨[_], .cons h (.nil u), le_rfl, by simp⟩

private theorem empty (T : ℕ) (W : ℕ → E2) (i n : ℕ) : Span T W i i i i n :=
  ⟨[], .nil i, Nat.zero_le _, by simp⟩

private theorem piece (T : ℕ) (i : ℕ) (t u : ℝ) (hit : (i:ℝ) ≤ t) (htu : t < u)
    (hui : u ≤ ((i+1 : ℕ):ℝ)) (hW : ‖W i‖ ≤ u - t) :
    Span T W t u i (i+1) 1 := by
  apply single
  have he : (fun m : SignalVec => ∑ x ∈ Finset.Ico i (i+1), m x • W x) =
      (fun m => vec2 (m i * W i 0) (m i * W i 1)) := by
    funext m
    rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, Finset.sum_range_one, Nat.add_zero]
    ext q
    fin_cases q <;> simp [vec2]
  rw [he]
  apply Move.part i t u _ _ hit htu hui
  simpa [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs] using hW

private theorem full (hT : 1 ≤ T) (W : ℕ → E2) (hW : ∀ i, ‖W i‖ ≤ 1)
    (i j : ℕ) (hij : i ≤ j) : Span T W i j i j 3 := by
  have cells (k i j : ℕ) (hi : k*T ≤ i) (hij : i ≤ j) (hj : j ≤ (k+1)*T) :
      Span T W i j i j 1 := by
    rcases hij.eq_or_lt with rfl | h
    · exact empty T W _ _
    · exact single (move_cells hT W hW k i j hi h hj)
  have blocks (k l : ℕ) (hkl : k ≤ l) :
      Span T W ((k*T:ℕ):ℝ) ((l*T:ℕ):ℝ) (k*T) (l*T) 1 := by
    rcases hkl.eq_or_lt with rfl | h
    · exact empty T W _ _
    · exact single (move_blocks hT W hW k l h)
  let k := i / T
  let l := j / T
  have hi : k * T ≤ i := Nat.div_mul_le_self _ _
  have hi' : i ≤ (k+1) * T := by rw [Nat.add_mul, Nat.one_mul]; exact (Nat.lt_div_mul_add hT).le
  have hj : l * T ≤ j := Nat.div_mul_le_self _ _
  have hj' : j ≤ (l+1) * T := by rw [Nat.add_mul, Nat.one_mul]; exact (Nat.lt_div_mul_add hT).le
  rcases (show k ≤ l from Nat.div_le_div_right hij).eq_or_lt with he | hkl
  · rw [← he] at hj'
    obtain ⟨ms, hm, hn, hs⟩ := cells k i j hi hij hj'
    exact ⟨ms, hm, by omega, hs⟩
  · have hmid := Nat.mul_le_mul_right T hkl
    have h₁ := cells k i _ hi hi' le_rfl
    have h₂ := blocks (k+1) l hkl
    have h₃ := cells l _ j le_rfl hj hj'
    exact (h₁.trans h₂ hi' hmid).trans h₃ (hi'.trans hmid) hj

private theorem window (hT : 1 ≤ T) (ht : 0 ≤ t) (htu : t < u)
    (W : ℕ → E2) (hW : ∀ i, ‖W i‖ ≤ max 0 (min u ((i:ℝ)+1) - max t (i:ℝ))) :
    Span T W t u ⌊t⌋₊ ⌈u⌉₊ 5 := by
  let i := ⌊t⌋₊
  let j := ⌈u⌉₊ - 1
  have hit : (i:ℝ) ≤ t := Nat.floor_le ht
  have hi : t < ((i+1:ℕ):ℝ) := by rw [Nat.cast_add_one]; exact Nat.lt_floor_add_one _
  have hne : ⌈u⌉₊ ≠ 0 := Nat.ne_of_gt (Nat.ceil_pos.mpr (ht.trans_lt htu))
  have hj : (j:ℝ) < u := ((Nat.ceil_eq_iff hne).mp rfl).1
  have hej : ⌈u⌉₊ = j+1 := by unfold j; omega
  have hu : u ≤ ((j+1:ℕ):ℝ) := by rw [← hej]; exact Nat.le_ceil _
  have hij : i ≤ j := by
    have : i < j+1 := Nat.cast_lt.mp (hit.trans_lt (htu.trans_le hu))
    omega
  rw [hej]
  change Span T W t u i (j+1) 5
  rcases hij.eq_or_lt with he | he
  · rw [← he] at hu ⊢
    have hw : ‖W i‖ ≤ u-t := by
      refine (hW i).trans ?_
      exact max_le (sub_nonneg.mpr htu.le)
        (sub_le_sub (min_le_left _ _) (le_max_left _ _))
    obtain ⟨ms, hm, hn, hs⟩ := piece T i t u hit htu hu hw
    exact ⟨ms, hm, by omega, hs⟩
  · have h₁ := piece (W := W) T i t _ hit hi le_rfl (by
      refine (hW i).trans ?_
      rw [Nat.cast_add_one] at hi ⊢
      exact max_le (sub_nonneg.mpr hi.le)
        (sub_le_sub (min_le_right _ _) (le_max_left _ _)))
    have h₂ := full hT W (fun n => (hW n).trans
      (max_le zero_le_one (by linarith [min_le_right u ((n:ℝ)+1), le_max_right t (n:ℝ)])))
      (i+1) j he
    have h₃ := piece (W := W) T j _ u le_rfl hj hu (by
      refine (hW j).trans ?_
      exact max_le (sub_nonneg.mpr hj.le)
        (sub_le_sub (min_le_left _ _) (le_max_right _ _)))
    exact (h₁.trans h₂ (by omega) he).trans h₃ he.le (by omega)

end ShortMoves

/-- At most two partial cells, two runs of whole cells and one run of
complete blocks cover an arbitrary sensing window. The associated responses
sum to the original mean for every step signal. -/
theorem short_moves {T : ℕ} (hT : 1 ≤ T) {t u : ℝ} (ht : 0 ≤ t) (htu : t ≤ u)
    {N : ℕ} (hN : u ≤ N) (w : Fin N → E2)
    (hw : ∀ i, ‖w i‖ ≤ max 0 (min u ((i.val:ℝ)+1) - max t (i.val:ℝ))) :
    ∃ ms : List ((ℕ → ℝ) → E2), Moves T t u ms ∧ ms.length ≤ 5 ∧
      ∀ m : ℕ → ℝ, (ms.map (fun M => M m)).sum = ∑ i, m i.val • w i := by
  rcases htu.eq_or_lt with rfl | htu
  · refine ⟨[], .nil t, Nat.zero_le _, fun m => ?_⟩
    have h (i : Fin N) : w i = 0 := by
      apply norm_le_zero_iff.mp
      refine (hw i).trans (max_le le_rfl ?_)
      exact sub_nonpos.mpr ((min_le_left _ _).trans (le_max_left _ _))
    simp [h]
  let W (i : ℕ) := if h : i < N then w ⟨i,h⟩ else 0
  have hW (i : ℕ) : ‖W i‖ ≤ max 0 (min u ((i:ℝ)+1) - max t (i:ℝ)) := by
    unfold W
    split
    · exact hw _
    · rw [norm_zero]; exact le_max_left _ _
  obtain ⟨ms, hm, hl, he⟩ := ShortMoves.window hT ht htu W hW
  refine ⟨ms, hm, hl, fun m => ?_⟩
  rw [he]
  have hs : Finset.Ico ⌊t⌋₊ ⌈u⌉₊ ⊆ Finset.range N := by
    intro i hi
    exact Finset.mem_range.mpr ((Finset.mem_Ico.mp hi).2.trans_le (Nat.ceil_le.mpr hN))
  rw [Finset.sum_subset hs, ← Fin.sum_univ_eq_sum_range (fun i => m i • W i)]
  · simp [W]
  · intro i _ hi
    have h₀ : W i = 0 := by
      apply norm_le_zero_iff.mp
      refine (hW i).trans (max_le le_rfl (sub_nonpos.mpr ?_))
      by_cases h : ⌊t⌋₊ ≤ i
      · have h' : ⌈u⌉₊ ≤ i := le_of_not_gt fun he => hi (Finset.mem_Ico.mpr ⟨h, he⟩)
        exact (min_le_left _ _).trans ((Nat.ceil_le.mp h').trans (le_max_right _ _))
      · have h' : i+1 ≤ ⌊t⌋₊ := Nat.lt_of_not_ge h
        have hc : (i:ℝ)+1 ≤ t := by
          rw [← Nat.cast_add_one]
          exact (Nat.cast_le.mpr h').trans (Nat.floor_le ht)
        exact (min_le_right _ _).trans (hc.trans (le_max_left _ _))
    rw [h₀, smul_zero]

end SqueezeSense
end

-- PulseCont
section
open MeasureTheory Filter Topology
namespace SqueezeSense

namespace PulseCont

variable {φ : ℝ → ℝ}

private theorem cont_interval (hφ : IsPulseShape φ) (a b : ℝ) :
    Continuous fun m : ℕ → ℝ => ∫ x in a..b, pulsedSig φ m x := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max a b)
  have h (m : ℕ → ℝ) :
      (∫ x in a..b, pulsedSig φ m x) =
        ∑ i ∈ Finset.range n, m i * ∫ x in a..b, φ (x-i) := by
    have hi (i : ℕ) (_ : i ∈ Finset.range n) :
        IntervalIntegrable (fun x : ℝ => m i * φ (x-i)) volume a b :=
      (continuous_const.mul (hφ.1.comp (continuous_id.sub continuous_const))).intervalIntegrable _ _
    simp only [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_finsetSum hi]
    refine intervalIntegral.integral_congr fun x hx => ?_
    apply tsum_eq_sum
    intro i hni
    have hx' : x ≤ max a b := hx.2
    have hin : (n:ℝ) ≤ i := Nat.cast_le.mpr (not_lt.mp (mt Finset.mem_range.mpr hni))
    exact mul_eq_zero_of_right _ (hφ.2.1 _ (fun he =>
      ((hx'.trans_lt hn).trans_le hin).not_ge (sub_nonneg.mp he.1)))
  simp_rw [h]
  fun_prop

private theorem cont_vec {f : (ℕ → ℝ) → ℝ} (hf : Continuous f) :
    Continuous fun m => ![f m, (0 : ℝ)] := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp <;> first | exact hf | exact continuous_const

private theorem cont_evolve (hφ : IsPulseShape φ) (t : ℝ) (cs : List Ctrl) (prev : ℝ)
    (μ : (ℕ → ℝ) → Fin 2 → ℝ) (hμ : Continuous μ) (R : Matrix (Fin 2) (Fin 2) ℝ) :
    ∃ p : ℝ, (∀ m, (GaussExp.evolveAux (pulsedSig φ m) t cs prev (μ m) R).1 = p) ∧
      Continuous fun m => (GaussExp.evolveAux (pulsedSig φ m) t cs prev (μ m) R).2.1 := by
  induction cs generalizing prev μ R with
  | nil => exact ⟨prev, fun _ => rfl, hμ⟩
  | cons c cs ih =>
    simp only [GaussExp.evolveAux]
    apply ih
    exact (continuous_const.matrix_mulVec (hμ.add (cont_vec (cont_interval hφ _ _)))).add
      continuous_const

theorem cont_outMean (hφ : IsPulseShape φ) (e : GaussExp) (t : ℝ) :
    Continuous fun m => (WithLp.toLp 2 (e.outMean t (pulsedSig φ m)) : E2) := by
  obtain ⟨p,hp,hc⟩ := cont_evolve hφ t e.ctrls 0 (fun _ => e.mean0) continuous_const 1
  simp only [GaussExp.outMean, hp]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
    (hc.add (cont_vec (cont_interval hφ _ _)))

private theorem lower (μ : Measure E2) (f : (ℕ → ℝ) → E2 → ENNReal)
    (hm : ∀ m, Measurable (f m)) (hc : ∀ y, Continuous fun m => f m y)
    (m : ℕ → ℝ) (b : ENNReal) (hb : b < ∫⁻ y, f m y ∂μ) :
    ∀ᶠ m' in 𝓝 m, b < ∫⁻ y, f m' y ∂μ := by
  refine eventually_lt_of_lt_liminf ?_
  have h (y : E2) : liminf (fun m' => f m' y) (𝓝 m) = f m y :=
    (hc y).continuousAt.tendsto.liminf_eq
  exact hb.trans_le (by simpa only [h] using lintegral_liminf_le (μ := μ) (u := 𝓝 m) hm)

/-- Apply Fatou's lemma both to a bounded payoff and to its complement.
The densities can vary with the parameter, provided they have unit mass. -/
private theorem weighted (μ : Measure E2)
    (w f : (ℕ → ℝ) → E2 → ENNReal) (hw : ∀ m, Measurable (w m))
    (hcw : ∀ y, Continuous fun m => w m y) (hfin : ∀ m y, w m y ≠ ⊤)
    (ht : ∀ m, (∫⁻ y, w m y ∂μ) = 1)
    (hf : ∀ m, Measurable (f m)) (hcf : ∀ y, Continuous fun m => f m y)
    (h1 : ∀ m y, f m y ≤ 1) :
    (Continuous fun m => ∫⁻ y, w m y * f m y ∂μ) ∧
      ∀ m, (∫⁻ y, w m y * f m y ∂μ) ≤ 1 := by
  let A := fun m y => w m y * f m y
  let B := fun m y => w m y * (1 - f m y)
  have hA (m) : Measurable (A m) := (hw m).mul (hf m)
  have hB (m) : Measurable (B m) := (hw m).mul (measurable_const.sub (hf m))
  have hCA (y) : Continuous (fun m => A m y) :=
    (hcw y).ennreal_mul (hcf y) (fun m => Or.inr (ne_top_of_le_ne_top ENNReal.one_ne_top (h1 m y)))
      (fun m => Or.inr (hfin m y))
  have hCB (y) : Continuous (fun m => B m y) :=
    (hcw y).ennreal_mul ((ENNReal.continuous_sub_left ENNReal.one_ne_top).comp (hcf y))
      (fun _ => Or.inr (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self))
      (fun m => Or.inr (hfin m y))
  have he (m) : (∫⁻ y, A m y ∂μ) + (∫⁻ y, B m y ∂μ) = 1 := by
    rw [← lintegral_add_left (hA m)]
    simp only [A, B, ← mul_add, add_tsub_cancel_of_le (h1 m _), mul_one, ht]
  have ha (m) : (∫⁻ y, A m y ∂μ) ≤ 1 := (le_self_add).trans (he m).le
  refine ⟨continuous_iff_continuousAt.mpr fun m => ?_, ha⟩
  apply tendsto_order.mpr
  refine ⟨lower μ A hA hCA m, fun b hb => ?_⟩
  by_cases hb' : b ≤ 1
  · have hbfin := ne_top_of_le_ne_top ENNReal.one_ne_top hb'
    have hB1 : (∫⁻ y, B m y ∂μ) ≤ 1 := (le_add_self).trans (he m).le
    have hl : 1 - b < ∫⁻ y, B m y ∂μ := by
      rw [ENNReal.sub_lt_iff_lt_left hbfin hb', ← he m]
      exact ENNReal.add_lt_add_right (ne_top_of_le_ne_top ENNReal.one_ne_top hB1) hb
    filter_upwards [lower μ B hB hCB m _ hl] with m' hm'
    have h := (ENNReal.sub_lt_iff_lt_left hbfin hb').mp hm'
    rw [← he m'] at h
    exact lt_of_add_lt_add_right h
  · exact Eventually.of_forall (fun m' => (ha m').trans_lt (not_le.mp hb'))

private lemma pulse_coin_prob : IsProbabilityMeasure coinLaw := by
  have he := coin_lintegral (fun _ => 1)
  simp only [mul_one, coin_total, lintegral_const, one_mul] at he
  exact ⟨he.symm⟩

private theorem coin (f : (ℕ → ℝ) → E2 → ENNReal)
    (hf : ∀ m, Measurable (f m)) (hc : ∀ y, Continuous fun m => f m y)
    (h1 : ∀ m y, f m y ≤ 1) :
    (Continuous fun m => ∫⁻ y, f m y ∂coinLaw) ∧
      ∀ m, (∫⁻ y, f m y ∂coinLaw) ≤ 1 := by
  let := pulse_coin_prob
  simpa only [one_mul] using weighted coinLaw (fun _ _ => 1) f
    (fun _ => measurable_const) (fun _ => continuous_const) (fun _ _ => ENNReal.one_ne_top)
    (by simp) hf hc h1

private theorem experiment {z : ℝ} (hφ : IsPulseShape φ) (hz : 1 ≤ z)
    (e : GaussExp) (he : e.ValidSq z) (t : ℝ)
    (f : (ℕ → ℝ) → E2 → ENNReal)
    (hf : ∀ m, Measurable (f m)) (hc : ∀ y, Continuous fun m => f m y)
    (h1 : ∀ m y, f m y ≤ 1) :
    (Continuous fun m => ∫⁻ y, f m y ∂e.outcome t (pulsedSig φ m)) ∧
      ∀ m, (∫⁻ y, f m y ∂e.outcome t (pulsedSig φ m)) ≤ 1 := by
  let := pulse_coin_prob
  let u := fun m => (WithLp.toLp 2 (e.outMean t (pulsedSig φ m)) : E2)
  have hu : Continuous u := cont_outMean hφ e t
  obtain ⟨d, hd, heq⟩ := outcome_segments (pulsedSig φ) hz e he t 0 (fun m => [u m]) 1
    (by norm_num) (fun _ => rfl) (fun _ => by simp [u])
  let w := fun m y => ENNReal.ofReal (g2 (u m) (vz z) y)
  let F := fun m x => ∫⁻ c, f m (d (x,c)) ∂coinLaw
  have hm (m) : Measurable (F m) := Measurable.lintegral_prod_right ((hf m).comp hd)
  have hF (x) : (Continuous fun m => F m x) ∧ ∀ m, F m x ≤ 1 := by
    apply coin (fun m c => f m (d (x,c)))
    · exact fun m => (hf m).comp (hd.comp (measurable_const.prodMk measurable_id))
    · exact fun c => hc _
    · exact fun m c => h1 _ _
  have hv : 0 < vz z := by unfold vz; positivity
  have hmw (m) : Measurable (w m) := by unfold w g2; fun_prop
  have hcw (y) : Continuous fun m => w m y := by
    apply ENNReal.continuous_ofReal.comp (f := fun m => g2 (u m) (vz z) y)
    unfold g2
    fun_prop
  have he' (m) : (∫⁻ y, f m y ∂e.outcome t (pulsedSig φ m)) =
      ∫⁻ x, w m x * F m x := by
    rw [← heq m _ (hf m)]
    simp only [segmentEval, add_zero, coin_lintegral]
    rfl
  simp_rw [he']
  exact weighted volume w F hmw hcw (fun _ _ => ENNReal.ofReal_ne_top)
    (fun m => gauss_total _ _ hv) hm (fun x => (hF x).1) (fun m x => (hF x).2 m)

private theorem tree {α : Type} {z S t : ℝ} (hφ : IsPulseShape φ) (hz : 1 ≤ z)
    {G : GTree α} (hG : G.Valid z S t) (hm : G.Meas) (g : α → Bool) :
    (Continuous fun m => G.acc (pulsedSig φ m) ({a | g a = true}.indicator 1) t) ∧
      ∀ m, G.acc (pulsedSig φ m) ({a | g a = true}.indicator 1) t ≤ 1 := by
  let p : α → ENNReal := {a | g a = true}.indicator 1
  induction hm generalizing t with
  | stop a =>
    refine ⟨continuous_const, fun m => ?_⟩
    cases h : g a <;> simp [GTree.acc, Set.indicator, h]
  | coin N _ hN ih =>
    rw [GTree.Valid] at hG
    exact coin (fun m y => (N y).acc (pulsedSig φ m) p t)
      (fun m => hN _ _ _) (fun y => (ih y (hG y)).1) (fun m y => (ih y (hG y)).2 m)
  | exp e N _ hN ih =>
    rw [GTree.Valid] at hG
    exact experiment hφ hz e hG.1 t (fun m y => (N y).acc (pulsedSig φ m) p (t+e.dur))
      (fun m => hN _ _ _) (fun y => (ih y (hG.2.2 y)).1) (fun m y => (ih y (hG.2.2 y)).2 m)

end PulseCont

/-- Continuity in the pulse amplitudes for every measurable adaptive Gaussian protocol. -/
theorem pulse_acc_cont {α : Type} {z S t : ℝ} {φ : ℝ → ℝ} (hφ : IsPulseShape φ)
    (hz : 1 ≤ z) (_ht : 0 ≤ t) {G : GTree α} (hG : G.Valid z S t) (hm : G.Meas)
    (g : α → Bool) :
    Continuous (fun m => G.acc (pulsedSig φ m) ({a | g a = true}.indicator 1) t) :=
  (PulseCont.tree hφ hz hG hm g).1

end SqueezeSense
end

-- PulseTime
section
namespace SqueezeSense
open MeasureTheory Set

/-- Cumulative area of the pulse train of unit amplitudes. -/
noncomputable def pulseTime (φ : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x in (0:ℝ)..t, pulsedSig φ (fun _ => 1) x

namespace PulseTime

variable {φ : ℝ → ℝ}

private theorem continuous_train (hφ : IsPulseShape φ) (m : ℕ → ℝ) :
    Continuous (pulsedSig φ m) := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨n,hn⟩ := exists_nat_gt x
  have hc : Continuous (fun t : ℝ => ∑ i ∈ Finset.range n, m i * φ (t-i)) :=
    continuous_finsetSum _ fun i _ =>
      continuous_const.mul (hφ.1.comp (continuous_id.sub continuous_const))
  apply (hc.continuousAt (x := x)).congr_of_eventuallyEq
  filter_upwards [gt_mem_nhds hn] with t ht
  unfold pulsedSig
  apply tsum_eq_sum
  intro i hi
  have hin : (n:ℝ) ≤ i := Nat.cast_le.mpr (not_lt.mp (mt Finset.mem_range.mpr hi))
  exact mul_eq_zero_of_right _ (hφ.2.1 _ (fun h => (ht.trans_le hin).not_ge (sub_nonneg.mp h.1)))

private theorem on_cell (hφ : IsPulseShape φ) (m : ℕ → ℝ) {i : ℕ} {x : ℝ}
    (h1 : (i:ℝ) < x) (h2 : x < (i:ℝ)+1) : pulsedSig φ m x = m i * φ (x-i) := by
  refine tsum_eq_single i fun j hji => mul_eq_zero_of_right _ (hφ.2.1 _ ?_)
  rintro ⟨ha,hb⟩
  rcases hji.lt_or_gt with h | h
  · have : (j:ℝ)+1 ≤ i := by exact_mod_cast h
    linarith
  · have : (i:ℝ)+1 ≤ j := by exact_mod_cast h
    linarith

private theorem train_nonneg (hφ : IsPulseShape φ) (x : ℝ) :
    0 ≤ pulsedSig φ (fun _ => 1) x := by
  refine tsum_nonneg (fun i => mul_nonneg zero_le_one ?_)
  by_cases h : x - i ∈ Icc (0:ℝ) 1
  · have hcl := (isClosed_le (continuous_const (y := (0:ℝ))) hφ.1).closure_subset_iff.mpr
      (show Ioo (0:ℝ) 1 ⊆ {t | 0 ≤ φ t} from fun t ht => (hφ.2.2.1 t ht).le)
    rw [closure_Ioo zero_ne_one] at hcl
    exact hcl h
  · exact (hφ.2.1 _ h).ge

private theorem sub (hφ : IsPulseShape φ) (b a : ℝ) :
    pulseTime φ b - pulseTime φ a = ∫ x in a..b, pulsedSig φ (fun _ => 1) x :=
  intervalIntegral.integral_interval_sub_left
    ((continuous_train hφ _).intervalIntegrable _ _)
    ((continuous_train hφ _).intervalIntegrable _ _)

end PulseTime
open PulseTime

theorem pulseTime_mono {φ : ℝ → ℝ} (hφ : IsPulseShape φ) : Monotone (pulseTime φ) := by
  intro a b hab
  rw [← sub_nonneg, PulseTime.sub hφ]
  exact intervalIntegral.integral_nonneg hab fun x _ => train_nonneg hφ x

theorem pulseTime_strict {φ : ℝ → ℝ} (hφ : IsPulseShape φ) :
    StrictMonoOn (pulseTime φ) (Ici 0) := by
  intro a ha b _ hab
  rw [← sub_pos, PulseTime.sub hφ]
  refine intervalIntegral.integral_pos hab (continuous_train hφ _).continuousOn
    (fun x _ => train_nonneg hφ x) ?_
  obtain ⟨x,h1,h2⟩ := exists_between (lt_min hab (Nat.lt_floor_add_one a))
  obtain ⟨hxb,hxi⟩ := lt_min_iff.mp h2
  refine ⟨x, ⟨h1.le,hxb.le⟩, ?_⟩
  have hix := (Nat.floor_le (show 0 ≤ a from ha)).trans_lt h1
  rw [on_cell hφ _ hix hxi, one_mul]
  exact hφ.2.2.1 _ ⟨sub_pos.mpr hix, by linarith⟩

theorem pulseTime_nat {φ : ℝ → ℝ} (hφ : IsPulseShape φ) (i : ℕ) :
    pulseTime φ i = i := by
  induction i with
  | zero => simp [pulseTime]
  | succ i ih =>
    rw [Nat.cast_succ, ← sub_eq_iff_eq_add']
    have he : (∫ x in (i:ℝ)..((i:ℝ)+1), pulsedSig φ (fun _ => 1) x) = 1 := by
      calc
        _ = ∫ x in (i:ℝ)..((i:ℝ)+1), φ (x-i) := by
          refine intervalIntegral.integral_congr_Ioo_of_le (by linarith) (fun x hx => ?_)
          rw [on_cell hφ _ hx.1 hx.2, one_mul]
        _ = 1 := by
          rw [intervalIntegral.integral_comp_sub_right, sub_self, add_sub_cancel_left, hφ.2.2.2]
    simpa only [ih] using (PulseTime.sub hφ (i+1) i).trans he

namespace PulseTime

variable {φ : ℝ → ℝ}

private theorem cell_integrals (hφ : IsPulseShape φ) (m : ℕ → ℝ) (i : ℕ)
    {b : ℝ} (hl : (i:ℝ) ≤ b) (hr : b ≤ (i:ℝ)+1) :
    IntervalIntegrable (stepSig m) volume (i:ℝ) (pulseTime φ b) ∧
    (∫ x in (i:ℝ)..b, pulsedSig φ m x) = ∫ x in (i:ℝ)..pulseTime φ b, stepSig m x := by
  have h1 : (i:ℝ) ≤ pulseTime φ b := (pulseTime_nat hφ i).symm.le.trans (pulseTime_mono hφ hl)
  have h2 : pulseTime φ b ≤ (i:ℝ)+1 := by
    simpa only [Nat.cast_succ] using (pulseTime_mono hφ
      (show b ≤ ((i+1:ℕ):ℝ) by simpa using hr)).trans (pulseTime_nat hφ _).le
  have hstep : EqOn (stepSig m) (fun _ => m i) (Ioo (i:ℝ) (pulseTime φ b)) := by
    intro x hx
    have hx' := (Nat.cast_nonneg _).trans hx.1.le
    rw [stepSig, if_pos hx', (Nat.floor_eq_iff hx').mpr ⟨hx.1.le,hx.2.trans_le h2⟩]
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le h1]
    exact (integrableOn_const (C := m i) (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)).congr_fun
      hstep.symm measurableSet_Ioo
  · rw [intervalIntegral.integral_congr_Ioo_of_le h1 hstep,
      intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    conv_rhs => rhs; rhs; rw [← pulseTime_nat hφ i]
    rw [PulseTime.sub hφ, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_Ioo_of_le hl fun x hx => ?_
    rw [on_cell hφ m hx.1 (hx.2.trans_le hr), on_cell hφ _ hx.1 (hx.2.trans_le hr), one_mul]

private def PrefixEq (φ : ℝ → ℝ) (m : ℕ → ℝ) (t : ℝ) : Prop :=
  IntervalIntegrable (stepSig m) volume 0 (pulseTime φ t) ∧
  (∫ x in (0:ℝ)..t, pulsedSig φ m x) = ∫ x in (0:ℝ)..pulseTime φ t, stepSig m x

private theorem extend (hφ : IsPulseShape φ) (m : ℕ → ℝ) (i : ℕ) (hi : PrefixEq φ m i)
    {b : ℝ} (hl : (i:ℝ) ≤ b) (hr : b ≤ (i:ℝ)+1) : PrefixEq φ m b := by
  unfold PrefixEq at hi
  rw [pulseTime_nat hφ] at hi
  obtain ⟨hs,he⟩ := cell_integrals hφ m i hl hr
  refine ⟨hi.1.trans hs, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals hi.1 hs, ← hi.2, ← he,
    intervalIntegral.integral_add_adjacent_intervals
      ((continuous_train hφ _).intervalIntegrable _ _)
      ((continuous_train hφ _).intervalIntegrable _ _)]

private theorem primitive (hφ : IsPulseShape φ) (m : ℕ → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    PrefixEq φ m a := by
  have hn : ∀ n : ℕ, PrefixEq φ m n := by
    intro n
    induction n with
    | zero => simp [PrefixEq, pulseTime]
    | succ i ih =>
      rw [Nat.cast_succ]
      exact extend hφ m i ih (by linarith) le_rfl
  exact extend hφ m _ (hn ⌊a⌋₊) (Nat.floor_le ha) (Nat.lt_floor_add_one a).le

end PulseTime

/-- The change of clock converts every nonnegative-time pulse integral to the
corresponding integral of the piecewise constant signal. -/
theorem pulseTime_integral {φ : ℝ → ℝ} (hφ : IsPulseShape φ) (m : ℕ → ℝ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (∫ x in a..b, pulsedSig φ m x) = ∫ x in pulseTime φ a..pulseTime φ b, stepSig m x := by
  obtain ⟨ha',hae⟩ := primitive hφ m ha
  obtain ⟨hb',hbe⟩ := primitive hφ m hb
  rw [← intervalIntegral.integral_interval_sub_left hb' ha', ← hae, ← hbe,
    intervalIntegral.integral_interval_sub_left
      ((continuous_train hφ _).intervalIntegrable _ _)
      ((continuous_train hφ _).intervalIntegrable _ _)]

end SqueezeSense
end

-- StepMean
section
namespace SqueezeSense
open MeasureTheory Set
namespace StepMean

/-- Length of the part of the sensing window in a given unit cell. -/
private noncomputable def width (a b : ℝ) (j : ℕ) :=
  max 0 (min b ((j:ℝ) + 1) - max a (j:ℝ))

private theorem width_add {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (j : ℕ) :
    width a c j = width a b j + width b c j := by
  unfold width
  grind

private theorem interval_step {a b : ℝ} {k N : ℕ} (hk : k = 0 ∨ (k:ℝ) ≤ a)
    (hab : a ≤ b) (hN : b ≤ ((k+N:ℕ) : ℝ)) (m : ℕ → ℝ) :
    (∫ x in a..b, stepSig m x) = ∑ i : Fin N, m (k+i.val) * width a b (k+i.val) := by
  let F (i : Fin N) := (Ico ((k+i.val:ℕ):ℝ) (((k+i.val:ℕ):ℝ)+1)).indicator
    (fun _ : ℝ => m (k+i.val))
  have h : EqOn (stepSig m) (fun x => ∑ i, F i x) (Ico a b) := by
    intro x hx
    change stepSig m x = ∑ i, F i x
    by_cases hx0 : 0 ≤ x
    · have h1 : k ≤ ⌊x⌋₊ := by
        rcases hk with rfl|hk
        · exact Nat.zero_le _
        · exact Nat.le_floor (hk.trans hx.1)
      have h2 : ⌊x⌋₊ < k + N := (Nat.floor_lt hx0).mpr (hx.2.trans_le hN)
      let i : Fin N := ⟨⌊x⌋₊ - k, by omega⟩
      have hi : ⌊x⌋₊ = k + i.val := by dsimp [i]; omega
      rw [stepSig, if_pos hx0, Finset.sum_eq_single i]
      · rw [hi]
        symm
        apply indicator_of_mem
        exact (Nat.floor_eq_iff hx0).mp hi
      · intro j _ hji
        apply indicator_of_notMem
        intro h
        exact hji (Fin.ext (Nat.add_left_cancel (((Nat.floor_eq_iff hx0).mpr h).symm.trans hi)))
      · simp
    · rw [stepSig, if_neg hx0]
      symm
      refine Finset.sum_eq_zero fun i _ => indicator_of_notMem (fun h => hx0 ?_) _
      exact (Nat.cast_nonneg _).trans h.1
  have hint (i : Fin N) (_ : i ∈ Finset.univ) :
      Integrable (F i) (volume.restrict (Ico a b)) :=
    (integrableOn_const (C := m (k+i.val)) (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)).indicator measurableSet_Ico
  rw [intervalIntegral.integral_of_le hab, ← integral_Ico_eq_integral_Ioc,
    setIntegral_congr_fun measurableSet_Ico h, integral_finsetSum _ hint]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp [F]
  rw [setIntegral_indicator measurableSet_Ico, Ico_inter_Ico, setIntegral_const,
    Real.volume_real_Ico, smul_eq_mul, mul_comm, width, max_comm 0]

private theorem norm_rot (θ : ℝ) (x : E2) :
    ‖Matrix.toLpLin 2 2 (rot θ) x‖ = ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Matrix.toLpLin_apply]
  congr 1
  simp [rot, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Real.norm_eq_abs]
  linear_combination (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2) * Real.sin_sq_add_cos_sq θ

private theorem shift_norm {x : ℝ} (hx : 0 ≤ x) :
    ‖x • vec2 1 0‖ = x := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hx]
  simp [vec2, EuclideanSpace.norm_eq, Fin.sum_univ_two]

private theorem shift_expand (x : ℝ) :
    WithLp.toLp 2 ![x, (0:ℝ)] = x • vec2 1 0 := by
  ext i
  fin_cases i <;> simp [vec2]

private def Rep (k N : ℕ) (a b : ℝ) (μ : (ℕ → ℝ) → Fin 2 → ℝ) : Prop :=
  ∃ (u : E2) (w : Fin N → E2), (∀ i, ‖w i‖ ≤ width a b (k+i.val)) ∧
    ∀ m : ℕ → ℝ, WithLp.toLp 2 (μ m) = u + ∑ i, m (k+i.val) • w i

private theorem drift {k N : ℕ} {a b c : ℝ} (hk : k = 0 ∨ (k:ℝ) ≤ a)
    (hab : a ≤ b) (hbc : b ≤ c) (hN : c ≤ ((k+N:ℕ) : ℝ))
    {μ : (ℕ → ℝ) → Fin 2 → ℝ} (hμ : Rep k N a b μ) :
    Rep k N a c (fun m => μ m + ![∫ x in b..c, stepSig m x, 0]) := by
  obtain ⟨u, w, hw, hm⟩ := hμ
  refine ⟨u, fun i => w i + width b c (k+i.val) • vec2 1 0, ?_, ?_⟩
  · intro i
    rw [width_add hab hbc]
    refine (norm_add_le _ _).trans (add_le_add (hw i) (le_of_eq (shift_norm ?_)))
    exact le_max_left _ _
  · intro m
    rw [WithLp.toLp_add, hm, shift_expand, interval_step (hk.imp_right fun h => h.trans hab) hbc hN,
      Finset.sum_smul, add_assoc, ← Finset.sum_add_distrib]
    simp only [mul_smul, smul_add]

private theorem control {k N : ℕ} {a b : ℝ} {μ : (ℕ → ℝ) → Fin 2 → ℝ}
    (hμ : Rep k N a b μ) (c : Ctrl) :
    Rep k N a b (fun m => (rot c.angle).mulVec (μ m) + c.disp) := by
  obtain ⟨u, w, hw, hm⟩ := hμ
  let L := Matrix.toLpLin 2 2 (rot c.angle)
  refine ⟨L u + WithLp.toLp 2 c.disp, fun i => L (w i), ?_, ?_⟩
  · intro i
    exact (norm_rot c.angle _).le.trans (hw i)
  · intro m
    rw [WithLp.toLp_add]
    change L (WithLp.toLp 2 (μ m)) + _ = _
    rw [hm, map_add, map_sum, add_right_comm]
    simp only [map_smul]

private theorem run {k N : ℕ} {t d : ℝ} (hk : k = 0 ∨ (k:ℝ) ≤ t)
    (hN : t+d ≤ ((k+N:ℕ) : ℝ)) (cs : List Ctrl) (p : ℝ)
    (μ : (ℕ → ℝ) → Fin 2 → ℝ) (R : Matrix (Fin 2) (Fin 2) ℝ)
    (hp : 0 ≤ p) (hpd : p ≤ d)
    (hc : ∀ c ∈ cs, p ≤ c.time ∧ c.time ≤ d)
    (hs : cs.Pairwise (fun c c' => c.time ≤ c'.time))
    (hμ : Rep k N t (t+p) μ) :
    Rep k N t (t+d) (fun m =>
      let r := GaussExp.evolveAux (stepSig m) t cs p (μ m) R
      r.2.1 + ![∫ x in (t + r.1)..(t + d), stepSig m x, 0]) := by
  induction cs generalizing p μ R with
  | nil =>
    simp only [GaussExp.evolveAux]
    exact drift hk (le_add_of_nonneg_right hp) (add_le_add_right hpd t) hN hμ
  | cons c cs ih =>
    obtain ⟨hpc,hcd⟩ := hc c List.mem_cons_self
    obtain ⟨hcs,hs'⟩ := List.pairwise_cons.mp hs
    have hμ' := control (drift hk (le_add_of_nonneg_right hp) (add_le_add_right hpc t)
      ((add_le_add_right hcd t).trans hN) hμ) c
    simp only [GaussExp.evolveAux]
    exact ih c.time _ (rot c.angle * R) (hp.trans hpc) hcd
      (fun c' hc' => ⟨hcs c' hc', (hc c' (List.mem_cons_of_mem c hc')).2⟩) hs' hμ'

end StepMean
open StepMean

/-- The response to the step signal is affine in the cells of any enclosing
integer window. Only time spent inside a cell contributes to its coefficient,
even in the presence of intermediate rotations and displacements. -/
theorem step_outMean_shift {e : GaussExp} {z : ℝ} (he : e.ValidSq z) (t : ℝ) (k N : ℕ)
    (hk : k = 0 ∨ (k:ℝ) ≤ t) (hN : t + e.dur ≤ ((k+N:ℕ) : ℝ)) :
    ∃ (μ : E2) (w : Fin N → E2),
      (∀ i, ‖w i‖ ≤ max 0 (min (t + e.dur) (((k+i.val:ℕ):ℝ)+1) - max t ((k+i.val:ℕ):ℝ))) ∧
      ∀ m : ℕ → ℝ, WithLp.toLp 2 (e.outMean t (stepSig m)) =
        μ + ∑ i, m (k+i.val) • w i := by
  apply run hk hN e.ctrls 0 (fun _ => e.mean0) 1 le_rfl he.1.le he.2.2.2.2.1 he.2.2.2.2.2.1
  refine ⟨WithLp.toLp 2 e.mean0, fun _ => 0, fun i => ?_, ?_⟩
  · rw [norm_zero]
    exact le_max_left _ _
  · simp

theorem step_outMean {e : GaussExp} {z : ℝ} (he : e.ValidSq z) (t : ℝ) (N : ℕ)
    (hN : t + e.dur ≤ N) :
    ∃ (μ : E2) (w : Fin N → E2),
      (∀ i, ‖w i‖ ≤ max 0 (min (t + e.dur) ((i.val:ℝ)+1) - max t (i.val:ℝ))) ∧
      ∀ m : ℕ → ℝ, WithLp.toLp 2 (e.outMean t (stepSig m)) = μ + ∑ i, m i.val • w i := by
  simpa only [zero_add] using step_outMean_shift he t 0 N (.inl rfl) (by simpa using hN)

end SqueezeSense
end

-- PulseMean
section
namespace SqueezeSense
namespace PulseMean

/-- All control times are measured relative to the new experiment start. -/
private noncomputable def warp (φ : ℝ → ℝ) (t : ℝ) (c : Ctrl) : Ctrl :=
  { c with time := pulseTime φ (t+c.time) - pulseTime φ t }

private noncomputable def warped (φ : ℝ → ℝ) (t : ℝ) (e : GaussExp) : GaussExp :=
  { e with dur := pulseTime φ (t+e.dur) - pulseTime φ t, ctrls := e.ctrls.map (warp φ t) }

private theorem valid {φ : ℝ → ℝ} (hφ : IsPulseShape φ) {z : ℝ}
    {e : GaussExp} (he : e.ValidSq z) {t : ℝ} (ht : 0 ≤ t) :
    (warped φ t e).ValidSq z := by
  obtain ⟨hd,hν,hs,hz,hct,hpair,hm⟩ := he
  refine ⟨sub_pos.mpr (pulseTime_strict hφ ht (ht.trans (le_add_of_nonneg_right hd.le))
    (lt_add_of_pos_right _ hd)), hν, hs, hz, ?_, ?_, hm⟩
  · intro c hc
    obtain ⟨c,hc',rfl⟩ := List.mem_map.mp hc
    obtain ⟨h0,h1⟩ := hct c hc'
    exact ⟨sub_nonneg.mpr (pulseTime_mono hφ (le_add_of_nonneg_right h0)),
      sub_le_sub (pulseTime_mono hφ (add_le_add_right h1 t)) le_rfl⟩
  · apply List.pairwise_map.mpr
    exact hpair.imp fun h => sub_le_sub (pulseTime_mono hφ (add_le_add_right h t)) le_rfl

private noncomputable def finish (f : ℝ → ℝ) (t d : ℝ) (cs : List Ctrl)
    (p : ℝ) (u : Fin 2 → ℝ) (R : Matrix (Fin 2) (Fin 2) ℝ) : Fin 2 → ℝ :=
  let r := GaussExp.evolveAux f t cs p u R
  r.2.1 + ![∫ s in (t + r.1)..(t + d), f s, 0]

private theorem finish_eq {φ : ℝ → ℝ} (hφ : IsPulseShape φ) (m : ℕ → ℝ)
    {t d : ℝ} (ht : 0 ≤ t) (hd : 0 ≤ d) (cs : List Ctrl) (p : ℝ)
    (u : Fin 2 → ℝ) (R : Matrix (Fin 2) (Fin 2) ℝ)
    (hp : 0 ≤ p) (hc : ∀ c ∈ cs, 0 ≤ c.time) :
    finish (pulsedSig φ m) t d cs p u R =
      finish (stepSig m) (pulseTime φ t) (pulseTime φ (t+d) - pulseTime φ t)
        (cs.map (warp φ t)) (pulseTime φ (t+p) - pulseTime φ t) u R := by
  induction cs generalizing p u R with
  | nil =>
    simp only [finish, GaussExp.evolveAux, List.map_nil, add_sub_cancel,
      pulseTime_integral hφ m (add_nonneg ht hp) (add_nonneg ht hd)]
  | cons c cs ih =>
    have hc0 := hc c List.mem_cons_self
    simp only [finish, GaussExp.evolveAux, List.map_cons, warp, add_sub_cancel,
      pulseTime_integral hφ m (add_nonneg ht hp) (add_nonneg ht hc0)]
    simpa only [finish, add_sub_cancel] using ih c.time
      ((rot c.angle).mulVec
        (u + ![∫ x in pulseTime φ (t+p)..pulseTime φ (t+c.time), stepSig m x, 0]) + c.disp)
      (rot c.angle * R) hc0 (fun c' hc' => hc c' (List.mem_cons_of_mem _ hc'))

private theorem mean_eq {φ : ℝ → ℝ} (hφ : IsPulseShape φ) {z : ℝ}
    {e : GaussExp} (he : e.ValidSq z) {t : ℝ} (ht : 0 ≤ t) (m : ℕ → ℝ) :
    e.outMean t (pulsedSig φ m) = (warped φ t e).outMean (pulseTime φ t) (stepSig m) := by
  have h := finish_eq hφ m ht he.1.le e.ctrls 0 e.mean0 1 le_rfl
    (fun c hc => (he.2.2.2.2.1 c hc).1)
  rw [add_zero, sub_self] at h
  exact h

end PulseMean

/-- In pulse time, the same overlap bounds as for step signals hold. -/
theorem pulse_outMean_of_le {φ : ℝ → ℝ} (hφ : IsPulseShape φ) {e : GaussExp} {z : ℝ}
    (he : e.ValidSq z) (t : ℝ) (N : ℕ) (ht : 0 ≤ t) (hN : pulseTime φ (t + e.dur) ≤ N) :
    ∃ (μ : E2) (w : Fin N → E2),
      (∀ i, ‖w i‖ ≤ max 0 (min (pulseTime φ (t + e.dur)) ((i.val:ℝ)+1) -
        max (pulseTime φ t) (i.val:ℝ))) ∧
      ∀ m : ℕ → ℝ, WithLp.toLp 2 (e.outMean t (pulsedSig φ m)) =
        μ + ∑ i, m i.val • w i := by
  have hend : pulseTime φ t + (PulseMean.warped φ t e).dur = pulseTime φ (t + e.dur) :=
    add_sub_cancel _ _
  obtain ⟨μ,w,hw,hm⟩ := step_outMean (PulseMean.valid hφ he ht) (pulseTime φ t) N (hend.le.trans hN)
  rw [hend] at hw
  refine ⟨μ,w,hw,fun m => ?_⟩
  rw [PulseMean.mean_eq hφ he ht, hm]

theorem pulse_outMean {φ : ℝ → ℝ} (hφ : IsPulseShape φ) {e : GaussExp} {z : ℝ}
    (he : e.ValidSq z) (t : ℝ) (N : ℕ) (ht : 0 ≤ t) (hN : t + e.dur ≤ N) :
    ∃ (μ : E2) (w : Fin N → E2),
      (∀ i, ‖w i‖ ≤ max 0 (min (pulseTime φ (t + e.dur)) ((i.val:ℝ)+1) -
        max (pulseTime φ t) (i.val:ℝ))) ∧
      ∀ m : ℕ → ℝ, WithLp.toLp 2 (e.outMean t (pulsedSig φ m)) =
        μ + ∑ i, m i.val • w i :=
  pulse_outMean_of_le hφ he t N ht ((pulseTime_mono hφ hN).trans (pulseTime_nat hφ N).le)

end SqueezeSense
end

-- PulseStrategy
section
namespace SqueezeSense
open MeasureTheory

namespace PulseStrategy

private theorem post_coin {α : Type} {T : ℕ} {z D u : ℝ} (V : E2 → Pay α)
    (hm : ∀ g, Measurable (fun p : E2 × SignalVec => V p.1 g p.2))
    (hV : ∀ y, Strategy T z D u (V y)) {f : E2 × E2 → E2} (hf : Measurable f) :
    let W : E2 → Pay α := fun x g m =>
      intE2 fun c => ENNReal.ofReal (coinDens c) * V (f (x,c)) g m
    (∀ g, Measurable (fun p : E2 × SignalVec => W p.1 g p.2)) ∧
      ∀ x, Strategy T z D u (W x) := by
  constructor
  · intro g
    let _ : SFinite coinLaw := by unfold coinLaw; infer_instance
    simp only [coin_lintegral]
    apply Measurable.lintegral_prod_right
    exact (hm g).comp (show Measurable (fun p : (E2 × SignalVec) × E2 =>
      (f (p.1.1,p.2), p.1.2)) by fun_prop)
  · intro x
    refine Strategy.coin u (fun c => V (f (x,c))) ?_ (fun c => hV _)
    intro g
    exact (hm g).comp (show Measurable (fun p : E2 × SignalVec =>
      (f (x,p.1), p.2)) by fun_prop)

end PulseStrategy

private theorem score_joint {α : Type} {z S t : ℝ} {φ : ℝ → ℝ} (hφ : IsPulseShape φ)
    (hz : 1 ≤ z) (ht : 0 ≤ t) (next : E2 → GTree α)
    (hG : ∀ y, (next y).Valid z S t) (hm : ∀ y, (next y).Meas)
    (hy : ∀ f g t, Measurable (fun y => (next y).acc f g t)) (g : α → Bool) :
    Measurable (fun p : E2 × SignalVec => score (next p.1) φ t g p.2) := by
  have h := measurable_uncurry_of_continuous_of_measurable
    (u := fun m y => score (next y) φ t g m)
    (fun y => pulse_acc_cont hφ hz ht (hG y) (hm y) g) (fun m => hy _ _ _)
  exact h.comp measurable_swap

/-- A valid adaptive Gaussian protocol can be played in pulse time.
Each experiment uses at most five moves and a single postprocessing coin. -/
theorem pulse_strategy {α : Type} {T : ℕ} (hT : 1 ≤ T) {z S t : ℝ} {φ : ℝ → ℝ}
    (hφ : IsPulseShape φ) (hz : 1 ≤ z) (ht : 0 ≤ t) (N : ℕ) (hN : S ≤ N) (htN : t ≤ N)
    {G : GTree α} (hG : G.Valid z S t) (hm : G.Meas) :
    Strategy T z N (pulseTime φ t) (score G φ t) := by
  have hbound {s : ℝ} (hs : s ≤ N) : pulseTime φ s ≤ N :=
    (pulseTime_mono hφ hs).trans (pulseTime_nat hφ N).le
  induction hm generalizing t with
  | stop a =>
    have he : score (GTree.stop a) φ t = (fun g _ => if g a then 1 else 0) := by
      funext g m
      simp [score, GTree.acc, Set.indicator]
    rw [he]
    exact .stop _ a (hbound htN)
  | coin next hn hy ih =>
    rw [GTree.Valid] at hG
    have he : score (GTree.coin next) φ t = (fun g m =>
        intE2 fun c => ENNReal.ofReal (coinDens c) * score (next c) φ t g m) := by
      funext g m
      rw [coin_lintegral]
      simp only [score, GTree.acc]
    rw [he]
    exact .coin _ (fun c => score (next c) φ t)
      (score_joint hφ hz ht next hG hn hy) (fun c => ih c ht htN (hG c))
  | exp e next hn hy ih =>
    rw [GTree.Valid] at hG
    obtain ⟨he,hu,hnext⟩ := hG
    have hu0 := add_nonneg ht he.1.le
    have huN := hu.trans hN
    have hstart : 0 ≤ pulseTime φ t := by
      simpa using (pulseTime_nat hφ 0).symm.le.trans
        (pulseTime_mono hφ (show ((0:ℕ):ℝ) ≤ t by simpa using ht))
    obtain ⟨d,w,hw,hmean⟩ := pulse_outMean hφ he t N ht huN
    obtain ⟨ms,hs,hl,hsum⟩ := short_moves hT hstart
      (pulseTime_mono hφ (le_add_of_nonneg_right he.1.le)) (hbound huN) w hw
    obtain ⟨f,hf,hsim⟩ := outcome_segments (pulsedSig φ) hz e he t d
      (fun m => ms.map (fun M => M m)) ms.length hl (fun m => List.length_map _)
      (fun m => by rw [hmean, hsum])
    let V : E2 → Pay α := fun y => score (next y) φ (t+e.dur)
    have hV : ∀ y, Strategy T z N (pulseTime φ (t+e.dur)) (V y) :=
      fun y => ih y hu0 huN (hnext y)
    have hjoint := score_joint hφ hz hu0 next hnext hn hy
    obtain ⟨hcoin,hplay⟩ := PulseStrategy.post_coin V hjoint hV hf
    let W : E2 → Pay α := fun x g m =>
      intE2 fun c => ENNReal.ofReal (coinDens c) * V (f (x,c)) g m
    have heq : score (GTree.exp e next) φ t = (fun g m =>
        segmentEval (vz z) (ms.map (fun M => M m)) (fun x => W x g m)) := by
      funext g m
      simp only [score, GTree.acc]
      exact (hsim m (fun y => V y g m) (hy _ _ _)).symm
    rw [heq]
    exact strategy_moves hT hs (hbound huN) W hcoin hplay

end SqueezeSense
end

-- BridgeCan
section
namespace SqueezeSense
open MeasureTheory

/-- At the initial time, unit weights turn the recursive domination statement
into a uniform success bound, for every block law and every decision rule. -/
theorem bridge_of_canF (h : ∀ {α : Type} {T n : ℕ}, 1 ≤ T → ∀ {z : ℝ}, 1 ≤ z →
    ∀ {V : Pay α}, Strategy T z ((n*T:ℕ):ℝ) 0 V → Sim.CanF T n 0 z V) : Bridge := by
  intro T hT z hz φ hφ α S G hG
  let n := ⌈S / T⌉₊
  have hN : S ≤ ((n * T:ℕ):ℝ) := by
    rw [Nat.cast_mul, ← div_le_iff₀ (by positivity : (0:ℝ) < T)]
    exact Nat.le_ceil _
  have hplay : Strategy T z ((n*T:ℕ):ℝ) 0 (score G φ 0) := by
    have h0 : pulseTime φ 0 = 0 := by simpa using pulseTime_nat hφ 0
    simpa only [h0] using pulse_strategy hT hφ hz le_rfl (n*T) hN (by positivity) hG.1 hG.2.1
  obtain ⟨P, hP⟩ := h hT hz hplay
  refine ⟨P.F, P.valid, fun q good => ?_⟩
  let _ : SFinite (blockSignal T q) := by unfold blockSignal; infer_instance
  simpa only [Sim.Full.eval, one_mul, score, success, FTree.runProb, FTree.leafLaw] using
    hP (blockSignal T q) (fun _ => 1) measurable_const good

end SqueezeSense
end

-- Ready
section
namespace SqueezeSense.Sim
structure Ready {α : Type} (T n : ℕ) (t z : ℝ) (V : Pay α) : Prop where
  full : ∀ k, k ≤ n → t = ((k*T:ℕ):ℝ) → CanF T n k z V
  block : ∀ k i, k < n → k*T < i → i ≤ (k+1)*T → t = (i:ℝ) → CanB T n k i z V
  cell : ∀ k i, k < n → k*T ≤ i → i < (k+1)*T → (i:ℝ) < t → t ≤ ((i+1:ℕ):ℝ) →
    CanU T n k i t z V
end SqueezeSense.Sim
end

-- CanLift
section
namespace SqueezeSense.Sim
open MeasureTheory

private lemma lift_weight (w : ENNReal) (x y : ℝ) :
    w * ENNReal.ofReal x * ENNReal.ofReal y ≤ w * ENNReal.ofReal (x * y) := by
  by_cases hx : 0 ≤ x
  · rw [ENNReal.ofReal_mul hx, mul_assoc]
  · simp [ENNReal.ofReal_of_nonpos (le_of_not_ge hx)]

theorem canF_of_B {α : Type} {T n k : ℕ} {z : ℝ} {V : Pay α}
    (hk : k < n) (h : CanB T n k (k*T) z V) : CanF T n k z V := by
  obtain ⟨P,hP⟩ := h
  refine ⟨⟨.block P.B (fun l => (P.next l).F),
    ⟨hk, P.valid, fun l => (P.next l).valid⟩⟩, ?_⟩
  intro μ _ w hw g
  refine (hP μ w hw g).trans ?_
  simp only [Block.eval, Full.eval, FTree.runI, FTree.dens, FTree.ansInd, FTree.ans]
  refine (lower_runT P.B).mono fun l => (lower_runF (P.next l).F).mono fun r => ?_
  exact mul_le_mul_left (lintegral_mono fun m => lift_weight (w m) _ _) _

theorem canB_of_U {α : Type} {T n k i : ℕ} {z : ℝ} {V : Pay α}
    (hi : i < (k+1)*T) (h : CanU T n k i (i : ℝ) z V) : CanB T n k i z V := by
  obtain ⟨P,hP⟩ := h
  let N : List TOut → Full α T n (k+1) := fun l => match l with
    | .inr ys :: r => (P.next ys).next r
    | _ => (P.next []).next []
  refine ⟨⟨.unit P.U (fun ys => (P.next ys).B),
    ⟨hi, P.valid, fun ys => (P.next ys).valid⟩, N⟩, ?_⟩
  intro μ _ w hw g
  refine (hP μ w hw g).trans ?_
  simp only [Cell.eval, Block.eval, TTree.runI, TTree.dens, N, Full.eval]
  refine (lower_runU P.U).mono fun ys => (lower_runT (P.next ys).B).mono fun r =>
    (lower_runF ((P.next ys).next r).F).mono fun l => ?_
  exact mul_le_mul_left (lintegral_mono fun m =>
    mul_le_mul_left (lift_weight (w m) _ _) _) _

end SqueezeSense.Sim
end

-- CanWin
section
namespace SqueezeSense.Sim
open MeasureTheory
variable {α : Type} {V : E2 → Pay α} {J : E2 → Obj α}

private theorem wins_kernel (K : E2 → SignalVec → ENNReal)
    (hk : Measurable (fun p : E2 × SignalVec => K p.1 p.2))
    (hm : Joint V) (hw : ∀ y, Wins (J y) (V y)) :
    Wins (fun μ w g => intE2 fun y => J y μ (fun m => w m * K y m) g)
      (fun g m => intE2 fun y => K y m * V y g m) := by
  intro μ _ w h g
  have hh : Measurable (Function.uncurry (fun y m => w m * K y m * V y g m)) :=
    ((h.comp measurable_snd).mul hk).mul (hm g)
  have hk' (y : E2) : Measurable (fun m => K y m) :=
    hk.comp (measurable_const.prodMk measurable_id)
  unfold intE2
  have hs (m : SignalVec) :
      w m * (∫⁻ y, K y m * V y g m) = ∫⁻ y, w m * K y m * V y g m := by
    simp only [mul_assoc]
    exact (lintegral_const_mul _ (show Measurable fun y => K y m * V y g m from
      (hk.comp (measurable_id.prodMk measurable_const)).mul
        ((hm g).comp (measurable_id.prodMk measurable_const)))).symm
  simp_rw [hs]
  rw [← lintegral_lintegral_swap hh.aemeasurable]
  exact lintegral_mono fun y => hw y μ _ (h.mul (hk' y)) g

theorem wins_coin (hm : Joint V) (hw : ∀ y, Wins (J y) (V y)) :
    Wins (fun μ w g => intE2 fun y => J y μ
      (fun m => w m * ENNReal.ofReal (coinDens y)) g) (flipCoin V) := by
  apply wins_kernel (fun y _ => ENNReal.ofReal (coinDens y)) _ hm hw
  have hm' (i : Fin 2) : Measurable fun y : E2 => y i :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) i).measurable
  have h : Measurable coinDens := by
    unfold coinDens
    exact Measurable.ite ((measurableSet_le measurable_const (hm' 0)).inter
      ((measurableSet_le (hm' 0) measurable_const).inter
        ((measurableSet_le measurable_const (hm' 1)).inter
          (measurableSet_le (hm' 1) measurable_const)))) measurable_const measurable_const
  exact (h.comp measurable_fst).ennreal_ofReal

theorem wins_obs (z : ℝ) (M : Response) (hc : Continuous M)
    (hm : Joint V) (hw : ∀ y, Wins (J y) (V y)) :
    Wins (fun μ w g => intE2 fun y => J y μ
      (fun m => w m * ENNReal.ofReal (g2 (M m) (vz z) y)) g) (obs z M V) := by
  apply wins_kernel (fun y m => ENNReal.ofReal (g2 (M m) (vz z) y)) _ hm hw
  unfold g2
  exact (continuous_const.mul
    ((((continuous_fst.sub (hc.comp continuous_snd)).norm.pow 2).neg.div_const _).rexp)).measurable.ennreal_ofReal
end SqueezeSense.Sim
end

-- CanBlock
section
namespace SqueezeSense.Sim
open MeasureTheory
variable {α : Type} {T n k i τ : ℕ} {z : ℝ}

theorem canB_end {V : Pay α} (h : CanF T n (k+1) z V) :
    CanB T n k ((k+1)*T) z V := by
  obtain ⟨P,hP⟩ := h
  refine ⟨⟨.leaf, rfl, fun _ => P⟩, ?_⟩
  intro μ _ w hw g
  simpa [Block.eval, TTree.runI, TTree.dens] using hP μ w hw g

private def prependCells (a b : Fin τ → ℝ) (hτ : 2 ≤ τ) (hu : i+τ ≤ (k+1)*T)
    (hn : k < n) (hab : ∀ j, a j ^ 2 + b j ^ 2 ≤ 1)
    (P : E2 → Block α T n k (i+τ)) : Block α T n k i where
  B := .cond2 τ a b fun y => (P y).B
  valid := ⟨hτ, hu, hab, Or.inl (Nat.cast_le.mpr (hu.trans (Nat.mul_le_mul_right T hn))),
    fun y => (P y).valid⟩
  next := fun l => match l with
    | .inl y :: rest => (P y).next rest
    | _ => (P 0).next []

private lemma prependCells_eval (a b : Fin τ → ℝ) (hτ : 2 ≤ τ) (hu : i+τ ≤ (k+1)*T)
    (hn : k < n) (hab : ∀ j, a j ^ 2 + b j ^ 2 ≤ 1)
    (P : E2 → Block α T n k (i+τ)) :
    (prependCells a b hτ hu hn hab P).eval z = fun μ w g => intE2 fun y =>
      (P y).eval z μ (fun m => w m * ENNReal.ofReal
        (g2 (vec2 (∑ j, a j * m (i+j)) (∑ j, b j * m (i+j))) (vz z) y)) g := by
  have hg (x y) : 0 ≤ g2 x (vz z) y := by unfold g2 vz; positivity
  funext μ w g
  simp only [prependCells, Block.eval, TTree.runI, TTree.dens,
    ENNReal.ofReal_mul (hg _ _), mul_assoc]

private lemma continuous_cells (a b : Fin τ → ℝ) (i : ℕ) : Continuous
    (fun m : SignalVec => vec2 (∑ j, a j * m (i+j)) (∑ j, b j * m (i+j))) := by
  unfold vec2
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
    (f := fun m : SignalVec => ![∑ j, a j * m (i+j), ∑ j, b j * m (i+j)]) ?_
  apply continuous_pi
  intro j
  fin_cases j <;> simp <;> fun_prop

theorem canB_cells {V : E2 → Pay α} (a b : Fin τ → ℝ) (hτ : 2 ≤ τ)
    (hu : i+τ ≤ (k+1)*T) (hn : k < n) (hab : ∀ j, a j ^ 2 + b j ^ 2 ≤ 1)
    (hm : Joint V) (h : ∀ y, CanB T n k (i+τ) z (V y)) :
    CanB T n k i z (obs z (fun m => vec2 (∑ j, a j * m (i+j)) (∑ j, b j * m (i+j))) V) := by
  choose P hP using h
  refine ⟨prependCells a b hτ hu hn hab P, ?_⟩
  rw [prependCells_eval]
  exact wins_obs z _ (continuous_cells a b i) hm hP

theorem canB_coin {V : E2 → Pay α} (hm : Joint V) (h : ∀ y, CanB T n k i z (V y)) :
    CanB T n k i z (flipCoin V) := by
  choose P hP using h
  let Q : Block α T n k i := {
    B := .coin fun y => (P y).B
    valid := fun y => (P y).valid
    next := fun l => match l with
      | .inl y :: rest => (P y).next rest
      | _ => (P 0).next [] }
  have he : Q.eval z = fun μ w g => intE2 fun y =>
      (P y).eval z μ (fun m => w m * ENNReal.ofReal (coinDens y)) g := by
    have hp (y) : 0 ≤ coinDens y := by unfold coinDens; split <;> norm_num
    funext μ w g
    simp only [Q, Block.eval, TTree.runI, TTree.dens, ENNReal.ofReal_mul (hp _), mul_assoc]
  refine ⟨Q, ?_⟩
  rw [he]
  exact wins_coin hm hP

end SqueezeSense.Sim
end

-- CanUnit
section
namespace SqueezeSense.Sim
open MeasureTheory

variable {α : Type} {T n k i : ℕ} {t u z : ℝ}

/-- At the end of a unit cell control returns to the surrounding block. -/
theorem canU_end {V : Pay α} (h : CanB T n k (i+1) z V) :
    CanU T n k i ((i+1:ℕ) : ℝ) z V := by
  obtain ⟨P,hP⟩ := h
  refine ⟨⟨.leaf, rfl, fun _ => P⟩, ?_⟩
  simpa only [Wins, Cell.eval, UTree.runI, UTree.dens, ENNReal.ofReal_one, mul_one] using hP

private def joinPaths (P : E2 → Cell α T n k i u) : List E2 → Block α T n k (i+1)
  | [] => (P 0).next []
  | y :: ys => (P y).next ys

private theorem eval_part (a b : ℝ) (P : E2 → Cell α T n k i u)
    (hv : UTree.Valid ((n*T:ℕ):ℝ) ((i+1:ℕ):ℝ)
      (.exp (u-t) a b fun y => (P y).U) t) :
    (Cell.eval (⟨.exp (u-t) a b (fun y => (P y).U), hv, joinPaths P⟩ :
      Cell α T n k i t) z) = fun μ w g => intE2 fun y =>
        (P y).eval z μ (fun m => w m * ENNReal.ofReal
          (g2 (vec2 (m i * a) (m i * b)) (vz z) y)) g := by
  have hp (d y) : 0 ≤ g2 d (vz z) y := by unfold g2 vz; positivity
  funext μ w g
  simp only [Cell.eval, UTree.runI, UTree.dens, joinPaths,
    ENNReal.ofReal_mul (hp _ _), mul_assoc]

private theorem eval_unit_coin (P : E2 → Cell α T n k i t)
    (hv : UTree.Valid ((n*T:ℕ):ℝ) ((i+1:ℕ):ℝ) (.coin fun y => (P y).U) t) :
    (Cell.eval (⟨.coin (fun y => (P y).U), hv, joinPaths P⟩ : Cell α T n k i t) z) =
      fun μ w g => intE2 fun y =>
        (P y).eval z μ (fun m => w m * ENNReal.ofReal (coinDens y)) g := by
  have hp (y) : 0 ≤ coinDens y := by unfold coinDens; split <;> norm_num
  funext μ w g
  simp only [Cell.eval, UTree.runI, UTree.dens, joinPaths, ENNReal.ofReal_mul (hp _), mul_assoc]

variable {V : E2 → Pay α}

theorem canU_part (a b : ℝ) (htu : t < u) (hu : u ≤ ((i+1:ℕ) : ℝ))
    (hn : u ≤ ((n*T:ℕ) : ℝ)) (hab : Real.sqrt (a^2 + b^2) ≤ u-t)
    (hm : Joint V) (h : ∀ y, CanU T n k i u z (V y)) :
    CanU T n k i t z (obs z (fun m => vec2 (m i * a) (m i * b)) V) := by
  unfold CanU at h
  choose P hP using h
  have hv : UTree.Valid ((n*T:ℕ):ℝ) ((i+1:ℕ):ℝ)
      (.exp (u-t) a b fun y => (P y).U) t := by
    rw [UTree.Valid, add_sub_cancel]
    exact ⟨sub_pos.mpr htu, hu, hab, .inl hn, fun y => (P y).valid⟩
  refine ⟨⟨.exp (u-t) a b (fun y => (P y).U), hv, joinPaths P⟩, ?_⟩
  rw [eval_part]
  apply wins_obs z _ _ hm (J := fun y => (P y).eval z) hP
  unfold vec2
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
    (f := fun m : SignalVec => ![m i * a, m i * b]) ?_
  apply continuous_pi
  intro j
  fin_cases j <;> simp <;> fun_prop

theorem canU_coin (hm : Joint V) (h : ∀ y, CanU T n k i t z (V y)) :
    CanU T n k i t z (flipCoin V) := by
  unfold CanU at h
  choose P hP using h
  have hv : UTree.Valid ((n*T:ℕ):ℝ) ((i+1:ℕ):ℝ) (.coin fun y => (P y).U) t :=
    fun y => (P y).valid
  refine ⟨⟨.coin (fun y => (P y).U), hv, joinPaths P⟩, ?_⟩
  rw [eval_unit_coin]
  exact wins_coin hm (J := fun y => (P y).eval z) hP

end SqueezeSense.Sim
end

-- ReadyBlock
section
namespace SqueezeSense.Sim

variable {α : Type} {T n k i : ℕ} {z : ℝ} {V : Pay α}

private theorem block_ends {l : ℕ} (hT : 1 ≤ T)
    (h : l*T < k*T) (h' : k*T ≤ (l+1)*T) : k = l+1 :=
  Nat.le_antisymm (Nat.le_of_mul_le_mul_right h' hT) (Nat.lt_of_mul_lt_mul_right h)

private theorem block_unique {l : ℕ}
    (h₁ : k*T < i) (h₂ : i ≤ (k+1)*T) (h₃ : l*T < i) (h₄ : i ≤ (l+1)*T) : k = l := by
  have hk := Nat.lt_of_mul_lt_mul_right (h₁.trans_le h₄)
  have hl := Nat.lt_of_mul_lt_mul_right (h₃.trans_le h₂)
  omega

theorem ready_full (hT : 1 ≤ T) (_hk : k ≤ n) (h : CanF T n k z V) :
    Ready T n ((k*T:ℕ):ℝ) z V := by
  constructor
  · intro l _ he
    have hkl := Nat.eq_of_mul_eq_mul_right hT (Nat.cast_injective (R := ℝ) he)
    subst l
    exact h
  · intro l j _ hj hj' he
    obtain rfl : j = k*T := (Nat.cast_injective (R := ℝ) he).symm
    obtain rfl := block_ends hT hj hj'
    exact canB_end h
  · intro l j _ hj hj' ht ht'
    have he : k*T = j+1 := Nat.le_antisymm (Nat.cast_le.mp ht') (Nat.cast_lt.mp ht)
    have hk : k = l+1 := block_ends hT (by omega) (by omega)
    subst k
    rw [he]
    apply canU_end
    rw [← he]
    exact canB_end h

theorem ready_block (hT : 1 ≤ T) (hk : k < n) (hi : k*T ≤ i) (hi' : i < (k+1)*T)
    (h : CanB T n k i z V) : Ready T n (i:ℝ) z V := by
  rcases hi.eq_or_lt with rfl|hi
  · exact ready_full hT hk.le (canF_of_B hk h)
  constructor
  · intro l _ he
    obtain rfl : i = l*T := Nat.cast_injective (R := ℝ) he
    obtain rfl := block_ends hT hi hi'.le
    exact (lt_irrefl _ hi').elim
  · intro l j _ hj hj' he
    obtain rfl : i = j := Nat.cast_injective (R := ℝ) he
    obtain rfl := block_unique hi hi'.le hj hj'
    exact h
  · intro l j _ hj hj' ht ht'
    have he : i = j+1 := Nat.le_antisymm (Nat.cast_le.mp ht') (Nat.cast_lt.mp ht)
    obtain rfl : k = l := block_unique hi hi'.le (by omega) (by omega)
    subst i
    exact canU_end h

end SqueezeSense.Sim
end

-- CanFull
section
namespace SqueezeSense.Sim
open MeasureTheory

theorem canF_stop {α : Type} (T n : ℕ) (z : ℝ) (a : α) :
    CanF T n n z (fun g _ => if g a then 1 else 0) := by
  refine ⟨⟨.stop a, rfl⟩, ?_⟩
  intro μ _ w _ g
  cases hg : g a <;> simp [Full.eval, FTree.runI, FTree.dens, FTree.ansInd, FTree.ans, hg]

variable {α : Type} {T n k : ℕ} {z : ℝ} {V : E2 → Pay α}

theorem canF_coin (hm : Joint V) (h : ∀ y, CanF T n k z (V y)) : CanF T n k z (flipCoin V) := by
  unfold CanF at h
  choose P hP using h
  refine ⟨⟨.coin fun y => (P y).F, fun y => (P y).valid⟩, ?_⟩
  have hp (y) : 0 ≤ coinDens y := by unfold coinDens; split <;> norm_num
  intro μ _ w hw g
  simpa only [Full.eval, FTree.runI, FTree.dens, FTree.ansInd, FTree.ans,
    ENNReal.ofReal_mul (hp _), mul_assoc] using
    wins_coin (J := fun y => (P y).eval z) hm hP μ w hw g

theorem canF_blocks {τ : ℕ} (a b : Fin τ → Fin T → ℝ) (hτ : 2 ≤ τ) (hu : k+τ ≤ n)
    (hab : ∀ i j, a i j ^ 2 + b i j ^ 2 ≤ 1) (hm : Joint V)
    (h : ∀ y, CanF T n (k+τ) z (V y)) :
    CanF T n k z (obs z (fun m =>
      vec2 (∑ i, ∑ j, a i j * m ((k+i)*T+j)) (∑ i, ∑ j, b i j * m ((k+i)*T+j))) V) := by
  unfold CanF at h
  choose P hP using h
  have htime : (((k+τ)*T:ℕ):ℝ) ≤ ((n*T:ℕ):ℝ) := by exact_mod_cast Nat.mul_le_mul_right T hu
  refine ⟨⟨.cond3 τ a b fun y => (P y).F, ⟨hτ, hu, hab, Or.inl htime, fun y => (P y).valid⟩⟩, ?_⟩
  have hp (d y) : 0 ≤ g2 d (vz z) y := by unfold g2 vz; positivity
  intro μ _ w hw g
  simpa only [Full.eval, FTree.runI, FTree.dens, FTree.ansInd, FTree.ans,
    ENNReal.ofReal_mul (hp _ _), mul_assoc] using
    wins_obs (J := fun y => (P y).eval z) z _ (Move.blocks k τ a b hτ hab).continuous hm hP μ w hw g

end SqueezeSense.Sim
end

-- ReadyObs
section
namespace SqueezeSense.Sim
variable {α : Type} {T n : ℕ} {t u z : ℝ} {M : Response} {V : E2 → Pay α}

theorem ready_coin (hm : Joint V) (hv : ∀ y, Ready T n t z (V y)) :
    Ready T n t z (flipCoin V) where
  full k hk he := canF_coin hm (fun y => (hv y).full k hk he)
  block k i hk hi hi' he := canB_coin hm (fun y => (hv y).block k i hk hi hi' he)
  cell k i hk hi hi' hl hr := canU_coin hm (fun y => (hv y).cell k i hk hi hi' hl hr)

private theorem cell_unique {k i j : ℕ} (hl : k*T ≤ i) (hr : i < (k+1)*T)
    (hl' : j*T ≤ i) (hr' : i < (j+1)*T) : k = j := by
  rcases lt_trichotomy k j with h|h|h
  · exact False.elim ((not_le_of_gt hr) ((Nat.mul_le_mul_right T h).trans hl'))
  · exact h
  · exact False.elim ((not_le_of_gt hr') ((Nat.mul_le_mul_right T h).trans hl))

private theorem ready_inside {k i : ℕ} {W : Pay α}
    (_hk : k < n) (hl : k*T ≤ i) (hr : i < (k+1)*T)
    (ht : (i : ℝ) < t) (ht' : t < ((i+1:ℕ) : ℝ)) (h : CanU T n k i t z W) :
    Ready T n t z W := by
  have hn (j : ℕ) : t ≠ (j : ℝ) := by
    rintro rfl
    have : i < j := Nat.cast_lt.mp ht
    have : j < i+1 := Nat.cast_lt.mp ht'
    omega
  refine ⟨fun j _ he => (hn _ he).elim, fun j r _ _ _ he => (hn _ he).elim, ?_⟩
  intro j r _ hl' hr' hrt htr
  have hr₁ : r < i+1 := Nat.cast_lt.mp (hrt.trans ht')
  have hr₂ : i < r+1 := Nat.cast_lt.mp (ht.trans_le htr)
  have : r = i := by omega
  subst r
  have he := cell_unique hl hr hl' hr'
  subst j
  exact h

theorem ready_obs (hT : 1 ≤ T) (h : Move T t u M) (hu : u ≤ ((n*T:ℕ):ℝ))
    (hm : Joint V) (hv : ∀ y, Ready T n u z (V y)) :
    Ready T n t z (obs z M V) := by
  cases h with
  | part i t u a b hi htu he hab =>
    let k := i / T
    have hl : k*T ≤ i := Nat.div_mul_le_self _ _
    have hr : i < (k+1)*T := by
      rw [Nat.add_mul, one_mul]
      have := Nat.mod_add_div i T
      rw [mul_comm T] at this
      have := Nat.mod_lt i hT
      unfold k
      omega
    have hin : i < n*T := Nat.cast_lt.mp ((hi.trans_lt htu).trans_le hu)
    have hk : k < n := by
      by_contra! hkn
      exact (not_le_of_gt hin) ((Nat.mul_le_mul_right T hkn).trans hl)
    have hU := canU_part a b htu he hu hab hm
      (fun y => (hv y).cell k i hk hl hr (hi.trans_lt htu) he)
    rcases hi.eq_or_lt with hij|hij
    · subst t
      exact ready_block hT hk hl hr (canB_of_U hr hU)
    · exact ready_inside hk hl hr hij (htu.trans_le he) hU
  | cells k i τ a b hi ht he hab =>
    have hin : i+τ ≤ n*T := Nat.cast_le.mp hu
    have hk : k < n := by
      by_contra! hkn
      have := (Nat.mul_le_mul_right T hkn).trans hi
      omega
    exact ready_block hT hk hi (by omega) (canB_cells a b ht he hk hab hm
      (fun y => (hv y).block k (i+τ) hk (by omega) he rfl))
  | blocks k τ a b ht hab =>
    have hn : k+τ ≤ n :=
      le_of_mul_le_mul_right (Nat.cast_le.mp hu) hT
    exact ready_full hT (by omega) (canF_blocks a b ht hn hab hm
      (fun y => (hv y).full (k+τ) hn rfl))
end SqueezeSense.Sim
end

-- ReadyStop
section
namespace SqueezeSense.Sim

private theorem pad_moves {α : Type} {T n : ℕ} {t u z : ℝ} {ms : List Response}
    (hT : 1 ≤ T) (hz : 1 ≤ z) (a : α) (h : Moves T t u ms)
    (hu : u ≤ ((n*T:ℕ):ℝ))
    (ha : Ready T n u z (fun g _ => if g a then 1 else 0)) :
    Ready T n t z (fun g _ => if g a then 1 else 0) := by
  induction h with
  | nil => exact ha
  | @cons t u v M ms hM hms ih =>
    let V : E2 → Pay α := fun _ g _ => if g a then 1 else 0
    have hm : Joint V := fun _ => measurable_const
    have hEq : obs z M V = (fun g _ => if g a then 1 else 0) := by
      funext g m
      have hv : 0 < vz z := by unfold vz; positivity
      cases hg : g a <;> simp [obs, V, hg, gauss_total _ _ hv, lower_intE2.zero]
    rw [← hEq]
    exact ready_obs hT hM ((hms.le hT).trans hu) hm (fun _ => ih hu ha)

/-- Once an answer has been selected, the remaining time can be filled by
valid observations whose outcomes are discarded. -/
theorem ready_stop {α : Type} {T n : ℕ} {t z : ℝ}
    (hT : 1 ≤ T) (hz : 1 ≤ z) (ht : 0 ≤ t) (hu : t ≤ ((n*T:ℕ):ℝ)) (a : α) :
    Ready T n t z (fun g _ => if g a then 1 else 0) := by
  obtain ⟨ms,hs,_,_⟩ := short_moves hT ht hu (N := n*T) le_rfl (fun _ => 0)
    (fun _ => by rw [norm_zero]; exact le_max_left _ _)
  exact pad_moves hT hz a hs le_rfl (ready_full hT le_rfl (canF_stop T n z a))

end SqueezeSense.Sim
end

-- ProofBridge
section
namespace SqueezeSense
open Sim

private theorem strategy_ready {α : Type} {T n : ℕ} {z t : ℝ} {V : Pay α}
    (hT : 1 ≤ T) (hz : 1 ≤ z) (h : Strategy T z ((n*T:ℕ):ℝ) t V)
    (ht : 0 ≤ t) : Ready T n t z V := by
  induction h with
  | stop t a hu => exact ready_stop hT hz ht hu a
  | coin t W hm _ ih => exact ready_coin hm (fun y => ih y ht)
  | sense hM hu W hm _ ih =>
    exact ready_obs hT hM hu hm (fun y => ih y (ht.trans (hM.le hT)))

/-- Success is bounded for every measurable adaptive protocol, uniformly over
the input law. The internal integrals follow the order of the observations. -/
theorem pulse_bridge : Bridge := by
  apply bridge_of_canF
  intro α T n hT z hz V h
  exact (strategy_ready hT hz h le_rfl).full 0 (Nat.zero_le _) (by simp)
end SqueezeSense
end

-- RFinal
section
namespace SqueezeSense

/-- A positive bound on the number of blocks forces a positive time
budget, even though a protocol without experiments need not have one. -/
theorem from_block_ceiling {T : ℕ} (hT : 1 ≤ T) {A S : ℝ}
    (ha : 0 < A) (h : A ≤ ⌈S / T⌉₊) : (T : ℝ) * (A - 1) ≤ S := by
  have ht : (0 : ℝ) < T := by exact_mod_cast (show 0 < T from hT)
  have hn : 0 < ⌈S / T⌉₊ := by exact_mod_cast ha.trans_le h
  have hu := h.trans_lt (Nat.ceil_lt_add_one (Nat.ceil_pos.mp hn).le)
  rw [mul_comm, ← le_div_iff₀ ht]
  exact (sub_lt_iff_lt_add.mpr hu).le

end SqueezeSense
end

-- BlockBudget
section
namespace SqueezeSense
open MeasureTheory
def BlockBudget {T : ℕ} (z : ℝ)
    (q : (Fin T → Bool) → ProbabilityMeasure (Fin T → ℝ)) (C : ℝ) : Prop :=
  ∀ B : TTree, B.IsTTimeTree T →
    ∀ (a : ENNReal) (b : (Fin T → Bool) → ENNReal), a ≠ ⊤ → (∀ s, b s ≠ ⊤) →
    tInt (fun l =>
      a * (∑ s ∈ nonzeroStrs T, ediff (B.leafLaw (vz z) (q s) l) (B.leafLaw (vz z) (q (zeroStr T)) l)) +
      ∑ s, b s * B.leafLaw (vz z) (q s) l) ≤
    a * (2 * (nonzeroStrs T).card * ENNReal.ofReal C) + ∑ s, b s
end SqueezeSense
end

-- RowBudget
section
namespace SqueezeSense
def RowBudget {T : ℕ} {X : Type} (I : (X → ENNReal) → ENNReal)
    (P : (Fin T → Bool) → X → ENNReal) (τ : ℕ) (C : ℝ) : Prop :=
  ∀ (a : ENNReal) (b : (Fin T → Bool) → ENNReal), a ≠ ⊤ → (∀ s, b s ≠ ⊤) →
    I (fun y =>
      a * (∑ s ∈ nonzeroStrs T, ediff (P s y) (P (zeroStr T) y)) +
      ∑ s, b s * P s y) ≤
    a * (2 * (nonzeroStrs T).card * ENNReal.ofReal C) * τ + ∑ s, b s
end SqueezeSense
end

-- GameStep
section
namespace SqueezeSense
def GameStep : Prop :=
  ∀ {T : ℕ}, 1 ≤ T → ∀ {X : Type} {I : (X → ENNReal) → ENNReal}, Lower I →
  ∀ {P : (Fin T → Bool) → X → ENNReal} {τ : ℕ} {C : ℝ}, RowBudget I P τ C →
  ∀ (a : ENNReal) (b : (Fin T → Bool) → ENNReal) (r : ℕ),
    I (fun y => (∑ s ∈ nonzeroStrs T, 2 * max (a * P (zeroStr T) y) (b s * P s y)) +
      (a * P (zeroStr T) y) * (2 * (nonzeroStrs T).card * ENNReal.ofReal C) * r) ≤
    (∑ s ∈ nonzeroStrs T, 2 * max a (b s)) +
      a * (2 * (nonzeroStrs T).card * ENNReal.ofReal C) * ((τ+r:ℕ):ENNReal)
end SqueezeSense
end

-- GameStepProof
section
namespace SqueezeSense

private theorem game_max_le (a b x y : ENNReal) :
    2 * max (a*x) (b*y) ≤ a * ediff y x + (a*x + (a+2*(b-a))*y) := by
  have hxy : x ≤ y + ediff y x :=
    le_add_tsub.trans (add_le_add le_rfl le_add_self)
  have hyx : y ≤ x + ediff y x :=
    le_add_tsub.trans (add_le_add le_rfl le_self_add)
  rw [mul_max_of_nonneg _ _ (zero_le)]
  apply max_le
  · calc
      2 * (a*x) = a*x + a*x := by ring
      _ ≤ a*x + a*(y + ediff y x) := add_le_add le_rfl (mul_le_mul_right hxy _)
      _ = a * ediff y x + (a*x + a*y) := by ring
      _ ≤ _ := add_le_add le_rfl (add_le_add le_rfl (mul_le_mul_left le_self_add _))
  · calc
      2 * (b*y) ≤ 2 * ((a + (b-a))*y) :=
        mul_le_mul_right (mul_le_mul_left le_add_tsub _) _
      _ = a*y + (a+2*(b-a))*y := by ring
      _ ≤ a*(x + ediff y x) + (a+2*(b-a))*y :=
        add_le_add (mul_le_mul_right hyx _) le_rfl
      _ = _ := by ring

private theorem game_split {T : ℕ} (f : (Fin T → Bool) → ENNReal) :
    ∑ s, f s = f (zeroStr T) + ∑ s ∈ nonzeroStrs T, f s := by
  rw [nonzeroStrs, Finset.filter_ne', Finset.add_sum_erase _ _ (Finset.mem_univ _)]

theorem game_step : GameStep := by
  intro T hT X I hI P τ C hP a b r
  let Z := zeroStr T
  let S := nonzeroStrs T
  let E : ENNReal := 2 * S.card * ENNReal.ofReal C
  by_cases ht : (∑ s ∈ S, 2 * max a (b s)) = ⊤
  · change _ ≤ (∑ s ∈ S, 2 * max a (b s)) + _
    rw [ht, top_add]
    exact le_top
  have hf (s) (hs : s ∈ S) : max a (b s) ≠ ⊤ := by
    have hu : 2 * max a (b s) ≤ ∑ i ∈ S, 2 * max a (b i) :=
      Finset.single_le_sum (f := fun i => 2 * max a (b i)) (fun i _ => zero_le) hs
    intro he
    rw [he, ENNReal.mul_top (by norm_num)] at hu
    exact ht (top_unique hu)
  have hmem (s) (hs : s ∈ S) : s ≠ Z := (Finset.mem_filter.mp hs).2
  have hne : (fun _ : Fin T => true) ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => ?_⟩
    have hh : true = false := congrFun h ⟨0,hT⟩; contradiction
  have ha : a ≠ ⊤ := ne_top_of_le_ne_top (hf _ hne) (le_max_left _ _)
  let w := fun s => a + 2 * (b s - a)
  let d := fun s => if s = Z then a * S.card + a * E * r else w s
  have hd (s) : d s ≠ ⊤ := by
    unfold d
    split
    · have hE : E ≠ ⊤ := by unfold E; finiteness
      finiteness
    · rename_i hs
      have hbs := ne_top_of_le_ne_top (hf s (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hs⟩)) (le_max_right a (b s))
      exact ENNReal.add_ne_top.mpr ⟨ha, ENNReal.mul_ne_top (by norm_num)
        (ENNReal.sub_ne_top hbs)⟩
  have hd0 : d (zeroStr T) = a * S.card + a * E * r := if_pos rfl
  have hd1 (s) (hs : s ∈ nonzeroStrs T) : d s = w s := if_neg (hmem _ hs)
  refine le_trans (hI.mono ?_) ((hP a d ha hd).trans ?_)
  · intro y
    have h := Finset.sum_le_sum (s := nonzeroStrs T)
      (fun s _ => game_max_le a (b s) (P (zeroStr T) y) (P s y))
    refine (add_le_add h le_rfl).trans ?_
    rw [game_split (fun s => d s * P s y), hd0,
      Finset.sum_congr rfl (show ∀ s ∈ nonzeroStrs T, d s * P s y = w s * P s y by
        intro s hs; rw [hd1 s hs])]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    simp only [S, E, w]
    exact le_of_eq (by ring)
  · have hm (s) : 2 * max a (b s) = a + w s := by
      rw [← add_tsub_eq_max]
      unfold w
      ring
    rw [game_split d, hd0, Finset.sum_congr rfl hd1]
    simp only [hm, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Nat.cast_add, E, S]
    exact le_of_eq (by ring)
end SqueezeSense
end

-- RGameCond
section
namespace SqueezeSense
open MeasureTheory
namespace RCondRow
variable {T τ : ℕ}

private lemma avg_gap (hT : 1 ≤ T) (f : (Fin T → Bool) → ENNReal) (K : ENNReal) :
    avgNonzero (fun s => (1 / 2 : ENNReal) * f s) ≤ K ↔
      ∑ s ∈ nonzeroStrs T, f s ≤ 2 * (nonzeroStrs T).card * K := by
  have hc : ((nonzeroStrs T).card : ENNReal) = (2 : ENNReal)^T - 1 := by
    have hcard : (nonzeroStrs T).card = 2 ^ T - 1 := by
      rw [nonzeroStrs, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _)]
      simp
    rw [hcard, ENNReal.natCast_sub]
    simp
  have hd : (2 : ENNReal)^T - 1 ≠ 0 :=
    (tsub_pos_of_lt (one_lt_pow₀ (by norm_num) (show T ≠ 0 by omega))).ne'
  have ht : (2 : ENNReal)^T - 1 ≠ ⊤ := by rw [← hc]; simp
  rw [avgNonzero, ← Finset.mul_sum, ENNReal.div_le_iff hd ht, one_div,
    ← ENNReal.div_eq_inv_mul, ENNReal.div_le_iff (by norm_num) (by simp), hc]
  exact iff_of_eq (congrArg _ (by ac_rfl))

private noncomputable def dens (z : ℝ) (a b : Fin T → ℝ)
    (q : ProbabilityMeasure (Fin T → ℝ)) (y : E2) : ENNReal :=
  ∫⁻ m, ENNReal.ofReal (g2 (vec2 (a ⬝ᵥ m) (b ⬝ᵥ m)) (vz z) y)
      ∂(q : Measure (Fin T → ℝ))

private lemma single (hT : 1 ≤ T) (z : ℝ) (a b : Fin T → ℝ) (hab : ∀ j, a j ^ 2 + b j ^ 2 ≤ 1) :
    ∃ (B : TTree) (l : E2 → List TOut), B.IsTTimeTree T ∧
      (∀ g : List TOut → ENNReal, (∫⁻ y, g (l y)) ≤ B.runI g) ∧
      (∀ q y, B.leafLaw (vz z) q (l y) = dens z a b q y) := by
  by_cases h : 2 ≤ T
  · refine ⟨TTree.cond2 T a b (fun _ => .leaf), fun y => [.inl y], ?_, fun _ => le_rfl, ?_⟩
    · simpa [TTree.IsTTimeTree, TTree.Valid] using And.intro h hab
    intro q y
    simp [TTree.leafLaw, TTree.dens, dens, extendBlock, dotProduct]
  · obtain rfl : T = 1 := by omega
    let U := UTree.exp 1 (a 0) (b 0) (fun _ => .leaf)
    refine ⟨TTree.unit U (fun _ => .leaf), fun y => [.inr [y]], ?_, fun _ => le_rfl, ?_⟩
    · have hs : Real.sqrt (a 0 ^ 2 + b 0 ^ 2) ≤ 1 := Real.sqrt_le_iff.mpr
        ⟨by norm_num, by simpa using hab 0⟩
      simp [U, TTree.IsTTimeTree, TTree.Valid, UTree.Valid, hs]
    intro q y
    simp [TTree.leafLaw, TTree.dens, UTree.dens, U, dens, extendBlock, dotProduct,
      mul_comm]

private lemma marginal_gap (hT : 1 ≤ T) (z : ℝ) (q : (Fin T → Bool) → ProbabilityMeasure (Fin T → ℝ))
    (C : ℝ) (hB : RBlockBudget z q C)
    (a b : Fin T → ℝ) (hab : ∀ j, a j ^ 2 + b j ^ 2 ≤ 1) :
    avgNonzero (T := T) (fun s => (1 / 2 : ENNReal) * ∫⁻ y,
      ediff (dens z a b (q s) y) (dens z a b (q (zeroStr T)) y)) ≤ ENNReal.ofReal C := by
  obtain ⟨B,l,hBT,hi,he⟩ := single hT z a b hab
  have h := hB B hBT 1 (fun _ => 0) (by simp) (by simp)
  simp only [zero_mul, Finset.sum_const_zero, one_mul, add_zero] at h
  rw [avg_gap hT]
  refine le_trans ?_ ((hi _).trans h)
  simp only [he]
  exact lower_intE2.sum_le (nonzeroStrs T)
    (fun s y => ediff (dens z a b (q s) y) (dens z a b (q (zeroStr T)) y))

end RCondRow
end SqueezeSense

namespace SqueezeSense
open MeasureTheory
namespace RCondRow
variable {T τ : ℕ}

private noncomputable def shift (u w : Fin τ → Fin T → ℝ)
    (ms : Fin τ → Fin T → ℝ) : E2 :=
  vec2 (∑ i, u i ⬝ᵥ ms i) (∑ i, w i ⬝ᵥ ms i)

private lemma joint (z : ℝ) (u w : Fin τ → Fin T → ℝ) :
    Measurable (fun p : E2 × (Fin τ → Fin T → ℝ) =>
      ENNReal.ofReal (g2 (shift u w p.2) (vz z) p.1)) := by
  have h : Continuous (shift u w) := by
    unfold shift vec2
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp ?_
    apply continuous_pi
    intro i
    fin_cases i
    · change Continuous (fun ms : Fin τ → Fin T → ℝ => ∑ i, u i ⬝ᵥ ms i)
      unfold dotProduct
      fun_prop
    · change Continuous (fun ms : Fin τ → Fin T → ℝ => ∑ i, w i ⬝ᵥ ms i)
      unfold dotProduct
      fun_prop
  apply Measurable.ennreal_ofReal
  apply Continuous.measurable
  unfold g2
  fun_prop

private lemma mixed {ι : Type} [Fintype ι] (S : Finset ι) (p : ι → E2 → ENNReal)
    (hm : ∀ s, Measurable (p s)) (hp : ∀ s, (∫⁻ y, p s y) = 1)
    (i : ι) (D : ENNReal)
    (hd : ∑ s ∈ S, (∫⁻ y, ediff (p s y) (p i y)) ≤ D)
    (a : ENNReal) (b : ι → ENNReal) (ha : a ≠ ⊤) (hb : ∀ s, b s ≠ ⊤) :
    intE2 (fun y => a * (∑ s ∈ S, ediff (p s y) (p i y)) +
        ∑ s, b s * p s y) ≤ a * D + ∑ s, b s := by
  have he (s : ι) : Measurable fun y => ediff (p s y) (p i y) :=
    ((hm s).sub (hm i)).add ((hm i).sub (hm s))
  have hm' (s : ι) : Measurable fun y => b s * p s y := measurable_const.mul (hm _)
  have hm'' : Measurable fun y => ∑ s, b s * p s y := Finset.measurable_sum _ (fun s _ => hm' s)
  unfold intE2
  rw [lintegral_add_right _ hm'', lintegral_const_mul' _ _ ha,
    lintegral_finsetSum _ (fun s _ => he s), lintegral_finsetSum _ (fun s _ => hm' s)]
  simp only [lintegral_const_mul' _ _ (hb _), hp, mul_one]
  exact add_le_add (mul_le_mul_right hd _) le_rfl

end RCondRow

open RCondRow in
theorem r_cond_budget (h27 : L27) {T : ℕ} (hT : 1 ≤ T) (z : ℝ) (hz : 1 ≤ z)
    (q : (Fin T → Bool) → ProbabilityMeasure (Fin T → ℝ))
    (C : ℝ) (hB : RBlockBudget z q C) (τ : ℕ) (hτ : 2 ≤ τ)
    (u w : Fin τ → Fin T → ℝ) (huw : ∀ i j, u i j ^ 2 + w i j ^ 2 ≤ 1) :
    RowBudget intE2 (fun s y => ∫⁻ ms, ENNReal.ofReal
      (g2 (vec2 (∑ i, u i ⬝ᵥ ms i) (∑ i, w i ⬝ᵥ ms i)) (vz z) y)
        ∂(Measure.pi fun _ : Fin τ => (q s : Measure (Fin T → ℝ)))) τ C := by
  let μ := fun s => Measure.pi fun _ : Fin τ => (q s : Measure (Fin T → ℝ))
  have hμ (s) : IsProbabilityMeasure (μ s) := by unfold μ; infer_instance
  let p (s : Fin T → Bool) (y : E2) :=
    ∫⁻ ms, ENNReal.ofReal (g2 (shift u w ms) (vz z) y) ∂μ s
  have hm (s) : Measurable (p s) := by
    unfold p
    apply Measurable.lintegral_prod_right
    exact joint z u w
  have hp (s) : (∫⁻ y, p s y) = 1 := by
    have hpos : 0 < z := by linarith
    have hv : 0 < vz z := by unfold vz; positivity
    unfold p
    rw [lintegral_lintegral_swap (f := fun y ms => ENNReal.ofReal (g2 (shift u w ms) (vz z) y))
      (joint z u w).aemeasurable]
    have hg (ms) : (∫⁻ y, ENNReal.ofReal (g2 (shift u w ms) (vz z) y)) = 1 :=
      gauss_total _ _ hv
    simp only [hg, lintegral_const, measure_univ, mul_one]
  have hd : avgNonzero (T := T) (fun s => (1 / 2 : ENNReal) * ∫⁻ y,
      ediff (p s y) (p (zeroStr T) y)) ≤ (τ : ENNReal) * ENNReal.ofReal C := by
    refine (h27 T hT z hz q τ (by omega) u w huw).trans ?_
    exact mul_le_mul_right (iSup_le fun a => iSup_le fun b => iSup_le fun hab =>
      marginal_gap hT z q C hB a b hab) _
  rw [avg_gap hT] at hd
  intro a b ha hb
  refine (mixed _ p hm hp _ _ hd a b ha hb).trans_eq ?_
  ac_rfl

end SqueezeSense
end

-- Truncate
section
open MeasureTheory ProbabilityTheory

namespace SqueezeSense

lemma measurable_blocksToSeq (T : ℕ) : Measurable (blocksToSeq T) := by
  refine measurable_pi_lambda _ fun i => ?_
  unfold blocksToSeq
  split
  · exact (measurable_pi_apply _).comp (measurable_pi_apply _)
  · exact measurable_const

lemma measurable_prefixBlocks {T N : ℕ} :
    Measurable fun b : Fin N → Fin T → ℝ =>
      blocksToSeq T (fun j => if h : j < N then b ⟨j,h⟩ else 0) := by
  apply (measurable_blocksToSeq T).comp
  apply measurable_pi_lambda
  intro j
  split
  · exact measurable_pi_apply _
  · exact measurable_const

/-- The law of a function of the first N blocks is unchanged on replacing the
infinite stream of independent blocks with a finite product and padding by zero. -/
theorem blockSignal_prefix {T N : ℕ} (hT : 1 ≤ T) (q : ProbabilityMeasure (Fin T → ℝ))
    (g : (ℕ → ℝ) → ENNReal) (hg : Measurable g)
    (localg : ∀ m m' : ℕ → ℝ, (∀ i, i < N * T → m i = m' i) → g m = g m') :
    (∫⁻ m, g m ∂blockSignal T q) =
      ∫⁻ b : Fin N → Fin T → ℝ, g (blocksToSeq T (fun j => if h : j < N then b ⟨j,h⟩ else 0))
        ∂Measure.pi (fun _ => (q : Measure (Fin T → ℝ))) := by
  have hproj : (Measure.infinitePi (fun _ : ℕ => (q : Measure (Fin T → ℝ)))).map
      (fun B (j : Fin N) => B j.val) = Measure.pi (fun _ : Fin N => (q : Measure (Fin T → ℝ))) := by
    rw [Measure.map_infinitePi_infinitePi_of_inj (f := Fin.val) Fin.val_injective,
      Measure.infinitePi_eq_pi]
  have hprefix : Measurable fun b : Fin N → Fin T → ℝ =>
      g (blocksToSeq T (fun j => if h : j < N then b ⟨j,h⟩ else 0)) :=
    hg.comp measurable_prefixBlocks
  rw [blockSignal, lintegral_map hg (measurable_blocksToSeq T), ← hproj,
    lintegral_map hprefix
      (show Measurable (fun B : ℕ → Fin T → ℝ => fun j : Fin N => B j.val) by fun_prop)]
  refine lintegral_congr fun B => localg _ _ (fun i hi => ?_)
  have hj : i / T < N := (Nat.div_lt_iff_lt_mul hT).mpr hi
  simp [blocksToSeq, show 0 < T from hT, hj]

theorem htSignal_eq {T N : ℕ} (hT : 1 ≤ T) (p : PMF (Fin T → Bool))
    (g : (ℕ → ℝ) → ENNReal) (hg : Measurable g)
    (localg : ∀ m m' : ℕ → ℝ, (∀ i, i < N*T → m i = m' i) → g m = g m') :
    (∫⁻ m, g m ∂blockSignal T (htLaw p)) =
      ∫⁻ b : Fin N → Fin T → ℝ, g (blocksToSeq T (fun j => if h : j < N then b ⟨j,h⟩ else 0))
        ∂Measure.pi (fun _ => (htLaw p : Measure (Fin T → ℝ))) :=
  blockSignal_prefix hT (htLaw p) g hg localg

end SqueezeSense
end

-- FullLaw
section
namespace SqueezeSense
open MeasureTheory
noncomputable def fullLaw {T : ℕ} {α : Type} (F : FTree T α) (v : ℝ)
    (q : ProbabilityMeasure (Fin T → ℝ)) (k : ℕ) (l : List FOut) : ENNReal :=
  ∫⁻ m, ENNReal.ofReal (F.dens v m k l) ∂(blockSignal T q)
end SqueezeSense
end

-- WalshLocal
section
namespace SqueezeSense

variable {t : ℕ}

theorem walshSign_product (x s : Fin t → Bool) :
    walshSign x s = ∏ i, if s i then sgn (x i) else 1 := by
  have he (i : Fin t) : (if s i then sgn (x i) else 1) = (if x i && s i then (-1 : ℝ) else 1) := by
    cases s i <;> simp [sgn]
  simp_rw [he]
  rw [← Finset.prod_filter, Finset.prod_const]
  change walshSign x s = (-1 : ℝ) ^ dotNat x s
  rw [neg_one_pow_eq_pow_mod_two]
  rcases Nat.mod_two_eq_zero_or_one (dotNat x s) with h | h <;> simp [walshSign, dotOdd, h]

theorem walsh_cancel (s : Fin t → Bool) (hs : s ≠ zeroStr t) :
    ∑ x, walshSign x s = 0 := by
  simp_rw [walshSign_product]
  rw [← Fintype.prod_sum (κ := fun _ : Fin t => Bool) (fun i x => if s i then sgn x else 1)]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hs
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  cases h : s i <;> simp [h, sgn, zeroStr] at hi ⊢

theorem walsh_zero (x : Fin t → Bool) : walshSign x (zeroStr t) = 1 := by
  simp [walshSign_product, zeroStr]

theorem parity_weighted_sum (f : (Fin t → Bool) → ℝ) (s : Fin t → Bool) (b : Bool) :
    (∑ x ∈ Finset.univ.filter (fun x => dotOdd x s = b), f x) =
      ((∑ x, f x) + sgn b * (∑ x, walshSign x s * f x)) / 2 := by
  rw [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  cases b <;> cases h : dotOdd x s <;> simp [sgn, walshSign, h]

theorem parity_card_real (s : Fin t → Bool) (hs : s ≠ zeroStr t) (b : Bool) :
    ((Finset.univ.filter (fun x => dotOdd x s = b)).card : ℝ) = 2 ^ t / 2 := by
  simpa only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, walsh_cancel s hs, mul_zero,
    add_zero] using parity_weighted_sum (fun _ => 1) s b

theorem avgParityClass_eq {X : Type} (p : (Fin t → Bool) → X → ℝ) (y : X)
    (s : Fin t → Bool) (hs : s ≠ zeroStr t) (b : Bool) :
    avgParityClass p s b y = avgAll (fun x => p x y) + sgn b * walsh p s y := by
  rw [avgParityClass, parity_card_real s hs b, parity_weighted_sum (fun x => p x y), walsh, avgAll, avgAll]
  ring

theorem sum_nonzero_walsh (g : (Fin t → Bool) → ℝ) :
    (∑ s, g s) = g (zeroStr t) + ∑ s ∈ nonzeroStrs t, g s := by
  classical
  have he : nonzeroStrs t = Finset.univ.erase (zeroStr t) := by ext; simp [nonzeroStrs]
  rw [he]
  exact (Finset.add_sum_erase _ _ (Finset.mem_univ _)).symm

theorem localF_eq_avgWalsh {X : Type} (p : (Fin t → Bool) → X → ℝ) (y : X)
    (hn : ∀ x, 0 ≤ p x y) :
    localF p y = avgAll (fun s => |walsh p s y|) := by
  have h0 : |walsh p (zeroStr t) y| = avgAll (fun x => p x y) := by
    simp only [walsh, walsh_zero, one_mul]
    exact abs_of_nonneg (div_nonneg (Finset.sum_nonneg fun i _ => hn i) (by positivity))
  have he (s : Fin t → Bool) (hs : s ∈ nonzeroStrs t) :
      1 / 2 * |avgParityClass p s true y - avgParityClass p s false y| = |walsh p s y| := by
    have hne := (Finset.mem_filter.mp hs).2
    rw [avgParityClass_eq p y s hne, avgParityClass_eq p y s hne]
    generalize walsh p s y = u
    generalize avgAll (fun x => p x y) = a
    rw [show a + sgn true * u - (a + sgn false * u) = (-2 : ℝ) * u by simp [sgn]; ring,
      abs_mul]
    norm_num
    ring
  have hsum := Finset.sum_congr (s₁ := nonzeroStrs t) rfl he
  unfold localF avgNonzeroR
  rw [hsum]
  conv_rhs => rw [avgAll, sum_nonzero_walsh, h0]
  by_cases ht : t = 0
  · subst t
    have hempty : nonzeroStrs 0 = ∅ := by
      ext s
      have he' : s = zeroStr 0 := funext fun i => Fin.elim0 i
      simp [nonzeroStrs, he']
    simp [hempty]
  · have hne : (2 : ℝ)^t - 1 ≠ 0 := sub_ne_zero.mpr (one_lt_pow₀ (by norm_num) ht).ne'
    field_simp

end SqueezeSense
end

-- WalshFactor
section
namespace SqueezeSense
variable {a b t : ℕ}

noncomputable def walshCoeff (f : (Fin t → Bool) → ℝ) (s : Fin t → Bool) : ℝ :=
  avgAll fun x => walshSign x s * f x

noncomputable def walshAvg (f : (Fin t → Bool) → ℝ) : ℝ :=
  avgAll fun s => |walshCoeff f s|

theorem walshSign_append (x s : Fin a → Bool) (y r : Fin b → Bool) :
    walshSign (Fin.append x y) (Fin.append s r) = walshSign x s * walshSign y r := by
  simp only [walshSign_product]
  rw [Fin.prod_univ_add]
  simp

theorem avgAll_product (f : (Fin (a+b) → Bool) → ℝ)
    (g : (Fin a → Bool) → ℝ) (h : (Fin b → Bool) → ℝ)
    (he : ∀ x y, f (Fin.append x y) = g x * h y) :
    avgAll f = avgAll g * avgAll h := by
  unfold avgAll
  rw [← Equiv.sum_comp (Fin.appendEquiv a b) f, Fintype.sum_prod_type]
  have h₁ (x : Fin a → Bool) (y : Fin b → Bool) : f (Fin.appendEquiv a b (x,y)) = g x * h y := he x y
  simp only [h₁, ← Finset.mul_sum, ← Finset.sum_mul, pow_add,
    div_mul_div_comm]

theorem walshCoeff_mul (f : (Fin (a+b) → Bool) → ℝ)
    (g : (Fin a → Bool) → ℝ) (h : (Fin b → Bool) → ℝ)
    (he : ∀ x y, f (Fin.append x y) = g x * h y) (s : Fin a → Bool) (r : Fin b → Bool) :
    walshCoeff f (Fin.append s r) = walshCoeff g s * walshCoeff h r := by
  unfold walshCoeff
  apply avgAll_product
  intro x y
  rw [he, walshSign_append]
  ring

theorem walshAvg_mul (f : (Fin (a+b) → Bool) → ℝ)
    (g : (Fin a → Bool) → ℝ) (h : (Fin b → Bool) → ℝ)
    (he : ∀ x y, f (Fin.append x y) = g x * h y) :
    walshAvg f = walshAvg g * walshAvg h := by
  unfold walshAvg
  apply avgAll_product
  intro s r
  rw [walshCoeff_mul f g h he, abs_mul]

theorem walshAvg_const_mul (c : ℝ) (hc : 0 ≤ c) (f : (Fin t → Bool) → ℝ) :
    walshAvg (fun x => c * f x) = c * walshAvg f := by
  have he (s : Fin t → Bool) : walshCoeff (fun x => c * f x) s = c * walshCoeff f s := by
    simp only [walshCoeff, avgAll, mul_left_comm _ c, ← Finset.mul_sum, mul_div_assoc]
  simp only [walshAvg, avgAll, he, abs_mul, abs_of_nonneg hc, ← Finset.mul_sum, mul_div_assoc]

theorem walshAvg_zero (t : ℕ) : walshAvg (fun _ : Fin t → Bool => 0) = 0 := by
  simp [walshAvg, walshCoeff, avgAll]

theorem walshAvg_leaf : walshAvg (fun _ : Fin 0 → Bool => 1) = 1 := by
  simp [walshAvg, walshCoeff, avgAll, walshSign_product]

theorem walshAvg_localF {X : Type} (p : (Fin t → Bool) → X → ℝ) (y : X)
    (hn : ∀ x, 0 ≤ p x y) : walshAvg (fun x => p x y) = localF p y :=
  (localF_eq_avgWalsh p y hn).symm

end SqueezeSense
end

-- HTAlgebra
section
namespace SqueezeSense.HTLeaf

variable {T : ℕ}

private lemma ortho (x y : Fin T → Bool) :
    ∑ s, walshSign x s * walshSign y s = if x = y then (2:ℝ)^T else 0 := by
  split
  next h =>
    subst y
    have h1 (s : Fin T → Bool) : walshSign x s * walshSign x s = 1 := by
      unfold walshSign
      split <;> norm_num
    simp [h1]
  next h =>
    simp_rw [walshSign_product, ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (κ := fun _ : Fin T => Bool) (fun i b =>
      (if b then sgn (x i) else 1) * (if b then sgn (y i) else 1))]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    cases hx : x i <;> cases hy : y i <;> simp [hx, hy, sgn] at hi ⊢

private lemma inv_walsh (f : (Fin T → Bool) → ℝ) (x : Fin T → Bool) :
    ∑ s, walshSign x s * walshCoeff f s = f x := by
  simp only [walshCoeff, avgAll, ← mul_div_assoc, Finset.mul_sum, ← Finset.sum_div,
    ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, ortho, ite_mul, zero_mul]
  simp

private lemma map_coeff {X Y : Type} [Fintype X] [Fintype Y]
    (p : PMF X) (g : X → Y) (f : Y → ℝ) :
    ∑ x, (p x).toReal * f (g x) = ∑ y, ((p.map g) y).toReal * f y := by
  classical
  have hv (y : Y) : ((p.map g) y).toReal = ∑ x, if y = g x then (p x).toReal else 0 := by
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
    · apply Finset.sum_congr rfl
      intro x _
      split_ifs <;> simp
    · intro x _
      split <;> simp [PMF.apply_ne_top]
  simp_rw [hv, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm (s := (Finset.univ : Finset Y))]
  simp

private lemma coeff_cancels {k : ℕ} (p q : PMF (Fin T → Bool)) (h : MatchingMarginals k p q)
    (s : Fin T → Bool) (hs : hw s ≤ k) :
    ∑ x, ((p x).toReal - (q x).toReal) * walshSign x s = 0 := by
  let S := (Finset.univ.filter fun i => s i)
  let g := fun x : Fin T → Bool => fun i : S => x i
  let f := fun y : S → Bool => ∏ i : S, sgn (y i)
  have hw' (x : Fin T → Bool) : walshSign x s = f (g x) := by
    rw [walshSign_product, ← Finset.prod_filter]
    exact (Finset.prod_attach S (fun i => sgn (x i))).symm
  have hm : p.map g = q.map g := h S hs
  simp_rw [hw', sub_mul, Finset.sum_sub_distrib, map_coeff p g f, hm, ← map_coeff q g f, sub_self]

theorem fourier_bound {k : ℕ} (p q : PMF (Fin T → Bool)) (h : MatchingMarginals k p q)
    (f : (Fin T → Bool) → ℝ) :
    |(∑ x, (p x).toReal * f x) - (∑ x, (q x).toReal * f x)| ≤
      l1Dist p q * ∑ s ∈ Finset.univ.filter (fun s : Fin T → Bool => k < hw s),
        |walshCoeff f s| := by
  let c := fun s => ∑ x, ((p x).toReal - (q x).toReal) * walshSign x s
  have hex : (∑ x, (p x).toReal * f x) - (∑ x, (q x).toReal * f x) =
      ∑ s ∈ Finset.univ.filter (fun s : Fin T → Bool => k < hw s), c s * walshCoeff f s := by
    rw [Finset.sum_filter]
    have he (s : Fin T → Bool) :
        (if k < hw s then c s * walshCoeff f s else 0) = c s * walshCoeff f s := by
      split
      · rfl
      next hn => simp [c, coeff_cancels p q h s (not_lt.mp hn)]
    simp_rw [he, c, Finset.sum_mul]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin T → Bool))) (f :=
      fun s x => ((p x).toReal - (q x).toReal) * walshSign x s * walshCoeff f s)]
    simp_rw [mul_assoc, ← Finset.mul_sum, inv_walsh, sub_mul, Finset.sum_sub_distrib]
  rw [hex, Finset.mul_sum]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  apply Finset.sum_le_sum
  intro s _
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (le_of_eq ?_)
  unfold l1Dist
  apply Finset.sum_congr rfl
  intro x _
  rw [abs_mul]
  unfold walshSign
  split <;> simp

end SqueezeSense.HTLeaf
end

-- WalshTree
section
namespace SqueezeSense
open MeasureTheory

private theorem pwCoin (y : E2) : 0 ≤ coinDens y := by
  unfold coinDens
  split <;> norm_num

private theorem pwGauss (μ y : E2) {v : ℝ} (hv : 0 ≤ v) : 0 ≤ g2 μ v y := by
  unfold g2
  positivity

private theorem pwUnit (U : UTree) {v : ℝ} (hv : 0 ≤ v) (m : ℝ) (ys : List E2) :
    0 ≤ U.dens v m ys := by
  induction U generalizing ys with
  | leaf => cases ys <;> simp [UTree.dens]
  | coin next ih =>
    cases ys with
    | nil => simp [UTree.dens]
    | cons y ys => exact mul_nonneg (pwCoin y) (ih y ys)
  | exp d a b next ih =>
    cases ys with
    | nil => simp [UTree.dens]
    | cons y ys => exact mul_nonneg (pwGauss _ y hv) (ih y ys)

theorem pwDens_nonneg (B : TTree) {v : ℝ} (hv : 0 ≤ v) (m : ℕ → ℝ) (t : ℕ) (l : List TOut) :
    0 ≤ B.dens v m t l := by
  induction B generalizing t l with
  | leaf => cases l <;> simp [TTree.dens]
  | coin next ih =>
    cases l with
    | nil => simp [TTree.dens]
    | cons o l =>
      cases o with
      | inl y => exact mul_nonneg (pwCoin y) (ih y _ _)
      | inr ys => simp [TTree.dens]
  | cond2 u a b next ih =>
    cases l with
    | nil => simp [TTree.dens]
    | cons o l =>
      cases o with
      | inl y => rw [TTree.dens]; exact mul_nonneg (pwGauss _ y hv) (ih y _ _)
      | inr ys => simp [TTree.dens]
  | unit U next ih =>
    cases l with
    | nil => simp [TTree.dens]
    | cons o l =>
      cases o with
      | inl y => simp [TTree.dens]
      | inr ys => exact mul_nonneg (pwUnit U hv _ ys) (ih ys _ _)

theorem pwDens_congr (B : TTree) (v : ℝ) (t : ℕ) (l : List TOut)
    {m m' : ℕ → ℝ} (he : ∀ i, t ≤ i → m i = m' i) : B.dens v m t l = B.dens v m' t l := by
  induction B generalizing t l with
  | leaf => cases l <;> simp [TTree.dens]
  | coin next ih =>
    cases l with
    | nil => simp [TTree.dens]
    | cons o l =>
      cases o with
      | inl y => rw [TTree.dens,TTree.dens,ih y t l he]
      | inr ys => simp [TTree.dens]
  | cond2 u a b next ih =>
    cases l with
    | nil => simp [TTree.dens]
    | cons o l =>
      cases o with
      | inl y =>
        rw [TTree.dens,TTree.dens,ih y (t+u) l (fun i hi => he i (by omega))]
        simp_rw [fun j : Fin u => he (t + j) (by omega)]
      | inr ys => simp [TTree.dens]
  | unit U next ih =>
    cases l with
    | nil => simp [TTree.dens]
    | cons o l =>
      cases o with
      | inl y => simp [TTree.dens]
      | inr ys =>
        rw [TTree.dens,TTree.dens,he t le_rfl,ih ys (t+1) l (fun i hi => he i (by omega))]

private def pwStream {n : ℕ} (t : ℕ) (x : Fin n → Bool) (i : ℕ) : ℝ :=
  bit (extendBits x (i-t))

private lemma pwHead {u n : ℕ} (t : ℕ) (x : Fin u → Bool) (y : Fin n → Bool) (j : Fin u) :
    pwStream t (Fin.append x y) (t + j) = bit (x j) := by
  have hj : (j : ℕ) < u + n := by omega
  simp only [pwStream, extendBits, Nat.add_sub_cancel_left, dif_pos hj]
  change bit (Fin.append x y (Fin.castAdd n j)) = _
  simp

private lemma pwTail {u n : ℕ} (t : ℕ) (x : Fin u → Bool) (y : Fin n → Bool)
    (i : ℕ) (hi : t+u ≤ i) :
    pwStream t (Fin.append x y) i = pwStream (t+u) y i := by
  unfold pwStream extendBits
  by_cases hj : i - (t+u) < n
  · rw [dif_pos (by omega : i-t < u+n), dif_pos hj]
    have he : (⟨i-t, by omega⟩ : Fin (u+n)) = Fin.natAdd u (⟨i-(t+u), hj⟩ : Fin n) :=
      Fin.ext (by simp; omega)
    rw [he, Fin.append_right]
  · rw [dif_neg (by omega : ¬ i-t < u+n), dif_neg hj]

private theorem pwLocal (B : TTree) {v : ℝ} (hv : 0 ≤ v) (t n : ℕ)
    (hB : B.Valid ((t+n : ℕ) : ℝ) (t+n) t) (l : List TOut) :
    walshAvg (fun x : Fin n → Bool => B.dens v (pwStream t x) t l) = B.fProd v l := by
  induction B generalizing t n l with
  | leaf =>
    rw [TTree.Valid] at hB
    have hn : n = 0 := by omega
    subst n
    cases l <;> simp only [TTree.dens,TTree.fProd,walshAvg_leaf,walshAvg_zero]
  | coin next ih =>
    rw [TTree.Valid] at hB
    cases l with
    | nil => simp only [TTree.dens,TTree.fProd,walshAvg_zero]
    | cons o l =>
      cases o with
      | inl y =>
        simp only [TTree.dens,TTree.fProd]
        rw [walshAvg_const_mul _ (pwCoin y),ih y t n (hB y)]
      | inr ys => simp only [TTree.dens,TTree.fProd,walshAvg_zero]
  | cond2 u a b next ih =>
    rw [TTree.Valid] at hB
    obtain ⟨_, hu, _, _, hn⟩ := hB
    cases l with
    | nil => simp only [TTree.dens,TTree.fProd,walshAvg_zero]
    | cons o l =>
      cases o with
      | inr ys => simp only [TTree.dens,TTree.fProd,walshAvg_zero]
      | inl y =>
        obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (by omega : u ≤ n)
        have hb := hn y
        rw [← Nat.add_assoc] at hb
        rw [TTree.fProd, ← ih y (t+u) k hb l, ← walshAvg_localF (pParity v a b) y (fun _ => pwGauss _ _ hv)]
        apply walshAvg_mul
        intro x w
        rw [TTree.dens, pwDens_congr (next y) _ _ _ (pwTail t x w)]
        simp only [pParity, pwHead]
  | unit U next ih =>
    rw [TTree.Valid] at hB
    obtain ⟨hu, _, hn⟩ := hB
    cases l with
    | nil => simp only [TTree.dens,TTree.fProd,walshAvg_zero]
    | cons o l =>
      cases o with
      | inl y => simp only [TTree.dens,TTree.fProd,walshAvg_zero]
      | inr ys =>
        obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ n)
        have hb := hn ys
        rw [← Nat.add_assoc] at hb
        rw [TTree.fProd, ← ih ys (t+1) k hb l, ← walshAvg_localF (pParityUnit v U) ys (fun _ => pwUnit U hv _ ys)]
        apply walshAvg_mul
        intro x w
        have he := pwHead t x w 0
        simp only [Fin.val_zero, Nat.add_zero] at he
        rw [TTree.dens, he, pwDens_congr (next ys) _ _ _ (pwTail t x w)]
        rfl

theorem walshAvg_dens {T : ℕ} (B : TTree) (hB : B.IsTTimeTree T) {v : ℝ} (hv : 0 ≤ v)
    (l : List TOut) :
    walshAvg (fun x : Fin T → Bool => B.dens v (extendBlock (bitsToReal x)) 0 l) =
      B.fProd v l := by
  have he (x : Fin T → Bool) : extendBlock (bitsToReal x) = pwStream 0 x := by
    funext i
    simp only [extendBlock,pwStream,extendBits,Nat.sub_zero]
    split <;> rfl
  simp_rw [he]
  exact pwLocal B hv 0 T (by simpa [TTree.IsTTimeTree] using hB) l

end SqueezeSense
end

-- HTAppend
section
open MeasureTheory
namespace SqueezeSense.HTLeaf

/-- Independence of the amplitude vectors before and after a split point. -/
lemma amp_append {m n : ℕ} (f : (Fin (m+n) → ℝ) → ℝ)
    (g : (Fin m → ℝ) → ℝ) (h : (Fin n → ℝ) → ℝ)
    (he : ∀ a b, f (Fin.append a b) = g a * h b) :
    (∫ a, f a ∂ampBox (m+n)) = (∫ a, g a ∂ampBox m) * ∫ b, h b ∂ampBox n := by
  let μ := (ampLaw : Measure ℝ)
  have hp := measurePreserving_arrowCongr' (fun _ : Fin m ⊕ Fin n => μ) (fun _ : Fin (m+n) => μ)
    finSumFinEquiv (MeasurableEquiv.refl ℝ) (fun _ => MeasurePreserving.id _)
  have hs := measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin m ⊕ Fin n => μ)
  unfold ampBox
  rw [← hp.integral_comp' f, ← hs.integral_comp', ← integral_prod_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  dsimp only
  rw [← he x.1 x.2]
  apply congrArg f
  funext i
  change ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Fin n => ℝ)).symm x)
    (finSumFinEquiv.symm i) = _
  cases i using Fin.addCases with
  | left i => simp; rfl
  | right i => simp; rfl

lemma amp_one (f : ℝ → ℝ) :
    (∫ b : Fin 1 → ℝ, f (b 0) ∂ampBox 1) = ∫ x, f x ∂(ampLaw : Measure ℝ) := by
  exact (measurePreserving_piUnique (fun _ : Fin 1 => (ampLaw : Measure ℝ))).integral_comp' f

end SqueezeSense.HTLeaf
end

-- HTFactor
section
namespace SqueezeSense.HTLeaf
open MeasureTheory

private def stream {n : ℕ} (t : ℕ) (x : Fin n → Bool) (β : Fin n → ℝ) (i : ℕ) : ℝ :=
  extendBlock (signedAmp (x,β)) (i-t)

private lemma head {u n : ℕ} (t : ℕ) (x : Fin u → Bool) (y : Fin n → Bool)
    (a : Fin u → ℝ) (b : Fin n → ℝ) (j : Fin u) :
    stream t (Fin.append x y) (Fin.append a b) (t + j) = sgn (x j) * a j := by
  have hj : (j : ℕ) < u + n := by omega
  simp only [stream, extendBlock, Nat.add_sub_cancel_left, dif_pos hj]
  change sgn (Fin.append x y (Fin.castAdd n j)) * Fin.append a b (Fin.castAdd n j) = _
  simp

private lemma tail {u n : ℕ} (t : ℕ) (x : Fin u → Bool) (y : Fin n → Bool)
    (a : Fin u → ℝ) (b : Fin n → ℝ) (i : ℕ) (hi : t+u ≤ i) :
    stream t (Fin.append x y) (Fin.append a b) i = stream (t+u) y b i := by
  unfold stream extendBlock
  by_cases hj : i - (t+u) < n
  · rw [dif_pos (by omega : i-t < u+n), dif_pos hj]
    have he : (⟨i-t, by omega⟩ : Fin (u+n)) = Fin.natAdd u (⟨i-(t+u), hj⟩ : Fin n) :=
      Fin.ext (by simp; omega)
    rw [he]
    simp only [signedAmp, Fin.append_right]
  · rw [dif_neg (by omega : ¬ i-t < u+n), dif_neg hj]

noncomputable def conditional {n : ℕ} (B : TTree) (v : ℝ) (t : ℕ) (l : List TOut) (x : Fin n → Bool) : ℝ :=
  ∫ β, B.dens v (stream t x β) t l ∂ampBox n

lemma cond_split {u n : ℕ} (v : ℝ) (t : ℕ) (a b : Fin u → ℝ)
    (next : E2 → TTree) (o : E2) (l : List TOut)
    (x : Fin u → Bool) (y : Fin n → Bool) :
    conditional (.cond2 u a b next) v t (.inl o :: l) (Fin.append x y) =
      pHT v a b x o * conditional (next o) v (t+u) l y := by
  unfold conditional pHT
  apply amp_append
  intro β γ
  rw [TTree.dens, pwDens_congr (next o) _ _ _ (tail t x y β γ)]
  simp_rw [head, mul_comm (a _) (sgn _ * _), mul_comm (b _) (sgn _ * _)]

lemma unit_split {n : ℕ} (v : ℝ) (t : ℕ) (U : UTree)
    (next : List E2 → TTree) (o : List E2) (l : List TOut)
    (x : Fin 1 → Bool) (y : Fin n → Bool) :
    conditional (.unit U next) v t (.inr o :: l) (Fin.append x y) =
      pHTUnit v U x o * conditional (next o) v (t+1) l y := by
  unfold conditional pHTUnit
  rw [← amp_one]
  apply amp_append
  intro β γ
  have he := head t x y β γ 0
  simp only [Fin.val_zero, Nat.add_zero] at he
  rw [TTree.dens, he, pwDens_congr (next o) _ _ _ (tail t x y β γ)]

lemma bits_split {u n : ℕ} (s : ℕ → Bool) (t : ℕ) :
    (fun i : Fin (u+n) => s (t+i)) = Fin.append (fun i : Fin u => s (t+i))
      (fun i : Fin n => s (t+u+i)) := by
  funext i
  cases i using Fin.addCases with
  | left i => simp
  | right i => simp [Nat.add_assoc]

private lemma coin_coeff {n : ℕ} (v : ℝ) (t : ℕ) (next : E2 → TTree) (o : E2) (l : List TOut)
    (s : Fin n → Bool) :
    |walshCoeff (conditional (.coin next) v t (.inl o :: l)) s| =
      coinDens o * |walshCoeff (conditional (next o) v t l) s| := by
  have ho : 0 ≤ coinDens o := by unfold coinDens; split <;> norm_num
  simp only [walshCoeff, avgAll, conditional, TTree.dens, integral_const_mul,
    mul_left_comm _ (coinDens o), ← Finset.mul_sum, mul_div_assoc, abs_mul, abs_of_nonneg ho]

/-- For a fixed transcript its likelihood factors before and after each
measurement. The independence of the amplitude sub-vectors is used only at
that fixed transcript. -/
private theorem factor (B : TTree) (v : ℝ) (s : ℕ → Bool) (t n : ℕ)
    (hB : B.Valid ((t+n : ℕ) : ℝ) (t+n) t) (l : List TOut) :
    |walshCoeff (conditional B v t l) (fun i : Fin n => s (t+i))| =
      B.walshProdHT v s t l := by
  induction B generalizing t n l with
  | leaf =>
    rw [TTree.Valid] at hB
    have hn : n = 0 := by omega
    subst n
    cases l <;> simp [TTree.dens,TTree.walshProdHT,conditional,walshCoeff,avgAll,
      walshSign_product,ampBox]
  | coin next ih =>
    rw [TTree.Valid] at hB
    cases l with
    | nil => simp [TTree.dens,TTree.walshProdHT,conditional,walshCoeff,avgAll]
    | cons o l =>
      cases o with
      | inl y =>
        rw [TTree.walshProdHT,coin_coeff,ih y t n (hB y)]
      | inr ys => simp [TTree.dens,TTree.walshProdHT,conditional,walshCoeff,avgAll]
  | cond2 u a b next ih =>
    rw [TTree.Valid] at hB
    obtain ⟨_, hu, _, _, hn⟩ := hB
    cases l with
    | nil => simp [TTree.dens,TTree.walshProdHT,conditional,walshCoeff,avgAll]
    | cons o l =>
      cases o with
      | inr ys => simp [TTree.dens,TTree.walshProdHT,conditional,walshCoeff,avgAll]
      | inl y =>
        obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (by omega : u ≤ n)
        have hb := hn y
        rw [← Nat.add_assoc] at hb
        rw [bits_split, walshCoeff_mul _ (fun x => pHT v a b x y)
          (conditional (next y) v (t+u) l) (cond_split v t a b next y l),
          abs_mul, ih y (t+u) k hb, TTree.walshProdHT]
        rfl
  | unit U next ih =>
    rw [TTree.Valid] at hB
    obtain ⟨hu, _, hn⟩ := hB
    cases l with
    | nil => simp [TTree.dens,TTree.walshProdHT,conditional,walshCoeff,avgAll]
    | cons o l =>
      cases o with
      | inl y => simp [TTree.dens,TTree.walshProdHT,conditional,walshCoeff,avgAll]
      | inr ys =>
        obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ n)
        have hb := hn ys
        rw [← Nat.add_assoc] at hb
        rw [bits_split, walshCoeff_mul _ (fun x => pHTUnit v U x ys)
          (conditional (next ys) v (t+1) l) (unit_split v t U next ys l),
          abs_mul, ih ys (t+1) k hb, TTree.walshProdHT]
        simp only [Fin.val_eq_zero, Nat.add_zero]
        rfl

theorem factor_start {T : ℕ} (B : TTree) (v : ℝ) (s : Fin T → Bool) (hB : B.IsTTimeTree T)
    (l : List TOut) : |walshCoeff (conditional B v 0 l) s| =
      B.walshProdHT v (extendBits s) 0 l := by
  have hh := factor B v (extendBits s) 0 T (by simpa [TTree.IsTTimeTree] using hB) l
  rw [show (fun i : Fin T => extendBits s (0+i)) = s by ext; simp [extendBits]] at hh
  exact hh
end SqueezeSense.HTLeaf
end

-- UnitOverlap
section
namespace SqueezeSense
open MeasureTheory

private lemma unit_gauss_product (z r s a b : ℝ) (y : E2) :
    g2 (vec2 (r*a) (r*b)) (vz z) y * g2 (vec2 (s*a) (s*b)) (vz z) y =
      Real.exp (-(5 / 2) * z ^ 2 * (r-s)^2 * (a^2+b^2)) *
        (g2 (vec2 (((r+s)/2)*a) (((r+s)/2)*b)) (vz z) y)^2 := by
  have hn (x : ℝ) : ‖y - vec2 (x*a) (x*b)‖ ^ 2 = (y 0 - x*a)^2 + (y 1 - x*b)^2 := by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, vec2, Real.norm_eq_abs]
  have he (x : ℝ) : -(‖y - vec2 (x*a) (x*b)‖ ^ 2) / (2 * vz z) =
      -5 * z^2 * ((y 0 - x*a)^2 + (y 1 - x*b)^2) := by
    rw [hn, vz, div_eq_mul_inv, mul_inv, one_div, inv_inv]
    ring
  unfold g2
  simp only [he]
  rw [mul_mul_mul_comm, ← Real.exp_add, mul_pow, pow_two (Real.exp _), ← Real.exp_add,
    mul_left_comm (Real.exp _), ← Real.exp_add, ← pow_two]
  congr 2
  ring

theorem unit_dens_nonneg (z : ℝ) (U : UTree) (m : ℝ) (ys : List E2) :
    0 ≤ U.dens (vz z) m ys := by
  induction U generalizing ys with
  | leaf => cases ys <;> simp [UTree.dens]
  | coin next ih =>
    cases ys with
    | nil => simp [UTree.dens]
    | cons y ys =>
      exact mul_nonneg (by unfold coinDens; split <;> norm_num) (ih y ys)
  | exp d a b next ih =>
    cases ys with
    | nil => simp [UTree.dens]
    | cons y ys => exact mul_nonneg (by unfold g2 vz; positivity) (ih y ys)

theorem unit_dens_continuous (v : ℝ) (U : UTree) (ys : List E2) :
    Continuous (fun m => U.dens v m ys) := by
  induction U generalizing ys with
  | leaf => cases ys <;> simp [UTree.dens, continuous_const]
  | coin next ih =>
    cases ys with
    | nil => exact continuous_const
    | cons y ys => exact continuous_const.mul (ih y ys)
  | exp d a b next ih =>
    cases ys with
    | nil => exact continuous_const
    | cons y ys =>
      have hm : Continuous (fun m : ℝ => vec2 (m*a) (m*b)) := by
        unfold vec2
        refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
          (f := fun m : ℝ => ![m*a,m*b]) ?_
        apply continuous_pi
        intro i
        fin_cases i <;> simp <;> fun_prop
      simp only [UTree.dens, g2]
      exact (continuous_const.mul
        ((((continuous_const.sub hm).norm.pow 2).neg.div_const _).rexp)).mul (ih y ys)

/-- A transcript-wise overlap estimate, even for nonmeasurable policies.
Over a unit interval, the sum of squared observation lengths is at most one. -/
theorem unit_dens_pair (z r s M : ℝ) (hM : (r-s)^2 ≤ M) (U : UTree)
    (t : ℝ) (ht : 0 ≤ t) (hU : U.Valid 1 1 t) (ys : List E2) :
    Real.exp (-(5 / 2) * z^2 * M * (1-t)) * (U.dens (vz z) ((r+s)/2) ys)^2 ≤
      U.dens (vz z) r ys * U.dens (vz z) s ys := by
  induction U generalizing t ys with
  | leaf =>
    rw [UTree.Valid] at hU
    cases ys <;> simp [UTree.dens, hU]
  | coin next ih =>
    rw [UTree.Valid] at hU
    cases ys with
    | nil => simp [UTree.dens]
    | cons y ys =>
      simp only [UTree.dens, mul_pow]
      rw [mul_mul_mul_comm (coinDens y), ← pow_two, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (ih y t ht (hU y) ys) (sq_nonneg _)
  | exp d a b next ih =>
    rw [UTree.Valid] at hU
    obtain ⟨hd, htd, hab, _, hN⟩ := hU
    cases ys with
    | nil => simp [UTree.dens]
    | cons y ys =>
      have h₁ : a^2 + b^2 ≤ d := ((Real.sqrt_le_iff.mp hab).2).trans (by nlinarith)
      have h₂ := mul_le_mul hM h₁ (by positivity) ((sq_nonneg _).trans hM)
      have he :
          Real.exp (-(5/2) * z^2 * M * (1-t)) ≤
            Real.exp (-(5/2) * z^2 * (r-s)^2 * (a^2+b^2)) *
            Real.exp (-(5/2) * z^2 * M * (1-(t+d))) := by
        rw [← Real.exp_add, Real.exp_le_exp]
        linarith only [mul_le_mul_of_nonneg_left h₂ (sq_nonneg z)]
      simp only [UTree.dens, mul_pow]
      rw [mul_mul_mul_comm (g2 _ _ _), unit_gauss_product]
      refine (mul_le_mul_of_nonneg_right he (mul_nonneg (sq_nonneg _) (sq_nonneg _))).trans ?_
      rw [mul_mul_mul_comm]
      exact mul_le_mul_of_nonneg_left (ih y (t+d) (by linarith) (hN y) ys)
        (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))

end SqueezeSense
end

-- HTLeaf
section
open MeasureTheory
namespace SqueezeSense

namespace HTLeaf

/-- For a fixed transcript, the protocol choices are fixed. Continuity in the
input coefficients is enough to integrate this single-transcript density. -/
theorem continuous_dens (B : TTree) (v : ℝ) (t : ℕ) (l : List TOut) :
    Continuous (fun m => B.dens v m t l) := by
  induction B generalizing t l with
  | leaf => cases l <;> exact continuous_const
  | coin next ih =>
    cases l with
    | nil => exact continuous_const
    | cons x l =>
      cases x with
      | inl o => exact continuous_const.mul (ih o t l)
      | inr _ => exact continuous_const
  | cond2 u a b next ih =>
    cases l with
    | nil => exact continuous_const
    | cons x l =>
      cases x with
      | inr _ => exact continuous_const
      | inl o =>
        have hm : Continuous (fun m : ℕ → ℝ =>
            vec2 (∑ j, a j * m (t+j)) (∑ j, b j * m (t+j))) := by
          unfold vec2
          refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
            (f := fun m : ℕ → ℝ => ![∑ j, a j * m (t+j), ∑ j, b j * m (t+j)]) ?_
          apply continuous_pi
          intro i
          fin_cases i <;> simp <;> fun_prop
        simp only [TTree.dens, g2]
        exact (continuous_const.mul
          ((((continuous_const.sub hm).norm.pow 2).neg.div_const _).rexp)).mul (ih o (t+u) l)
  | unit U next ih =>
    cases l with
    | nil => exact continuous_const
    | cons x l =>
      cases x with
      | inl _ => exact continuous_const
      | inr o =>
        exact ((unit_dens_continuous v U o).comp (continuous_apply t)).mul (ih o (t+1) l)

variable {T : ℕ}

private lemma integrable_amp {f : (Fin T → ℝ) → ℝ} (hf : Continuous f) :
    Integrable f (ampBox T) := by
  let s : Fin T → Set ℝ := fun _ => Set.Icc (1/2 : ℝ) (3/2)
  have he : ampBox T = (Measure.pi fun _ : Fin T => (volume : Measure ℝ)).restrict
      (Set.univ.pi s) := (Measure.restrict_pi_pi _ _).symm
  rw [he]
  exact ContinuousOn.integrableOn_compact (isCompact_univ_pi (s := s) fun _ => isCompact_Icc)
    hf.continuousOn

lemma coeff_expansion (B : TTree) {v : ℝ} (hv : 0 ≤ v) (p : PMF (Fin T → Bool))
    (l : List TOut) :
    B.leafLaw v (htLaw p) l =
      ENNReal.ofReal (∑ x, (p x).toReal * conditional B v 0 l x) := by
  let f := fun m : Fin T → ℝ => B.dens v (extendBlock m) 0 l
  have hc : Continuous f := by
    apply (continuous_dens B v 0 l).comp (f := extendBlock)
    apply continuous_pi
    intro i
    unfold extendBlock
    by_cases hi : i < T
    · simp only [dif_pos hi]; exact continuous_apply _
    · simp only [dif_neg hi]; exact continuous_const
  have hp (x : Fin T → Bool) (β : Fin T → ℝ) : 0 ≤ f (signedAmp (x,β)) :=
    pwDens_nonneg B hv _ _ _
  have he (x : Fin T → Bool) :
      conditional B v 0 l x = ∫ β, f (signedAmp (x,β)) ∂ampBox T := by
    rfl
  have hn (x : Fin T → Bool) : 0 ≤ conditional B v 0 l x := by
    rw [he]
    exact integral_nonneg (hp x)
  let : IsProbabilityMeasure (ampBox T) := by unfold ampBox; infer_instance
  change (∫⁻ m, ENNReal.ofReal (f m) ∂((p.toMeasure.prod (ampBox T)).map signedAmp)) = _
  rw [lintegral_map hc.measurable.ennreal_ofReal measurable_signedAmp,
    lintegral_prod (fun a => ENNReal.ofReal (f (signedAmp a))) (hc.measurable.ennreal_ofReal.comp measurable_signedAmp).aemeasurable,
    lintegral_fintype, ENNReal.ofReal_sum_of_nonneg (fun x _ =>
      mul_nonneg ENNReal.toReal_nonneg (hn x))]
  apply Finset.sum_congr rfl
  intro x _
  have hi : Integrable (fun β => f (signedAmp (x,β))) (ampBox T) := by
    apply integrable_amp
    apply hc.comp (f := fun β => signedAmp (x,β))
    apply continuous_pi
    intro i
    unfold signedAmp
    fun_prop
  rw [p.toMeasure_apply_singleton _ (measurableSet_singleton _), mul_comm, he,
    ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (p.apply_ne_top _),
    ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (hp x))]

private lemma ediff_real {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ediff (ENNReal.ofReal a) (ENNReal.ofReal b) = ENNReal.ofReal |a - b| := by
  unfold ediff
  rcases le_total a b with h|h
  · rw [tsub_eq_zero_of_le (ENNReal.ofReal_le_ofReal h), zero_add,
      ← ENNReal.ofReal_sub _ ha, abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
  · rw [tsub_eq_zero_of_le (ENNReal.ofReal_le_ofReal h), add_zero,
      ← ENNReal.ofReal_sub _ hb, abs_of_nonneg (sub_nonneg.mpr h)]

theorem leaf_fourier_bound {k : ℕ} (B : TTree) (hB : B.IsTTimeTree T) {v : ℝ} (hv : 0 ≤ v)
    (p q : PMF (Fin T → Bool)) (h : MatchingMarginals k p q) (l : List TOut) :
    ediff (B.leafLaw v (htLaw p) l) (B.leafLaw v (htLaw q) l) ≤
      ENNReal.ofReal (l1Dist p q *
        ∑ s ∈ Finset.univ.filter (fun s : Fin T → Bool => k < hw s),
          B.walshProdHT v (extendBits s) 0 l) := by
  have hnn (r : PMF (Fin T → Bool)) : 0 ≤ ∑ x, (r x).toReal * conditional B v 0 l x :=
    Finset.sum_nonneg fun x _ => mul_nonneg ENNReal.toReal_nonneg
      (integral_nonneg fun _ => pwDens_nonneg _ hv _ _ _)
  rw [coeff_expansion B hv, coeff_expansion B hv, ediff_real (hnn p) (hnn q)]
  apply ENNReal.ofReal_le_ofReal
  have hh := fourier_bound p q h (conditional B v 0 l)
  simp_rw [fun s => factor_start B v s hB l] at hh
  exact hh

end HTLeaf

theorem ht_leaf : L40 := by
  intro T _ z _ c _ p q hpq B hB l
  exact HTLeaf.leaf_fourier_bound B hB (by unfold vz; positivity) p q hpq l

end SqueezeSense
end

-- FullFactor
section
open MeasureTheory ProbabilityTheory
namespace SqueezeSense

private lemma full_rebase_unit (U : UTree) (S u t e n : ℝ)
    (h : U.Valid S (u+e) (u+t)) (he : e ≤ n) : U.Valid n e t := by
  induction U generalizing t with
  | leaf => simpa [UTree.Valid] using h
  | coin next ih =>
    rw [UTree.Valid] at h ⊢
    exact fun y => ih y t (h y)
  | exp d a b next ih =>
    rw [UTree.Valid] at h ⊢
    refine ⟨h.1, by linarith [h.2.1], h.2.2.1, Or.inl (by linarith [h.2.1]), fun y => ?_⟩
    apply ih y
    rw [← add_assoc]
    exact h.2.2.2.2 y

private lemma full_rebase_aux (B : TTree) (S : ℝ) (u t T : ℕ)
    (h : B.Valid S (u+T) (u+t)) : B.Valid (T : ℝ) T t := by
  induction B generalizing t with
  | leaf => simpa [TTree.Valid] using h
  | coin next ih =>
    rw [TTree.Valid] at h ⊢
    exact fun y => ih y t (h y)
  | cond2 τ a b next ih =>
    rw [TTree.Valid] at h ⊢
    have ht : t+τ ≤ T := by have := h.2.1; omega
    refine ⟨h.1, ht, h.2.2.1, Or.inl (by exact_mod_cast ht), fun y => ?_⟩
    apply ih y
    rw [← add_assoc]
    exact h.2.2.2.2 y
  | unit U next ih =>
    rw [TTree.Valid] at h ⊢
    have ht : t+1 ≤ T := by have := h.1; omega
    refine ⟨ht, full_rebase_unit U S (u : ℝ) _ _ _ ?_ (by exact_mod_cast ht), fun y => ?_⟩
    · simpa only [add_assoc, Nat.cast_add] using h.2.1
    · apply ih y
      rw [← add_assoc]
      exact h.2.2 y

theorem full_block_rebase {T k : ℕ} {S : ℝ} {B : TTree}
    (hB : B.Valid S ((k+1)*T) (k*T)) : B.IsTTimeTree T := by
  apply full_rebase_aux B S (k*T) 0 T
  simpa only [Nat.add_mul, Nat.one_mul, Nat.add_zero] using hB

private lemma full_proj {T : ℕ} (hT : 1 ≤ T) (ms : ℕ → Fin T → ℝ) (k : ℕ) (j : Fin T) :
    blocksToSeq T ms (k*T+j) = ms k j := by
  simp [blocksToSeq, show 0 < T from hT, Nat.mul_comm k T, Nat.mul_add_div hT,
    Nat.div_eq_of_lt j.isLt, Nat.mod_eq_of_lt j.isLt]

private lemma full_proj_block {T : ℕ} (hT : 1 ≤ T) (ms : ℕ → Fin T → ℝ)
    (B : TTree) (v S : ℝ) (k t : ℕ) (hB : B.Valid S (k*T+T) (k*T+t)) (ys : List TOut) :
    B.dens v (blocksToSeq T ms) (k*T+t) ys = B.dens v (extendBlock (ms k)) t ys := by
  have h (i : ℕ) (hi : i < T) : blocksToSeq T ms (k*T+i) = extendBlock (ms k) i := by
    rw [extendBlock, dif_pos hi]
    exact full_proj hT ms k ⟨i,hi⟩
  induction B generalizing t ys with
  | leaf => cases ys <;> rfl
  | coin next ih =>
    cases ys with
    | nil => rfl
    | cons o l =>
      cases o with
      | inr _ => rfl
      | inl y =>
        rw [TTree.Valid] at hB
        rw [TTree.dens, TTree.dens, ih y t (hB y) l]
  | cond2 τ a b next ih =>
    cases ys with
    | nil => rfl
    | cons o l =>
      cases o with
      | inr _ => rfl
      | inl y =>
        rw [TTree.Valid] at hB
        have ht := hB.2.1
        have hp (j : Fin τ) : blocksToSeq T ms (k*T+t+j) = extendBlock (ms k) (t+j) := by
          rw [add_assoc]
          exact h _ (by omega)
        have hnext := hB.2.2.2.2 y
        rw [add_assoc] at hnext
        simp only [TTree.dens, hp, add_assoc (k*T) t τ, ih y (t+τ) hnext l]
  | unit U next ih =>
    cases ys with
    | nil => rfl
    | cons o l =>
      cases o with
      | inl _ => rfl
      | inr z =>
        rw [TTree.Valid] at hB
        have ht := hB.1
        have hnext := hB.2.2 z
        rw [add_assoc] at hnext
        rw [TTree.dens, TTree.dens, h _ (by omega), add_assoc, ih z (t+1) hnext l]

variable {T : ℕ} {α : Type}

private lemma full_gauss_cont {X : Type} [TopologicalSpace X] (a b : X → ℝ)
    (ha : Continuous a) (hb : Continuous b) (v : ℝ) (y : E2) :
    Continuous (fun m => g2 (vec2 (a m) (b m)) v y) := by
  have hm : Continuous (fun m => vec2 (a m) (b m)) := by
    unfold vec2
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp (f := fun m => ![a m, b m])
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> assumption
  unfold g2
  exact continuous_const.mul ((((continuous_const.sub hm).norm.pow 2).neg.div_const _).rexp)

theorem full_dens_cont (F : FTree T α) (v : ℝ) (k : ℕ) (l : List FOut) :
    Continuous (fun m => F.dens v m k l) := by
  induction F generalizing k l with
  | stop a => cases l <;> exact continuous_const
  | coin next ih =>
    cases l with
    | nil => exact continuous_const
    | cons o l =>
      cases o with
      | inl y => exact continuous_const.mul (ih y k l)
      | inr _ => exact continuous_const
  | block B next ih =>
    cases l with
    | nil => exact continuous_const
    | cons o l =>
      cases o with
      | inl _ => exact continuous_const
      | inr z => exact (HTLeaf.continuous_dens B v (k*T) z).mul (ih z (k+1) l)
  | cond3 τ a b next ih =>
    cases l with
    | nil => exact continuous_const
    | cons o l =>
      cases o with
      | inr _ => exact continuous_const
      | inl y =>
        simp only [FTree.dens]
        exact (full_gauss_cont _ _ (by fun_prop) (by fun_prop) v y).mul (ih y (k+τ) l)

private lemma full_dens_congr (F : FTree T α) (v : ℝ) (k : ℕ) (l : List FOut)
    {m m' : ℕ → ℝ} (h : ∀ j, k*T ≤ j → m j = m' j) :
    F.dens v m k l = F.dens v m' k l := by
  induction F generalizing k l with
  | stop a => cases l <;> rfl
  | coin next ih =>
    cases l with
    | nil => rfl
    | cons o l =>
      cases o with
      | inr _ => rfl
      | inl y => rw [FTree.dens, FTree.dens, ih y k l h]
  | block B next ih =>
    cases l with
    | nil => rfl
    | cons o l =>
      cases o with
      | inl _ => rfl
      | inr z =>
        rw [FTree.dens, FTree.dens, pwDens_congr B v _ _ h, ih z (k+1) l]
        exact fun j hj => h j ((Nat.mul_le_mul_right T (Nat.le_succ k)).trans hj)
  | cond3 τ a b next ih =>
    cases l with
    | nil => rfl
    | cons o l =>
      cases o with
      | inr _ => rfl
      | inl y =>
        have hp (i : Fin τ) (j : Fin T) : m ((k+i)*T+j) = m' ((k+i)*T+j) :=
          h _ ((Nat.mul_le_mul_right T (Nat.le_add_right k i.val)).trans (Nat.le_add_right _ _))
        have hnext := ih y (k+τ) l (fun j hj =>
          h j ((Nat.mul_le_mul_right T (Nat.le_add_right k τ)).trans hj))
        simp only [FTree.dens, hp, hnext]

private lemma full_indep (q : ProbabilityMeasure (Fin T → ℝ)) (k τ : ℕ) :
    IndepFun (fun ms : ℕ → Fin T → ℝ => fun i : Fin τ => ms (k+i))
      (fun ms j => ms (k+τ+j))
      (Measure.infinitePi fun _ : ℕ => (q : Measure (Fin T → ℝ))) := by
  have h := iIndepFun_infinitePi (P := fun _ : ℕ => (q : Measure (Fin T → ℝ)))
    (X := fun _ x => x) (fun _ => measurable_id)
  apply IndepFun.indepFun_process (Y := fun (j : ℕ) (ms : ℕ → Fin T → ℝ) => ms (k+τ+j))
    (by fun_prop) (fun _ => measurable_pi_apply _)
  intro I
  let A := Finset.Ico k (k+τ)
  let B := I.image (fun j => k+τ+j)
  have hd : Disjoint A B := by
    refine Finset.disjoint_left.mpr ?_
    intro i hi hj
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hj
    have := (Finset.mem_Ico.mp hi).2
    omega
  let a : Fin τ → A := fun i => ⟨k+i.val, Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩
  let b : I → B := fun i => ⟨k+τ+i.val, Finset.mem_image.mpr ⟨i.val, i.2, rfl⟩⟩
  exact (h.indepFun_finset A B hd (fun i => measurable_pi_apply i)).comp
    (φ := fun x i => x (a i)) (ψ := fun x i => x (b i)) (by fun_prop) (by fun_prop)

private lemma full_tail_factor (hT : 1 ≤ T) (q : ProbabilityMeasure (Fin T → ℝ))
    (k τ : ℕ) (g : (Fin τ → Fin T → ℝ) → ENNReal) (hg : Measurable g)
    (F : FTree T α) (v : ℝ) (l : List FOut) :
    (∫⁻ ms : ℕ → Fin T → ℝ, g (fun i => ms (k+i)) *
      ENNReal.ofReal (F.dens v (blocksToSeq T ms) (k+τ) l)
      ∂(Measure.infinitePi fun _ : ℕ => (q : Measure (Fin T → ℝ)))) =
    (∫⁻ x, g x ∂(Measure.pi fun _ : Fin τ => (q : Measure (Fin T → ℝ)))) *
      fullLaw F v q (k+τ) l := by
  let P := Measure.infinitePi fun _ : ℕ => (q : Measure (Fin T → ℝ))
  let proj := fun ms : ℕ → Fin T → ℝ => fun i : Fin τ => ms (k+i)
  let tail := fun ms : ℕ → Fin T → ℝ => fun j => ms (k+τ+j)
  let pad := fun ms : ℕ → Fin T → ℝ => fun j => ms (j-(k+τ))
  let f := fun ms => ENNReal.ofReal (F.dens v (blocksToSeq T ms) (k+τ) l)
  have hproj : Measurable proj := by unfold proj; fun_prop
  have htail : Measurable tail := by unfold tail; fun_prop
  have hpad : Measurable pad := by unfold pad; fun_prop
  have hd := (full_dens_cont F v (k+τ) l).measurable.ennreal_ofReal
  have hf : Measurable f := hd.comp (measurable_blocksToSeq T)
  have htail_eq : (f ∘ pad) ∘ tail = f := by
    funext ms
    apply congrArg ENNReal.ofReal
    apply full_dens_congr
    intro i hi
    have hdiv := (Nat.le_div_iff_mul_le hT).mpr hi
    simp only [blocksToSeq, dif_pos (show 0 < T from hT), pad, tail, Nat.add_sub_of_le hdiv]
  have hi : IndepFun (g ∘ proj) f P := by
    have h := (full_indep q k τ).comp hg (hf.comp hpad)
    change IndepFun (g ∘ proj) ((f ∘ pad) ∘ tail) P at h
    rwa [htail_eq] at h
  have hmap : P.map proj = Measure.pi fun _ : Fin τ => (q : Measure (Fin T → ℝ)) := by
    unfold P proj
    rw [Measure.map_infinitePi_infinitePi_of_inj (f := fun i : Fin τ => k+i.val)
      (by intro i j e; exact Fin.ext (Nat.add_left_cancel e)), Measure.infinitePi_eq_pi]
  rw [fullLaw, blockSignal, lintegral_map hd (measurable_blocksToSeq T), ← hmap,
    lintegral_map hg hproj]
  exact lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun (hg.comp hproj) hf hi

theorem fullLaw_block {S : ℝ} (hT : 1 ≤ T) (B : TTree) (N : List TOut → FTree T α)
    (v : ℝ) (hv : 0 ≤ v) (q : ProbabilityMeasure (Fin T → ℝ)) (k : ℕ)
    (hB : B.Valid S ((k+1)*T) (k*T)) (ys : List TOut) (l : List FOut) :
    fullLaw (.block B N) v q k (.inr ys :: l) =
      B.leafLaw v q ys * fullLaw (N ys) v q (k+1) l := by
  let f := fun x : Fin T → ℝ => ENNReal.ofReal (B.dens v (extendBlock x) 0 ys)
  have hf : Measurable f := by
    apply (HTLeaf.continuous_dens B v 0 ys).measurable.ennreal_ofReal.comp (f := extendBlock)
    apply measurable_pi_lambda
    intro i
    unfold extendBlock
    split
    · exact measurable_pi_apply _
    · exact measurable_const
  have he := measurePreserving_eval (fun _ : Fin 1 => (q : Measure (Fin T → ℝ))) 0
  have hleaf : B.leafLaw v q ys =
      ∫⁻ x, (f ∘ Function.eval (0 : Fin 1)) x
        ∂Measure.pi (fun _ : Fin 1 => (q : Measure (Fin T → ℝ))) := by
    change (∫⁻ x, f x ∂(q : Measure (Fin T → ℝ))) = _
    exact (congrArg (fun μ => ∫⁻ x, f x ∂μ) he.map_eq.symm).trans
      (lintegral_map hf he.measurable)
  rw [hleaf, ← full_tail_factor hT q k 1 _ (hf.comp he.measurable) (N ys) v l]
  rw [fullLaw, blockSignal, lintegral_map
    (full_dens_cont (.block B N) v k (.inr ys :: l)).measurable.ennreal_ofReal
    (measurable_blocksToSeq T)]
  refine lintegral_congr fun ms => ?_
  have hB' : B.Valid S (k*T+T) (k*T+0) := by
    simpa only [Nat.add_mul, Nat.one_mul, Nat.add_zero] using hB
  rw [FTree.dens, ENNReal.ofReal_mul (pwDens_nonneg B hv _ _ _)]
  exact congrArg₂ (· * ·) (congrArg ENNReal.ofReal (full_proj_block hT ms B v S k 0 hB' ys)) rfl

theorem fullLaw_cond3 (hT : 1 ≤ T) (τ : ℕ) (a b : Fin τ → Fin T → ℝ)
    (N : E2 → FTree T α) (v : ℝ) (hv : 0 ≤ v) (q : ProbabilityMeasure (Fin T → ℝ))
    (k : ℕ) (y : E2) (l : List FOut) :
    fullLaw (.cond3 τ a b N) v q k (.inl y :: l) =
      (∫⁻ ms, ENNReal.ofReal (g2 (vec2 (∑ i, a i ⬝ᵥ ms i) (∑ i, b i ⬝ᵥ ms i)) v y)
        ∂(Measure.pi fun _ : Fin τ => (q : Measure (Fin T → ℝ)))) *
      fullLaw (N y) v q (k+τ) l := by
  let d := fun (a : Fin τ → Fin T → ℝ) (ms : Fin τ → Fin T → ℝ) => ∑ i, a i ⬝ᵥ ms i
  have hd (c : Fin τ → Fin T → ℝ) : Continuous (d c) := by
    unfold d dotProduct
    fun_prop
  have hg := (full_gauss_cont (d a) (d b) (hd a) (hd b) v y).measurable.ennreal_ofReal
  rw [← full_tail_factor hT q k τ _ hg (N y) v l, fullLaw, blockSignal,
    lintegral_map (full_dens_cont (.cond3 τ a b N) v k (.inl y :: l)).measurable.ennreal_ofReal
      (measurable_blocksToSeq T)]
  refine lintegral_congr fun ms => ?_
  simp only [FTree.dens, full_proj hT]
  rw [ENNReal.ofReal_mul (by unfold g2; positivity)]
  rfl

end SqueezeSense
end

-- RGameTree
section
namespace SqueezeSense
open MeasureTheory

def RGameBound {T : ℕ} (z : ℝ) (q : (Fin T → Bool) → ProbabilityMeasure (Fin T → ℝ))
    (C : ℝ) (n : ℕ) (F : FTree T ((Fin T → Bool) → Bool)) : Prop :=
  F.runI (fun l => ∑ s ∈ nonzeroStrs T,
    2 * max (F.leafLaw (vz z) (q (zeroStr T)) l) (F.leafLaw (vz z) (q s) l)) ≤
    2 * (nonzeroStrs T).card + 2 * (nonzeroStrs T).card * ENNReal.ofReal C * n

private lemma r_coin_budget {T : ℕ} (C : ℝ) :
    RowBudget (T := T) intE2 (fun _ y => ENNReal.ofReal (coinDens y)) 0 C := by
  intro a b _ hb
  have hf : (∑ s, b s) ≠ ⊤ := ENNReal.sum_ne_top.mpr (fun s _ => hb s)
  simp only [ediff, tsub_self, add_zero, Finset.sum_const_zero, mul_zero, zero_add,
    Nat.cast_zero, ← Finset.sum_mul, lower_intE2.const_mul _ _ hf, coin_total, mul_one, le_refl]

private lemma r_coin_law {T : ℕ} {α : Type} (N : E2 → FTree T α) (v : ℝ)
    (q : ProbabilityMeasure (Fin T → ℝ)) (k : ℕ) (y : E2) (l : List FOut) :
    fullLaw (.coin N) v q k (.inl y :: l) =
      ENNReal.ofReal (coinDens y) * fullLaw (N y) v q k l := by
  have h : 0 ≤ coinDens y := by unfold coinDens; split <;> norm_num
  simp only [fullLaw, FTree.dens, ENNReal.ofReal_mul h,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- Carry arbitrary likelihood weights through the tree. Each observation
updates both weights before the continuation bound is applied. -/
private theorem r_game_weighted (h27 : L27) (step : GameStep) {T : ℕ} (hT : 1 ≤ T)
    (z : ℝ) (hz : 1 ≤ z) (q : (Fin T → Bool) → ProbabilityMeasure (Fin T → ℝ))
    (C : ℝ) (hB : RBlockBudget z q C) (n k : ℕ)
    (F : FTree T ((Fin T → Bool) → Bool)) (hF : F.Valid ((n * T : ℕ) : ℝ) n k)
    (a : ENNReal) (b : (Fin T → Bool) → ENNReal) :
    F.runI (fun l => ∑ s ∈ nonzeroStrs T,
      2 * max (a * fullLaw F (vz z) (q (zeroStr T)) k l)
        (b s * fullLaw F (vz z) (q s) k l)) ≤
    (∑ s ∈ nonzeroStrs T, 2 * max a (b s)) +
      a * (2 * (nonzeroStrs T).card * ENNReal.ofReal C) * ((n-k : ℕ) : ENNReal) := by
  have hv : 0 ≤ vz z := by unfold vz; positivity
  induction F generalizing k a b with
  | stop x =>
    rw [FTree.Valid] at hF
    have hm (q' : ProbabilityMeasure (Fin T → ℝ)) : blockSignal T q' Set.univ = 1 := by
      rw [blockSignal, Measure.map_apply (measurable_blocksToSeq T) MeasurableSet.univ,
        Set.preimage_univ, measure_univ]
    simp [FTree.runI, fullLaw, FTree.dens, hm, hF]
  | coin N ih =>
    rw [FTree.Valid] at hF
    simp only [FTree.runI, r_coin_law]
    have hs := step hT lower_intE2 (r_coin_budget (T := T) C) a b (n-k)
    rw [Nat.zero_add] at hs
    refine le_trans (lower_intE2.mono fun y => ?_) hs
    simpa only [mul_assoc] using ih y k (hF y) (a * ENNReal.ofReal (coinDens y))
      (fun s => b s * ENNReal.ofReal (coinDens y))
  | cond3 τ u w N ih =>
    rw [FTree.Valid] at hF
    obtain ⟨hτ, hle, huw, _, hn⟩ := hF
    simp only [FTree.runI, fullLaw_cond3 hT τ u w N _ hv]
    have hs := step hT lower_intE2 (r_cond_budget h27 hT z hz q C hB τ hτ u w huw)
      a b (n - (k + τ))
    rw [show τ + (n - (k + τ)) = n-k by omega] at hs
    refine le_trans (lower_intE2.mono fun y => ?_) hs
    simp only [← mul_assoc _ _ (fullLaw _ _ _ _ _)]
    exact ih y (k+τ) (hn y) _ _
  | block B N ih =>
    rw [FTree.Valid] at hF
    obtain ⟨hle, hb, hn⟩ := hF
    simp only [FTree.runI, fullLaw_block hT B N _ hv _ _ hb]
    have hr : RowBudget B.runI (fun s => B.leafLaw (vz z) (q s)) 1 C := by
      intro x d hx hd
      simpa only [Nat.cast_one, mul_one] using hB B (full_block_rebase hb) x d hx hd
    have hs := step hT (lower_runT B) hr a b (n - (k + 1))
    rw [show 1 + (n - (k + 1)) = n-k by omega] at hs
    refine le_trans ((lower_runT B).mono fun y => ?_) hs
    simpa only [mul_assoc] using ih y (k+1) (hn y) (a * B.leafLaw (vz z) (q (zeroStr T)) y)
      (fun s => b s * B.leafLaw (vz z) (q s) y)

theorem r_game_bound (h27 : L27) (step : GameStep) {T : ℕ} (hT : 1 ≤ T)
    (z : ℝ) (hz : 1 ≤ z) (q : (Fin T → Bool) → ProbabilityMeasure (Fin T → ℝ))
    (C : ℝ) (hB : RBlockBudget z q C) (n : ℕ)
    (F : FTree T ((Fin T → Bool) → Bool)) (hF : F.Valid ((n * T : ℕ) : ℝ) n 0) :
    RGameBound z q C n F := by
  have h := r_game_weighted h27 step hT z hz q C hB n 0 F hF 1 (fun _ => 1)
  unfold RGameBound
  simpa only [FTree.leafLaw, fullLaw, one_mul, max_self, mul_one, Finset.sum_const, nsmul_eq_mul,
    Nat.sub_zero, mul_comm ((nonzeroStrs T).card : ENNReal) 2] using h

end SqueezeSense
end

-- RGameConclusion
section
namespace SqueezeSense
open MeasureTheory

private lemma r_guess_bound {T : ℕ} (z : ℝ)
    (q : (Fin T → Bool) → ProbabilityMeasure (Fin T → ℝ))
    (F : FTree T ((Fin T → Bool) → Bool)) (s : Fin T → Bool) :
    4 * ((1 / 2 : ENNReal) *
      (F.runProb (vz z) (q (zeroStr T)) (fun a => !(a s)) +
       F.runProb (vz z) (q s) (fun a => a s))) ≤
    F.runI (fun l => 2 * max (F.leafLaw (vz z) (q (zeroStr T)) l)
      (F.leafLaw (vz z) (q s) l)) := by
  have h4 : (4:ENNReal) * (1/2) = 2 := by
    rw [show (4:ENNReal) = 2*2 by norm_num, mul_assoc, one_div,
      ENNReal.mul_inv_cancel (by norm_num) (by simp), mul_one]
  rw [← mul_assoc, h4, (lower_runF F).const_mul 2 _ (by simp)]
  apply mul_le_mul_right
  unfold FTree.runProb
  refine ((lower_runF F).add_le _ _).trans ((lower_runF F).mono ?_)
  intro l
  unfold FTree.ansInd
  cases F.ans l with
  | none => simp
  | some a => cases hs : a s <;> simp [hs]

/-- The success criterion forces the sum of the pointwise larger of the two
leaf densities to be large. Lower-integral superadditivity suffices throughout. -/
theorem r_game_conclusion {T : ℕ} (hT : 1 ≤ T) (z : ℝ)
    (q : (Fin T → Bool) → ProbabilityMeasure (Fin T → ℝ))
    (C : ℝ) (hC : 0 < C) (n : ℕ) (F : FTree T ((Fin T → Bool) → Bool))
    (hg : RGameBound z q C n F) (hsucc : (2 / 3 : ENNReal) ≤ run26 (vz z) F q) :
    1 / (3 * C) ≤ n := by
  let S := nonzeroStrs T
  have hcard : S.card = 2^T - 1 := by
    unfold S
    rw [nonzeroStrs, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp
  have hn : 0 < S.card := by
    rw [hcard]
    exact Nat.sub_pos_of_lt (one_lt_pow₀ (by norm_num) (show T ≠ 0 by omega))
  have he : (S.card : ENNReal) = (2:ENNReal)^T-1 := by rw [hcard, ENNReal.natCast_sub]; simp
  unfold run26 avgNonzero at hsucc
  rw [← he] at hsucc
  have h := mul_le_mul_right ((ENNReal.le_div_iff_mul_le
    (Or.inl (by positivity)) (Or.inl (by simp))).mp hsucc) 4
  rw [Finset.mul_sum] at h
  have hup : (4:ENNReal) * (2/3 * S.card) ≤ 2 * S.card + 2 * S.card * ENNReal.ofReal C * n := by
    refine h.trans ((Finset.sum_le_sum (fun s _ => r_guess_bound z q F s)).trans ?_)
    exact ((lower_runF F).sum_le S (fun s l => 2 * max (F.leafLaw (vz z) (q (zeroStr T)) l)
      (F.leafLaw (vz z) (q s) l))).trans hg
  have hr := ENNReal.toReal_mono (by finiteness) hup
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)] at hr
  simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_ofNat, ENNReal.toReal_ofReal hC.le] at hr
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < S.card by positivity)
  linarith only [hr]

end SqueezeSense
end

-- RGameBlock
section
namespace SqueezeSense
open MeasureTheory

/-- A weighted single-block estimate controls the success of any adaptive tree. -/
theorem r_block_solves (h27 : L27) {T : ℕ} (hT : 1 ≤ T)
    (z : ℝ) (hz : 1 ≤ z) (q : (Fin T → Bool) → ProbabilityMeasure (Fin T → ℝ))
    (C : ℝ) (hC : 0 < C) (hB : RBlockBudget z q C) (n : ℕ)
    (F : FTree T ((Fin T → Bool) → Bool)) (hF : F.Valid ((n * T : ℕ) : ℝ) n 0)
    (hsucc : (2 / 3 : ENNReal) ≤ run26 (vz z) F q) : 1 / (3 * C) ≤ n :=
  r_game_conclusion hT z q C hC n F (r_game_bound h27 game_step hT z hz q C hB n F hF) hsucc

end SqueezeSense
end

-- RGame38
section
namespace SqueezeSense

theorem run38 (h27 : L27)
    (budget : ∀ (T : ℕ), 1 ≤ T → ∀ (z : ℝ), 1 ≤ z →
      RBlockBudget z (parityLaw T) (Real.exp (-(Real.exp (-3 * z ^ 2)) * T / 90)))
    (T : ℕ) (hT : 1 ≤ T) (z : ℝ) (hz : 1 ≤ z) (n : ℕ)
    (F : FTree T ((Fin T → Bool) → Bool)) (hF : F.Valid ((n * T : ℕ) : ℝ) n 0)
    (hsucc : (2 / 3 : ENNReal) ≤ run26 (vz z) F (parityLaw T)) :
    (1 / 3) * Real.exp (Real.exp (-3 * z ^ 2) * T / 90) ≤ n := by
  have h := r_block_solves h27 hT z hz (parityLaw T)
    (Real.exp (-(Real.exp (-3 * z ^ 2)) * T / 90)) (Real.exp_pos _)
    (budget T hT z hz) n F hF hsucc
  rw [neg_mul, neg_div, Real.exp_neg] at h
  convert h using 1
  field_simp

end SqueezeSense
end

-- GameRelabel
section
open MeasureTheory ProbabilityTheory
namespace SqueezeSense

namespace FTree
variable {T : ℕ} {α β : Type}

/-- Relabel only the answers, preserving every transcript. -/
def relabel (f : α → β) : FTree T α → FTree T β
  | .stop a => .stop (f a)
  | .coin next => .coin fun y => (next y).relabel f
  | .cond3 τ a b next => .cond3 τ a b fun y => (next y).relabel f
  | .block B next => .block B fun l => (next l).relabel f

theorem relabel_valid (f : α → β) (F : FTree T α) (S : ℝ) (n k : ℕ)
    (h : F.Valid S n k) : (F.relabel f).Valid S n k := by
  induction F generalizing k with
  | stop => exact h
  | coin next ih => exact fun y => ih y k (h y)
  | cond3 τ a b next ih =>
    rw [Valid] at h
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun y => ih y _ (h.2.2.2.2 y)⟩
  | block B next ih =>
    rw [Valid] at h
    exact ⟨h.1, h.2.1, fun l => ih l _ (h.2.2 l)⟩

theorem relabel_dens (f : α → β) (F : FTree T α) (v : ℝ) (m : ℕ → ℝ)
    (k : ℕ) (l : List FOut) :
    (F.relabel f).dens v m k l = F.dens v m k l := by
  induction F generalizing l k with
  | stop => cases l <;> rfl
  | coin next ih | cond3 _ _ _ next ih | block _ next ih =>
    cases l with
    | nil => rfl
    | cons x xs => cases x <;> simp [relabel, dens, ih]

theorem relabel_ans (f : α → β) (F : FTree T α) (l : List FOut) :
    (F.relabel f).ans l = (F.ans l).map f := by
  induction F generalizing l with
  | stop => cases l <;> rfl
  | coin next ih | cond3 _ _ _ next ih | block _ next ih =>
    cases l with
    | nil => rfl
    | cons x xs => cases x <;> simp [relabel, ans, ih]

theorem relabel_success (f : α → β) (F : FTree T α) (v : ℝ)
    (q : ProbabilityMeasure (Fin T → ℝ)) (g : β → Bool) :
    (F.relabel f).succProb v q g = F.succProb v q (fun a => g (f a)) := by
  unfold succProb
  congr 1
  funext l
  simp only [leafLaw, relabel_dens, ansInd, relabel_ans]
  cases F.ans l <;> rfl
end FTree

theorem avg_constant {T : ℕ} (hT : 1 ≤ T) (r : ENNReal) :
    avgNonzero (T := T) (fun _ => r) = r := by
  have hcard : (nonzeroStrs T).card = 2 ^ T - 1 := by
    rw [nonzeroStrs, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp
  have ht : 1 < (2 : ℕ) ^ T := one_lt_pow₀ (by norm_num) (by omega)
  have hne : ((2 ^ T - 1 : ℕ) : ENNReal) ≠ 0 := by exact_mod_cast (show 2 ^ T - 1 ≠ 0 by omega)
  have hh : ((2 ^ T - 1 : ℕ) : ENNReal) = 2 ^ T - 1 := by
    rw [ENNReal.natCast_sub]
    simp
  unfold avgNonzero
  rw [Finset.sum_const, nsmul_eq_mul, hcard, ← hh, mul_comm, ENNReal.mul_div_cancel_right hne (by simp)]

theorem avg_mono {T : ℕ} {f g : (Fin T → Bool) → ENNReal}
    (h : ∀ s, s ≠ zeroStr T → f s ≤ g s) : avgNonzero f ≤ avgNonzero g :=
  ENNReal.div_le_div_right (Finset.sum_le_sum fun s hs => h s (Finset.mem_filter.mp hs).2) _

theorem testing_l1_ne_pos {T : ℕ} (p q : PMF (Fin T → Bool)) (hne : p ≠ q) :
    0 < l1Dist p q := by
  obtain ⟨s, hs⟩ := Function.ne_iff.mp (show (⇑p) ≠ (⇑q) from fun h => hne (DFunLike.coe_injective h))
  have hne' : (p s).toReal ≠ (q s).toReal :=
    fun h => hs ((ENNReal.toReal_eq_toReal_iff' (p.apply_ne_top s) (q.apply_ne_top s)).mp h)
  exact Finset.sum_pos' (fun i _ => abs_nonneg _) ⟨s,Finset.mem_univ _,abs_pos.mpr (sub_ne_zero.mpr hne')⟩

end SqueezeSense
end

-- RGameRelabel
section
namespace SqueezeSense
open MeasureTheory ProbabilityTheory

namespace FTree
variable {T : ℕ} {α β : Type}

theorem relabel_runI (f : α → β) (F : FTree T α) (g : List FOut → ENNReal) :
    (F.relabel f).runI g = F.runI g := by
  induction F generalizing g with
  | stop => rfl
  | coin next ih | cond3 _ _ _ next ih | block _ next ih =>
    simp only [relabel, runI, ih]

theorem relabel_runProb (f : α → β) (F : FTree T α) (v : ℝ)
    (q : ProbabilityMeasure (Fin T → ℝ)) (g : β → Bool) :
    (F.relabel f).runProb v q g = F.runProb v q (fun a => g (f a)) := by
  unfold runProb
  rw [relabel_runI]
  congr 1
  funext l
  simp only [leafLaw, relabel_dens, ansInd, relabel_ans]
  cases F.ans l <;> rfl

end FTree

end SqueezeSense
end

-- TreeShift
section
namespace SqueezeSense

private theorem shift_U_aux {S t r : ℝ} {U : UTree} (h : U.Valid S (t + 1) r) :
    U.Valid 1 1 (r - t) := by
  induction U generalizing r with
  | leaf =>
    rw [UTree.Valid] at h ⊢
    linarith
  | coin next ih =>
    rw [UTree.Valid] at h ⊢
    exact fun y => ih y (h y)
  | exp d a b next ih =>
    rw [UTree.Valid] at h ⊢
    obtain ⟨hd, he, hs, _, hnext⟩ := h
    refine ⟨hd, by linarith, hs, Or.inl (by linarith), fun y => ?_⟩
    rw [show r - t + d = r + d - t by ring]
    exact ih y (hnext y)

/-- Rebase an embedded unit-time subtree to the interval [0, 1]. -/
theorem unit_shift_valid {S : ℝ} {t : ℕ} {U : UTree}
    (hU : U.Valid S ((t+1:ℕ):ℝ) (t:ℝ)) : U.Valid 1 1 0 := by
  rw [Nat.cast_add, Nat.cast_one] at hU
  simpa using shift_U_aux hU

end SqueezeSense
end

-- WalshParity
section
namespace SqueezeSense
open MeasureTheory

variable {T : ℕ}

private theorem measurableBitsEmbedding : MeasurableEmbedding (bitsToReal (T := T)) := by
  refine ⟨?_, measurable_of_countable _, fun s _ => ((Set.to_countable s).image _).measurableSet⟩
  intro a b h
  funext i
  have hi : bit (a i) = bit (b i) := congrFun h i
  cases ha : a i <;> cases hb : b i <;> simp [bit, ha, hb] at hi ⊢

theorem leafParity_eq (s : Fin T → Bool) (B : TTree) {v : ℝ} (hv : 0 ≤ v)
    (l : List TOut) :
    B.leafLaw v (parityLaw T s) l = ENNReal.ofReal
      ((∑ x ∈ parityClass s, B.dens v (extendBlock (bitsToReal x)) 0 l) / (parityClass s).card) := by
  have hn : (parityClass s).Nonempty := ⟨_, zero_mem_parityClass s⟩
  have hc : 0 < ((parityClass s).card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hn
  let P := PMF.uniformOfFinset (parityClass s) hn
  change (∫⁻ x, ENNReal.ofReal (B.dens v (extendBlock x) 0 l) ∂(P.toMeasure.map bitsToReal)) = _
  rw [measurableBitsEmbedding.lintegral_map, lintegral_fintype,
    ENNReal.ofReal_div_of_pos hc, ENNReal.ofReal_natCast,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => pwDens_nonneg _ hv _ _ _), div_eq_mul_inv, Finset.sum_mul]
  simp only [P, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.uniformOfFinset_apply, mul_ite, mul_zero, ← Finset.sum_filter]
  simp

private theorem ediff_ofReal {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ediff (ENNReal.ofReal a) (ENNReal.ofReal b) = ENNReal.ofReal |a-b| := by
  unfold ediff
  rw [← ENNReal.ofReal_sub _ hb, ← ENNReal.ofReal_sub _ ha]
  rcases le_total a b with h|h
  · rw [ENNReal.ofReal_of_nonpos (sub_nonpos.mpr h), zero_add, abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
  · rw [ENNReal.ofReal_of_nonpos (sub_nonpos.mpr h), add_zero, abs_of_nonneg (sub_nonneg.mpr h)]

/-- For each nonzero secret, the change in the transcript density is exactly
the Walsh coefficient of the likelihood at that secret. -/
private theorem leafParity_diff (s : Fin T → Bool) (hs : s ≠ zeroStr T)
    (B : TTree) {v : ℝ} (hv : 0 ≤ v) (l : List TOut) :
    ediff (B.leafLaw v (parityLaw T s) l) (B.leafLaw v (parityLaw T (zeroStr T)) l) =
      ENNReal.ofReal |walshCoeff (fun x : Fin T → Bool => B.dens v (extendBlock (bitsToReal x)) 0 l) s| := by
  let f := fun x : Fin T → Bool => B.dens v (extendBlock (bitsToReal x)) 0 l
  have h₀ : parityClass (zeroStr T) = Finset.univ := by simp [parityClass, dotOdd, dotNat, zeroStr]
  have hf (r : Fin T → Bool) : 0 ≤ (∑ x ∈ parityClass r, f x) / (parityClass r).card :=
    div_nonneg (Finset.sum_nonneg fun _ _ => pwDens_nonneg _ hv _ _ _) (by positivity)
  rw [leafParity_eq s B hv, leafParity_eq (zeroStr T) B hv, ediff_ofReal (hf s) (hf (zeroStr T))]
  change ENNReal.ofReal |(∑ x ∈ parityClass s, f x) / (parityClass s).card -
    (∑ x ∈ parityClass (zeroStr T), f x) / (parityClass (zeroStr T)).card| = _
  rw [h₀, parityClass, parity_weighted_sum f s false, parity_card_real s hs false]
  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
    Nat.cast_ofNat, sgn, Bool.false_eq_true, if_false]
  change _ = ENNReal.ofReal |walshCoeff f s|
  unfold walshCoeff avgAll
  congr 2
  ring

theorem parity_leaf : L30 := by
  intro T hT z _ B hB l
  have hv : 0 ≤ vz z := by unfold vz; positivity
  let f := fun x : Fin T → Bool => B.dens (vz z) (extendBlock (bitsToReal x)) 0 l
  have ht : 1 < (2:ℝ)^T := one_lt_pow₀ (by norm_num) (by omega)
  rw [avgNonzero, Finset.sum_congr (s₁ := nonzeroStrs T) rfl (fun s hs =>
    leafParity_diff s (Finset.mem_filter.mp hs).2 B hv l), ← walshAvg_dens B hB hv l]
  have he : (2:ENNReal)^T - 1 = ENNReal.ofReal ((2:ℝ)^T-1) := by
    rw [ENNReal.ofReal_sub _ (by norm_num), ENNReal.ofReal_pow (by norm_num)]
    norm_num
  rw [he, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _),
    ← ENNReal.ofReal_div_of_pos (sub_pos.mpr ht)]
  apply ENNReal.ofReal_le_ofReal
  change (∑ s ∈ nonzeroStrs T, |walshCoeff f s|) / ((2:ℝ)^T-1) ≤
    1 / (1 - (2 : ℝ)⁻¹ ^ T) * walshAvg f
  calc
    _ ≤ (∑ s, |walshCoeff f s|) / ((2:ℝ)^T-1) :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => abs_nonneg _)) (sub_nonneg.mpr ht.le)
    _ = _ := by
      unfold walshAvg avgAll
      rw [inv_pow]
      have hne : (2:ℝ)^T - 1 ≠ 0 := (sub_pos.mpr ht).ne'
      field_simp
end SqueezeSense
end

-- UnitLinear
section
namespace SqueezeSense
open MeasureTheory
namespace UnitLinear

/-- Node kernels are normalised with respect to Lebesgue measure. No regularity is
required for the map from an observation to the next tree. -/
structure Law (K : ℝ → E2 → ℝ) : Prop where
  meas : Measurable (Function.uncurry K)
  cont : ∀ y, Continuous (fun m => K m y)
  nonneg : ∀ m y, 0 ≤ K m y
  total : ∀ m, intE2 (fun y => ENNReal.ofReal (K m y)) = 1

private lemma Law.mass {K : ℝ → E2 → ℝ} (hK : Law K) (m : ℝ) :
    Integrable (K m) volume ∧ (∫ y, K m y) = 1 := by
  have hm : Measurable (K m) := hK.meas.comp (measurable_const.prodMk measurable_id)
  have hp : 0 ≤ᵐ[volume] K m := ae_of_all _ (hK.nonneg m)
  have he := hK.total m
  unfold intE2 at he
  exact ⟨⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hp).2 (by rw [he]; simp)⟩,
    by rw [integral_eq_lintegral_of_nonneg_ae hp hm.aestronglyMeasurable, he, ENNReal.toReal_one]⟩

private lemma Law.mixture {K : ℝ → E2 → ℝ} (hK : Law K) (p f : ℝ → ℝ)
    (hp : Continuous p) (hf : Continuous f) :
    Integrable (fun y => ∫ x, f (p x) * K (p x) y ∂(ampLaw : Measure ℝ)) volume ∧
    (∫ y, ∫ x, f (p x) * K (p x) y ∂(ampLaw : Measure ℝ)) =
      ∫ x, f (p x) ∂(ampLaw : Measure ℝ) := by
  let F := fun (x : ℝ) (y : E2) => f (p x) * K (p x) y
  have hF : Measurable (Function.uncurry F) :=
    ((hf.comp hp).measurable.comp measurable_fst).mul
      (hK.meas.comp ((hp.measurable.comp measurable_fst).prodMk measurable_snd))
  have hI : Integrable (Function.uncurry F) ((ampLaw : Measure ℝ).prod volume) := by
    refine (integrable_prod_iff hF.aestronglyMeasurable).mpr
      ⟨ae_of_all _ fun x => (hK.mass (p x)).1.const_mul (f (p x)), ?_⟩
    have he (x : ℝ) : (∫ y, ‖F x y‖) = ‖f (p x)‖ := by
      simp only [F, norm_mul, Real.norm_eq_abs, abs_of_nonneg (hK.nonneg _ _)]
      rw [integral_const_mul, (hK.mass (p x)).2, mul_one]
    simp only [Function.uncurry, he]
    exact (hf.comp hp).norm.integrableOn_Icc
  refine ⟨hI.integral_prod_right, (integral_integral_swap (f := F) hI).symm.trans ?_⟩
  simp only [F, integral_const_mul, (hK.mass _).2, mul_one]

noncomputable def mass (p q : ℝ → ℝ) (r a b c : ℝ) (f : ℝ → ℝ) : ℝ :=
  a * (∫ x, f (p x) ∂(ampLaw : Measure ℝ)) + b * (∫ x, f (q x) ∂(ampLaw : Measure ℝ)) - c * f r

lemma conserve {K : ℝ → E2 → ℝ} (hK : Law K) (p q : ℝ → ℝ)
    (hp : Continuous p) (hq : Continuous q) (r a b c : ℝ) (f : ℝ → ℝ) (hf : Continuous f) :
    Integrable (fun y => mass p q r a b c (fun m => f m * K m y)) volume ∧
    (∫ y, mass p q r a b c (fun m => f m * K m y)) = mass p q r a b c f := by
  obtain ⟨h₁, e₁⟩ := hK.mixture p f hp hf
  obtain ⟨h₂, e₂⟩ := hK.mixture q f hq hf
  obtain ⟨hi, he⟩ := hK.mass r
  have hL : Integrable (fun y => a * (∫ x, f (p x) * K (p x) y ∂(ampLaw : Measure ℝ)) +
      b * (∫ x, f (q x) * K (q x) y ∂(ampLaw : Measure ℝ))) volume :=
    (h₁.const_mul a).add (h₂.const_mul b)
  have hR := (hi.const_mul (f r)).const_mul c
  refine ⟨hL.sub hR, ?_⟩
  unfold mass
  rw [integral_sub hL hR, integral_add (h₁.const_mul a) (h₂.const_mul b), integral_const_mul,
     integral_const_mul b, integral_const_mul c, integral_const_mul (f r), he, mul_one, e₁, e₂]

lemma coin_law : Law (fun _ => coinDens) := by
  have hm (i : Fin 2) : Measurable fun y : E2 => y i :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) i).measurable
  have hc : Measurable coinDens := by
    unfold coinDens
    exact Measurable.ite ((measurableSet_le measurable_const (hm 0)).inter
      ((measurableSet_le (hm 0) measurable_const).inter
        ((measurableSet_le measurable_const (hm 1)).inter
          (measurableSet_le (hm 1) measurable_const)))) measurable_const measurable_const
  refine ⟨hc.comp measurable_snd, fun _ => continuous_const, ?_, fun _ => coin_total⟩
  intros
  unfold coinDens
  split <;> norm_num

lemma gauss_law (z : ℝ) (hz : 1 ≤ z) (a b : ℝ) :
    Law (fun m => g2 (vec2 (m*a) (m*b)) (vz z)) := by
  have hm : Continuous (fun m : ℝ => vec2 (m*a) (m*b)) := by
    unfold vec2
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
      (f := fun m : ℝ => ![m*a,m*b]) ?_
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop
  have hv : 0 < vz z := by
    have : 0 < z := by linarith
    unfold vz
    positivity
  refine ⟨?_, ?_, ?_, fun m => gauss_total _ _ hv⟩
  · apply Continuous.measurable
    change Continuous (fun x : ℝ × E2 => g2 (vec2 (x.1*a) (x.1*b)) (vz z) x.2)
    unfold g2
    exact continuous_const.mul
      ((((continuous_snd.sub (hm.comp continuous_fst)).norm.pow 2).neg.div_const _).rexp)
  · intro y
    unfold g2
    exact continuous_const.mul ((((continuous_const.sub hm).norm.pow 2).neg.div_const _).rexp)
  · intros; unfold g2; positivity

variable {Φ : (ℝ → ℝ) → ℝ} {v : ℝ}
private def Good (Φ : (ℝ → ℝ) → ℝ) (v : ℝ) (U : UTree) : Prop :=
    ∀ (f : ℝ → ℝ), Continuous f → (∀ l : List E2, 0 ≤ Φ (fun m => f m * U.dens v m l)) →
      0 ≤ Φ f ∧ uInt (fun l => ENNReal.ofReal (Φ (fun m => f m * U.dens v m l))) ≤
        ENNReal.ofReal (Φ f)

private lemma step (h₀ : Φ (fun _ => 0) = 0)
    (hΦ : ∀ (K : ℝ → E2 → ℝ), Law K → ∀ (f : ℝ → ℝ), Continuous f →
      Integrable (fun y => Φ (fun m => f m * K m y)) volume ∧
      (∫ y, Φ (fun m => f m * K m y)) = Φ f)
    (U : UTree) (K : ℝ → E2 → ℝ) (hK : Law K) (N : E2 → UTree)
    (he : ∀ m, U.dens v m [] = 0)
    (hn : ∀ m y l, U.dens v m (y::l) = K m y * (N y).dens v m l)
    (ih : ∀ y, Good Φ v (N y)) : Good Φ v U := by
  intro f hf h
  let F := fun y m => f m * K m y
  have eq (y : E2) (l : List E2) :
      (fun m => f m * U.dens v m (y::l)) =
      (fun m => F y m * (N y).dens v m l) := by
    funext m
    rw [hn, ← mul_assoc]
  have hh (y : E2) := ih y (F y) (hf.mul (hK.cont y))
    (fun l => (eq y l) ▸ h (y::l))
  have hpos : ∀ y, 0 ≤ Φ (F y) := fun y => (hh y).1
  obtain ⟨hint, hsum⟩ := hΦ K hK f hf
  constructor
  · rw [← hsum]
    exact integral_nonneg hpos
  · refine (uInt_cons_le _).trans ?_
    simp only [he, mul_zero, h₀, ENNReal.ofReal_zero, zero_add, eq]
    refine (lower_intE2.mono (fun y => (hh y).2)).trans ?_
    unfold intE2
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hpos), hsum]

/-- A nonnegative terminal payoff coming from a signed linear combination
of signal laws is bounded by its starting signed mass. The inductive
claim also establishes nonnegativity after each partial transcript. -/
private theorem good (z : ℝ) (hz : 1 ≤ z) (p q : ℝ → ℝ) (hp : Continuous p)
    (hq : Continuous q) (r a b c : ℝ) (U : UTree) :
    Good (mass p q r a b c) (vz z) U := by
  have h₀ : mass p q r a b c (fun _ => 0) = 0 := by simp [mass]
  have hΦ := fun K (hK : Law K) => conserve hK p q hp hq r a b c
  induction U with
  | leaf =>
      intro f _ h
      refine ⟨by simpa [UTree.dens] using h [], (uInt_cons_le _).trans ?_⟩
      simp only [UTree.dens, mul_one, mul_zero, h₀, ENNReal.ofReal_zero, lower_uInt.zero,
        lower_intE2.zero, add_zero, le_refl]
  | coin N ih =>
    exact step h₀ hΦ _ _ coin_law N (fun _ => rfl) (fun _ _ _ => rfl) ih
  | exp d a' b' N ih =>
    exact step h₀ hΦ _ _ (gauss_law z hz a' b') N (fun _ => rfl) (fun _ _ _ => rfl) ih

end UnitLinear

theorem unit_linear (z : ℝ) (hz : 1 ≤ z) (U : UTree) (_hU : U.Valid 1 1 0)
    (p q : ℝ → ℝ) (hp : Continuous p) (hq : Continuous q) (r a b c : ℝ)
    (h : ∀ ys : List E2, 0 ≤
      a * (∫ x, U.dens (vz z) (p x) ys ∂(ampLaw : Measure ℝ)) +
      b * (∫ x, U.dens (vz z) (q x) ys ∂(ampLaw : Measure ℝ)) - c * U.dens (vz z) r ys) :
    uInt (fun ys => ENNReal.ofReal (
      a * (∫ x, U.dens (vz z) (p x) ys ∂(ampLaw : Measure ℝ)) +
      b * (∫ x, U.dens (vz z) (q x) ys ∂(ampLaw : Measure ℝ)) - c * U.dens (vz z) r ys)) ≤
      ENNReal.ofReal (a + b - c) := by
  have ht := UnitLinear.good z hz p q hp hq r a b c U (fun _ => 1) continuous_const
    (fun ys => by simpa only [UnitLinear.mass, one_mul] using h ys)
  simpa [UnitLinear.mass, integral_const, probReal_univ] using ht.2
end SqueezeSense
end

-- UnitMixture
section
namespace SqueezeSense
open MeasureTheory

private lemma unit_abs_bound {P Q R δ : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hR : 0 ≤ R) (hδ : 0 ≤ δ) (h : 4*δ*R^2 ≤ P*Q) :
    |P-Q| ≤ (1+δ)*(P+Q) - 4*δ*R := by
  have h₁ : 4*δ*R ≤ δ*P+Q := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    linarith only [mul_le_mul_of_nonneg_left h hδ, sq_nonneg (δ*P-Q)]
  have h₂ : 4*δ*R ≤ δ*Q+P := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    linarith only [mul_le_mul_of_nonneg_left h hδ, sq_nonneg (δ*Q-P)]
  rw [abs_le]
  constructor <;> linarith [mul_nonneg hδ hP, mul_nonneg hδ hQ]

theorem unit_mix_overlap (z : ℝ) (U : UTree) (hU : U.Valid 1 1 0)
    (p q : ℝ → ℝ) (hp : Continuous p) (hq : Continuous q) (r M δ : ℝ)
    (hmid : ∀ x : ℝ, (p x + q x)/2 = r)
    (hM : ∀ x ∈ Set.Icc (1/2 : ℝ) (3/2), (p x - q x)^2 ≤ M)
    (hδ : δ = Real.exp (-(5/2) * z^2 * M)/4) (ys : List E2) :
    |(∫ x, U.dens (vz z) (p x) ys ∂(ampLaw : Measure ℝ)) -
     (∫ x, U.dens (vz z) (q x) ys ∂(ampLaw : Measure ℝ))| ≤
    (1+δ)*((∫ x, U.dens (vz z) (p x) ys ∂(ampLaw : Measure ℝ)) +
           (∫ x, U.dens (vz z) (q x) ys ∂(ampLaw : Measure ℝ))) -
    4*δ*U.dens (vz z) r ys := by
  let μ : Measure ℝ := ampLaw
  let P := fun x => U.dens (vz z) (p x) ys
  let Q := fun x => U.dens (vz z) (q x) ys
  let R := U.dens (vz z) r ys
  have hP : Integrable P μ := ((unit_dens_continuous (vz z) U ys).comp hp).integrableOn_Icc
  have hQ : Integrable Q μ := ((unit_dens_continuous (vz z) U ys).comp hq).integrableOn_Icc
  have ha : ∀ᵐ x ∂μ, x ∈ Set.Icc (1/2 : ℝ) (3/2) :=
    ae_restrict_mem measurableSet_Icc
  have hd : 0 ≤ δ := by rw [hδ]; positivity
  have he : ∀ᵐ x ∂μ, |P x - Q x| ≤ (1+δ)*(P x + Q x) - 4*δ*R := by
    filter_upwards [ha] with x hx
    apply unit_abs_bound (unit_dens_nonneg _ _ _ _) (unit_dens_nonneg _ _ _ _)
      (unit_dens_nonneg _ _ _ _) hd
    have hu := unit_dens_pair z (p x) (q x) M (hM x hx) U 0 le_rfl hU ys
    rw [hmid, sub_zero, mul_one] at hu
    have h4 : 4*δ = Real.exp (-(5/2) * z^2 * M) := by rw [hδ]; ring
    rw [h4]
    exact hu
  change |(∫ x, P x ∂μ) - (∫ x, Q x ∂μ)| ≤
    (1+δ)*((∫ x, P x ∂μ) + (∫ x, Q x ∂μ)) - 4*δ*R
  rw [← integral_sub hP hQ]
  refine (abs_integral_le_integral_abs).trans ?_
  have hc : Integrable (fun _ => 4*δ*R) μ := integrable_const _
  have hab := (hP.add hQ).const_mul (1+δ)
  refine (integral_mono_ae (hP.sub hQ).abs (hab.sub hc) he).trans ?_
  change (∫ x, (1+δ)*(P+Q) x - 4*δ*R ∂μ) ≤ _
  rw [integral_sub hab hc, integral_const_mul, Pi.add_def, integral_add hP hQ, integral_const,
    probReal_univ, one_smul]

theorem unit_l41_nonneg (z : ℝ) (_hz : 1 ≤ z) (U : UTree)
    (x : Fin 1 → Bool) (ys : List E2) :
    0 ≤ pHTUnit (vz z) U x ys :=
  integral_nonneg (fun _ => unit_dens_nonneg _ _ _ _)

/-- Linear majorant for the weighted sum of average mass and absolute bias.
The subtracted density is the same for every value of the random amplitude. -/
theorem unit_mix (z : ℝ) (hz : 1 ≤ z) (U : UTree) (hU : U.Valid 1 1 0)
    (p q : ℝ → ℝ) (hp : Continuous p) (hq : Continuous q) (r M δ : ℝ)
    (hmid : ∀ x : ℝ, (p x + q x)/2 = r)
    (hM : ∀ x ∈ Set.Icc (1/2 : ℝ) (3/2), (p x - q x)^2 ≤ M)
    (hδ : δ = Real.exp (-(5/2) * z^2 * M)/4)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    uInt (fun ys => ENNReal.ofReal
      (a * (((∫ x, U.dens (vz z) (p x) ys ∂(ampLaw : Measure ℝ)) +
             (∫ x, U.dens (vz z) (q x) ys ∂(ampLaw : Measure ℝ)))/2) +
       b * (|(∫ x, U.dens (vz z) (p x) ys ∂(ampLaw : Measure ℝ)) -
             (∫ x, U.dens (vz z) (q x) ys ∂(ampLaw : Measure ℝ))|/2))) ≤
    ENNReal.ofReal (a + b * (1 - δ)) := by
  let P := fun ys => ∫ x, U.dens (vz z) (p x) ys ∂(ampLaw : Measure ℝ)
  let Q := fun ys => ∫ x, U.dens (vz z) (q x) ys ∂(ampLaw : Measure ℝ)
  let R := fun ys => U.dens (vz z) r ys
  let w := (a+b*(1+δ))/2
  let c := 2*b*δ
  have h₀ (ys : List E2) :
      0 ≤ a * ((P ys + Q ys)/2) + b * (|P ys - Q ys|/2) := by
    have hP : 0 ≤ P ys := integral_nonneg fun _ => unit_dens_nonneg _ _ _ _
    have hQ : 0 ≤ Q ys := integral_nonneg fun _ => unit_dens_nonneg _ _ _ _
    positivity
  have h₁ (ys : List E2) :
      a * ((P ys + Q ys)/2) + b * (|P ys - Q ys|/2) ≤
        w * P ys + w * Q ys - c * R ys := by
    have hd : |P ys - Q ys| ≤ (1+δ)*(P ys + Q ys) - 4*δ*R ys :=
      unit_mix_overlap z U hU p q hp hq r M δ hmid hM hδ ys
    dsimp only [w, c]
    linarith only [mul_le_mul_of_nonneg_left hd hb]
  refine le_trans ?_ ((unit_linear z hz U hU p q hp hq r w w c
    (fun ys => (h₀ ys).trans (h₁ ys))).trans ?_)
  · exact lower_uInt.mono fun ys => ENNReal.ofReal_le_ofReal (h₁ ys)
  · apply ENNReal.ofReal_le_ofReal
    exact le_of_eq (by dsimp [w,c]; ring)

theorem unit_l31 (z : ℝ) (hz : 1 ≤ z) (U : UTree) (hU : U.Valid 1 1 0)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    uInt (fun ys => ENNReal.ofReal
      (a * ((pParityUnit (vz z) U (fun _ => false) ys +
             pParityUnit (vz z) U (fun _ => true) ys)/2) +
       b * (|pParityUnit (vz z) U (fun _ => false) ys -
             pParityUnit (vz z) U (fun _ => true) ys|/2))) ≤
    ENNReal.ofReal (a + b * (1 - Real.exp (-5*z^2/2)/4)) := by
  have h := unit_mix z hz U hU (fun _ => 0) (fun _ => 1) continuous_const continuous_const
    (1/2) 1 (Real.exp (-5*z^2/2)/4) (by intro; norm_num) (by intros; norm_num)
    (by congr 2; ring) a b ha hb
  simpa [pParityUnit, bit, integral_const, probReal_univ] using h

theorem unit_l41 (z : ℝ) (hz : 1 ≤ z) (U : UTree) (hU : U.Valid 1 1 0)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    uInt (fun ys => ENNReal.ofReal
      (a * ((pHTUnit (vz z) U (fun _ => false) ys +
             pHTUnit (vz z) U (fun _ => true) ys)/2) +
       b * (|pHTUnit (vz z) U (fun _ => false) ys -
             pHTUnit (vz z) U (fun _ => true) ys|/2))) ≤
    ENNReal.ofReal (a + b * (1 - Real.exp (-45*z^2/2)/4)) := by
  have h := unit_mix z hz U hU (fun x => x) (fun x => -x) continuous_id continuous_id.neg
    0 9 (Real.exp (-45*z^2/2)/4) (by intro; ring)
    (by intro x hx; nlinarith [hx.1, hx.2]) (by congr 2; ring) a b ha hb
  simpa [pHTUnit, sgn] using h

end SqueezeSense
end

-- RUnitLinear
section
namespace SqueezeSense
open MeasureTheory

namespace RUnitLinear
open UnitLinear

private def Good (Φ : (ℝ → ℝ) → ℝ) (v : ℝ) (U : UTree) : Prop :=
    ∀ (f : ℝ → ℝ), Continuous f → (∀ l : List E2, 0 ≤ Φ (fun m => f m * U.dens v m l)) →
      0 ≤ Φ f ∧ U.runI (fun l => ENNReal.ofReal (Φ (fun m => f m * U.dens v m l))) =
        ENNReal.ofReal (Φ f)

/-- With a recursively evaluated tree, conservation at the first observation
propagates through every continuation as an equality. -/
private lemma step {Φ : (ℝ → ℝ) → ℝ} {v : ℝ}
    (hΦ : ∀ (K : ℝ → E2 → ℝ), Law K → ∀ (f : ℝ → ℝ), Continuous f →
      Integrable (fun y => Φ (fun m => f m * K m y)) volume ∧
      (∫ y, Φ (fun m => f m * K m y)) = Φ f)
    (U : UTree) (K : ℝ → E2 → ℝ) (hK : Law K) (N : E2 → UTree)
    (hr : ∀ g, U.runI g = intE2 (fun y => (N y).runI (fun l => g (y :: l))))
    (hn : ∀ m y l, U.dens v m (y::l) = K m y * (N y).dens v m l)
    (ih : ∀ y, Good Φ v (N y)) : Good Φ v U := by
  intro f hf h
  let F := fun y m => f m * K m y
  have eq (y : E2) (l : List E2) :
      (fun m => f m * U.dens v m (y::l)) =
      (fun m => F y m * (N y).dens v m l) := by
    funext m
    rw [hn, ← mul_assoc]
  have hh (y : E2) := ih y (F y) (hf.mul (hK.cont y))
    (fun l => (eq y l) ▸ h (y::l))
  have hpos : ∀ y, 0 ≤ Φ (F y) := fun y => (hh y).1
  obtain ⟨hint, hsum⟩ := hΦ K hK f hf
  constructor
  · rw [← hsum]
    exact integral_nonneg hpos
  · rw [hr]
    simp only [eq, fun y => (hh y).2]
    unfold intE2
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hpos), hsum]

private theorem good (z : ℝ) (hz : 1 ≤ z) (p q : ℝ → ℝ) (hp : Continuous p)
    (hq : Continuous q) (r a b c : ℝ) (U : UTree) :
    Good (mass p q r a b c) (vz z) U := by
  have hΦ := fun K (hK : Law K) => conserve hK p q hp hq r a b c
  induction U with
  | leaf =>
    intro f _ h
    exact ⟨by simpa [UTree.dens] using h [], by simp [UTree.runI, UTree.dens]⟩
  | coin N ih =>
    exact step hΦ _ _ coin_law N (by intro; rw [UTree.runI]) (fun _ _ _ => rfl) ih
  | exp d a' b' N ih =>
    exact step hΦ _ _ (gauss_law z hz a' b') N (by intro; rw [UTree.runI]) (fun _ _ _ => rfl) ih

theorem unit_sum_bool (f : (Fin 1 → Bool) → ℝ) :
    (∑ x, f x) = f (fun _ => false) + f (fun _ => true) := by
  let e : (Fin 1 → Bool) ≃ Bool :=
    ⟨fun x => x 0, fun b _ => b,
      fun x => funext fun i => congrArg x (Subsingleton.elim 0 i), fun _ => rfl⟩
  simpa [e, add_comm] using
    (Fintype.sum_equiv e f (fun b => f (fun _ => b)) (fun x => congrArg f (e.left_inv x).symm))

theorem unit_walsh_pos {X : Type} (p : (Fin 1 → Bool) → X → ℝ) (y : X)
    (hp : ∀ x, 0 ≤ p x y) :
    |walsh p (fun _ => false) y| = (p (fun _ => false) y + p (fun _ => true) y)/2 := by
  simp only [walsh, avgAll, unit_sum_bool, walshSign_product, Fin.prod_univ_one,
    Bool.false_eq_true, if_false, one_mul, pow_one]
  exact abs_of_nonneg (div_nonneg (add_nonneg (hp _) (hp _)) (by norm_num))

theorem unit_walsh_neg {X : Type} (p : (Fin 1 → Bool) → X → ℝ) (y : X) :
    |walsh p (fun _ => true) y| = |p (fun _ => false) y - p (fun _ => true) y|/2 := by
  simp [walsh, avgAll, unit_sum_bool, walshSign_product, sgn, abs_div,
    sub_eq_add_neg]

end RUnitLinear

theorem runit_linear (z : ℝ) (hz : 1 ≤ z) (U : UTree) (_hU : U.Valid 1 1 0)
    (p q : ℝ → ℝ) (hp : Continuous p) (hq : Continuous q) (r a b c : ℝ)
    (h : ∀ ys : List E2, 0 ≤
      a * (∫ x, U.dens (vz z) (p x) ys ∂(ampLaw : Measure ℝ)) +
      b * (∫ x, U.dens (vz z) (q x) ys ∂(ampLaw : Measure ℝ)) - c * U.dens (vz z) r ys) :
    U.runI (fun ys => ENNReal.ofReal (
      a * (∫ x, U.dens (vz z) (p x) ys ∂(ampLaw : Measure ℝ)) +
      b * (∫ x, U.dens (vz z) (q x) ys ∂(ampLaw : Measure ℝ)) - c * U.dens (vz z) r ys)) ≤
      ENNReal.ofReal (a + b - c) := by
  have ht := RUnitLinear.good z hz p q hp hq r a b c U (fun _ => 1) continuous_const
    (fun ys => by simpa only [UnitLinear.mass, one_mul] using h ys)
  simpa [UnitLinear.mass, integral_const, probReal_univ] using ht.2.le
end SqueezeSense
end

-- RWeightedUnit
section
namespace SqueezeSense
open MeasureTheory
namespace RWeightedUnit
private lemma local_unit (z : ℝ) (U : UTree) (ys : List E2) :
    localF (pParityUnit (vz z) U) ys =
      (U.dens (vz z) 0 ys + U.dens (vz z) 1 ys +
        |U.dens (vz z) 0 ys - U.dens (vz z) 1 ys|)/4 := by
  let p := pParityUnit (vz z) U
  have hp (x : Fin 1 → Bool) : 0 ≤ p x ys := unit_dens_nonneg _ _ _ _
  rw [localF_eq_avgWalsh p ys hp, avgAll, RUnitLinear.unit_sum_bool, RUnitLinear.unit_walsh_pos p ys hp,
      RUnitLinear.unit_walsh_neg]
  simp only [p, pParityUnit, bit, Bool.false_eq_true, if_false, if_true]
  ring
end RWeightedUnit

/-- Bound all three payoffs together by a signed mixture of the laws at
signals zero, one and one half. This works for lower integrals even when
the branch function of the adaptive tree need not be measurable. -/
theorem rweighted_unit (z : ℝ) (hz : 1 ≤ z) (U : UTree) (hU : U.Valid 1 1 0)
    (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    U.runI (fun ys => ENNReal.ofReal (a * localF (pParityUnit (vz z) U) ys +
      b * U.dens (vz z) 0 ys + c * U.dens (vz z) 1 ys)) ≤
    ENNReal.ofReal (a * Real.exp (-(Real.exp (-3 * z ^ 2)) * 1 / 90) + b + c) := by
  let δ := Real.exp (-5*z^2/2)/4
  let P := U.dens (vz z) 0
  let Q := U.dens (vz z) 1
  let R := U.dens (vz z) (1/2)
  let w := a*(2+δ)/4
  let g := fun ys => a * localF (pParityUnit (vz z) U) ys + b * P ys + c * Q ys
  have hg (ys) : 0 ≤ g ys := by
    have hP : 0 ≤ P ys := unit_dens_nonneg _ _ _ _
    have hQ : 0 ≤ Q ys := unit_dens_nonneg _ _ _ _
    unfold g
    rw [RWeightedUnit.local_unit]
    change 0 ≤ a * ((P ys + Q ys + |P ys - Q ys|)/4) + b * P ys + c * Q ys
    positivity
  have he (ys) : g ys ≤ (w+b) * P ys + (w+c) * Q ys - (a*δ) * R ys := by
    have hd : |P ys - Q ys| ≤ (1+δ)*(P ys + Q ys) - 4*δ*R ys := by
      simpa [integral_const, probReal_univ, P, Q, R] using unit_mix_overlap z U hU
        (fun _ => 0) (fun _ => 1) continuous_const continuous_const (1/2) 1 δ
        (by intro; norm_num) (by intros; norm_num) (by unfold δ; congr 2; ring) ys
    unfold g w
    rw [RWeightedUnit.local_unit]
    change a * ((P ys + Q ys + |P ys - Q ys|)/4) + b * P ys + c * Q ys ≤ _
    linarith only [mul_le_mul_of_nonneg_left hd ha]
  have hlin := runit_linear z hz U hU (fun _ => 0) (fun _ => 1)
      continuous_const continuous_const (1/2) (w+b) (w+c) (a*δ)
      (fun ys => by simpa [integral_const, probReal_univ, P, Q, R] using (hg ys).trans (he ys))
  simp only [integral_const, probReal_univ, one_smul] at hlin
  refine ((lower_runU U).mono (fun ys => ENNReal.ofReal_le_ofReal (he ys))).trans (hlin.trans ?_)
  apply ENNReal.ofReal_le_ofReal
  have hexp := Real.exp_le_exp.mpr (show -3 * z^2 ≤ -5 * z^2 / 2 by nlinarith [sq_nonneg z])
  have hgap : 1 - δ/2 ≤ Real.exp (-(Real.exp (-3 * z ^ 2)) * 1 / 90) := by
    unfold δ
    refine le_trans ?_ (Real.add_one_le_exp _)
    linarith [Real.exp_pos (-3*z^2)]
  unfold w
  linarith only [mul_le_mul_of_nonneg_left hgap ha]
end SqueezeSense
end

-- RWeightedParity
section
open MeasureTheory
namespace SqueezeSense
namespace RWeightedParity

private def WeightedUnit : Prop :=
  ∀ (z : ℝ) (_hz : 1 ≤ z) (U : UTree) (_hU : U.Valid 1 1 0)
    (a b c : ℝ) (_ha : 0 ≤ a) (_hb : 0 ≤ b) (_hc : 0 ≤ c),
    U.runI (fun ys => ENNReal.ofReal (a * localF (pParityUnit (vz z) U) ys +
      b * U.dens (vz z) 0 ys + c * U.dens (vz z) 1 ys)) ≤
    ENNReal.ofReal (a * Real.exp (-(Real.exp (-3 * z ^ 2)) * 1 / 90) + b + c)

private noncomputable def decay (z : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-(Real.exp (-3 * z ^ 2)) * n / 90)

private lemma decay_pos (z : ℝ) (n : ℕ) : 0 < decay z n := Real.exp_pos _

private lemma decay_mul {T t w : ℕ} (hw : t+w ≤ T) (z : ℝ) :
    decay z (T-(t+w)) * decay z w = decay z (T-t) := by
  unfold decay
  rw [← Real.exp_add, show T-t = (T-(t+w))+w by omega, Nat.cast_add]
  ring_nf

private lemma gpos (z : ℝ) (μ y : E2) : 0 ≤ g2 μ (vz z) y := by unfold g2 vz; positivity

private lemma local_nonneg {X : Type} {n : ℕ} (p : (Fin n → Bool) → X → ℝ)
    (hp : ∀ s y, 0 ≤ p s y) (y : X) : 0 ≤ localF p y := by
  rw [localF_eq_avgWalsh p y (fun x => hp x y)]
  exact div_nonneg (Finset.sum_nonneg fun x _ => abs_nonneg _) (by positivity)

private lemma fprod_nonneg (z : ℝ) (B : TTree) (l : List TOut) :
    0 ≤ B.fProd (vz z) l := by
  induction B generalizing l with
  | leaf => cases l <;> simp [TTree.fProd]
  | coin next ih =>
    cases l with
    | nil => simp [TTree.fProd]
    | cons o l =>
      cases o with
      | inl y =>
        apply mul_nonneg _ (ih y l)
        unfold coinDens
        split <;> norm_num
      | inr => simp [TTree.fProd]
  | cond2 τ a b next ih =>
    cases l with
    | nil => simp [TTree.fProd]
    | cons o l =>
      cases o with
      | inl y =>
        rw [TTree.fProd]
        exact mul_nonneg (local_nonneg _ (fun _ y => gpos z _ y) y) (ih y l)
      | inr => simp [TTree.fProd]
  | unit U next ih =>
    cases l with
    | nil => simp [TTree.fProd]
    | cons o l =>
      cases o with
      | inl => simp [TTree.fProd]
      | inr ys =>
        rw [TTree.fProd]
        exact mul_nonneg (local_nonneg _ (fun _ y => unit_dens_nonneg z U _ y) ys) (ih ys l)

private lemma mixed_gauss {ι : Type} [Fintype ι] (z : ℝ) (hz : 1 ≤ z)
    (μ : ι → E2) (w : E2 → ℝ) (hw : ∀ y, 0 ≤ w y) (D : ℝ) (hDn : 0 ≤ D)
    (hD : intE2 (fun y => ENNReal.ofReal (w y)) ≤ ENNReal.ofReal D)
    (a : ℝ) (b : ι → ℝ) (ha : 0 ≤ a) (hb : ∀ x, 0 ≤ b x) :
    intE2 (fun y => ENNReal.ofReal (a * w y + ∑ x, b x * g2 (μ x) (vz z) y)) ≤
    ENNReal.ofReal (a * D + ∑ x, b x) := by
  have hpos : 0 < z := by linarith
  have hv : 0 < vz z := by unfold vz; positivity
  have hm (x) : Measurable fun y => ENNReal.ofReal (b x * g2 (μ x) (vz z) y) := by
    unfold g2
    fun_prop
  have hsum (y) : 0 ≤ ∑ x, b x * g2 (μ x) (vz z) y :=
    Finset.sum_nonneg fun x _ => mul_nonneg (hb _) (gpos z _ _)
  have hn (x) : (∫⁻ y, ENNReal.ofReal (b x * g2 (μ x) (vz z) y)) = ENNReal.ofReal (b x) := by
    have h := gauss_total (μ x) _ hv
    unfold intE2 at h
    simp_rw [ENNReal.ofReal_mul (hb x)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, h, mul_one]
  have hs : Measurable fun y => ∑ x, ENNReal.ofReal (b x * g2 (μ x) (vz z) y) := by fun_prop
  have he (y) : ENNReal.ofReal (a*w y + ∑ x, b x*g2 (μ x) (vz z) y) =
      ENNReal.ofReal a * ENNReal.ofReal (w y) +
        ∑ x, ENNReal.ofReal (b x * g2 (μ x) (vz z) y) := by
    rw [ENNReal.ofReal_add (mul_nonneg ha (hw y)) (hsum y), ENNReal.ofReal_mul ha,
      ENNReal.ofReal_sum_of_nonneg (fun x _ => mul_nonneg (hb _) (gpos z _ _))]
  unfold intE2
  simp_rw [he]
  rw [lintegral_add_right _ hs, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_finsetSum _ (fun x _ => hm x)]
  simp_rw [hn]
  rw [ENNReal.ofReal_add (mul_nonneg ha hDn) (Finset.sum_nonneg (fun x _ => hb x)),
    ENNReal.ofReal_mul ha, ENNReal.ofReal_sum_of_nonneg (fun x _ => hb x)]
  exact add_le_add (mul_le_mul_right hD _) le_rfl

private lemma mixed_unit {ι : Type} [Fintype ι] (hunit : WeightedUnit) (z : ℝ) (hz : 1 ≤ z)
    (U : UTree) (hU : U.Valid 1 1 0) (ξ : ι → Bool)
    (a : ℝ) (b : ι → ℝ) (ha : 0 ≤ a) (hb : ∀ x, 0 ≤ b x) :
    U.runI (fun ys => ENNReal.ofReal (a * localF (pParityUnit (vz z) U) ys +
        ∑ x, b x * U.dens (vz z) (bit (ξ x)) ys)) ≤
      ENNReal.ofReal (a * decay z 1 + ∑ x, b x) := by
  let b₀ (i : ι) := if ξ i then (0:ℝ) else b i
  let b₁ (i : ι) := if ξ i then b i else (0:ℝ)
  have h₀ (i : ι) : 0 ≤ b₀ i := by unfold b₀; split <;> simp [hb]
  have h₁ (i : ι) : 0 ≤ b₁ i := by unfold b₁; split <;> simp [hb]
  have hs : ∑ x, b x = ∑ x, b₀ x + ∑ x, b₁ x := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by simp [b₀, b₁]; split <;> simp
  have he (ys : List E2) : (∑ x, b x * U.dens (vz z) (bit (ξ x)) ys) =
      (∑ x, b₀ x) * U.dens (vz z) 0 ys + (∑ x, b₁ x) * U.dens (vz z) 1 ys := by
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by cases h : ξ x <;> simp [bit, b₀, b₁, h]
  simp_rw [he, hs, ← add_assoc]
  simpa only [decay, Nat.cast_one] using hunit z hz U hU a _ _ ha
    (Finset.sum_nonneg (s := Finset.univ) (fun i _ => h₀ i))
    (Finset.sum_nonneg (s := Finset.univ) (fun i _ => h₁ i))

end RWeightedParity
end SqueezeSense

namespace SqueezeSense.RWeightedParity

private lemma product_budget (h36 : L36) (hunit : WeightedUnit)
    (z : ℝ) (hz : 1 ≤ z) (T t : ℕ) (B : TTree) (hB : B.Valid T T t)
    (a : ℝ) (b : (Fin T → Bool) → ℝ) (ha : 0 ≤ a) (hb : ∀ x, 0 ≤ b x) :
    B.runI (fun l => ENNReal.ofReal (a * B.fProd (vz z) l +
      ∑ x, b x * B.dens (vz z) (extendBlock (bitsToReal x)) t l)) ≤
      ENNReal.ofReal (a * decay z (T-t) + ∑ x, b x) := by
  induction B generalizing t a b with
  | leaf =>
    rw [TTree.Valid] at hB
    rw [TTree.runI, hB]
    simp only [TTree.fProd, TTree.dens, mul_one, Nat.sub_self]
    simp [decay]
  | coin next ih =>
    rw [TTree.Valid] at hB
    rw [TTree.runI]
    simp only [TTree.fProd, TTree.dens]
    have hc (y) : 0 ≤ coinDens y := by unfold coinDens; split <;> norm_num
    calc
      _ ≤ intE2 (fun y => ENNReal.ofReal (coinDens y * (a * decay z (T-t) + ∑ x, b x))) := by
        apply lower_intE2.mono
        intro y
        specialize ih y t (hB y) (a*coinDens y) (fun x => b x * coinDens y)
          (mul_nonneg ha (hc y)) (fun x => mul_nonneg (hb x) (hc y))
        rw [← Finset.sum_mul, mul_right_comm a, ← add_mul, mul_comm (_ + _) (coinDens y)] at ih
        simpa only [mul_assoc] using ih
      _ ≤ _ := by
        simp_rw [ENNReal.ofReal_mul (hc _)]
        rw [lower_intE2.mul_const _ _ ENNReal.ofReal_ne_top, coin_total, one_mul]
  | cond2 τ c d next ih =>
    rw [TTree.Valid] at hB
    obtain ⟨hτ, hle, hcd, _, hn⟩ := hB
    rw [TTree.runI]
    simp only [TTree.fProd, TTree.dens]
    let μ := fun x : Fin T → Bool => vec2
      (∑ j, c j * extendBlock (bitsToReal x) (t + j))
      (∑ j, d j * extendBlock (bitsToReal x) (t + j))
    let w := localF (pParity (vz z) c d)
    have hw : ∀ y, 0 ≤ w y := local_nonneg _ (fun _ y => gpos z _ y)
    have hD : intE2 (fun y => ENNReal.ofReal (w y)) ≤ ENNReal.ofReal (decay z τ) := by
      refine le_trans ?_ ((h36 z hz).2.1 τ hτ c d hcd)
      rw [eLpNorm_one_eq_lintegral_enorm]
      apply lintegral_mono
      intro y
      simp only [Real.enorm_eq_ofReal_abs]
      exact ENNReal.ofReal_mono (le_abs_self _)
    have hx := mixed_gauss z hz μ w hw _ (decay_pos _ _).le hD _
      b (mul_nonneg ha (decay_pos z (T-(t+τ))).le) hb
    rw [mul_assoc a, decay_mul hle] at hx
    refine le_trans (lower_intE2.mono ?_) hx
    intro y
    specialize ih y _ (hn y) (a*w y) (fun x => b x*g2 (μ x) (vz z) y)
      (mul_nonneg ha (hw y)) (fun x => mul_nonneg (hb x) (gpos z _ _))
    rw [mul_right_comm a (w y) (decay z (T-(t+τ)))] at ih
    simpa only [mul_assoc] using ih
  | unit U next ih =>
    rw [TTree.Valid] at hB
    obtain ⟨hle, hu, hn⟩ := hB
    rw [TTree.runI]
    simp only [TTree.fProd, TTree.dens]
    let w := localF (pParityUnit (vz z) U)
    have hw : ∀ y, 0 ≤ w y := local_nonneg _ (fun _ y => unit_dens_nonneg z U _ y)
    let ξ : (Fin T → Bool) → Bool := fun x => extendBits x t
    have he (x : Fin T → Bool) : extendBlock (bitsToReal x) t = bit (ξ x) := by
      simp only [extendBlock, ξ, extendBits, dif_pos (show t < T by omega), bitsToReal]
    have hx := mixed_unit hunit z hz U (unit_shift_valid hu) ξ _
      b (mul_nonneg ha (decay_pos z (T-(t+1))).le) hb
    rw [mul_assoc a, decay_mul hle] at hx
    refine le_trans ((lower_runU U).mono ?_) hx
    intro y
    specialize ih y _ (hn y) (a*w y) (fun x => b x * U.dens (vz z) (bit (ξ x)) y)
      (mul_nonneg ha (hw y)) (fun x => mul_nonneg (hb x) (unit_dens_nonneg z U _ y))
    rw [mul_right_comm a (w y) (decay z (T-(t+1)))] at ih
    simp only [he]
    simpa only [mul_assoc] using ih

end SqueezeSense.RWeightedParity

namespace SqueezeSense
namespace RWeightedParity
variable {T : ℕ}

private lemma sum_dev (h30 : L30) (hT : 1 ≤ T) (z : ℝ) (hz : 1 ≤ z)
    (B : TTree) (hB : B.IsTTimeTree T) (l : List TOut) :
    (∑ s ∈ nonzeroStrs T, ediff (B.leafLaw (vz z) (parityLaw T s) l)
      (B.leafLaw (vz z) (parityLaw T (zeroStr T)) l)) ≤
      2 * (nonzeroStrs T).card * ENNReal.ofReal (B.fProd (vz z) l) := by
  have hc : ((nonzeroStrs T).card : ENNReal) = (2 : ENNReal)^T - 1 := by
    have hcard : (nonzeroStrs T).card = 2 ^ T - 1 := by
      rw [nonzeroStrs, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _)]
      simp
    rw [hcard, ENNReal.natCast_sub]
    simp
  have hd : (2 : ENNReal) ^ T - 1 ≠ 0 :=
    (tsub_pos_of_lt (one_lt_pow₀ (by norm_num) (show T ≠ 0 by omega))).ne'
  have hfin : (2 : ENNReal) ^ T - 1 ≠ ⊤ := by rw [← hc]; simp
  have h := (ENNReal.div_le_iff hd hfin).mp (h30 T hT z hz B hB l)
  have hpow : (2 : ℝ)⁻¹ ^ T ≤ 2⁻¹ :=
    pow_le_of_le_one (by norm_num) (by norm_num) (by omega)
  have hden : (0 : ℝ) < 1 - (2 : ℝ)⁻¹ ^ T := by linarith
  have c : 1 / (1 - (2 : ℝ)⁻¹ ^ T) ≤ 2 := (div_le_iff₀ hden).mpr (by linarith)
  refine h.trans ?_
  rw [ENNReal.ofReal_mul (div_nonneg zero_le_one hden.le), hc, mul_right_comm (2:ENNReal)]
  apply mul_le_mul_left
  apply mul_le_mul_left
  simpa using ENNReal.ofReal_mono c

private noncomputable def post (b : (Fin T → Bool) → ℝ) (x : Fin T → Bool) :=
  ∑ s, if x ∈ parityClass s then b s / (parityClass s).card else 0

private lemma post_nonneg (b : (Fin T → Bool) → ℝ) (hb : ∀ x, 0 ≤ b x) (x) : 0 ≤ post b x := by
  exact Finset.sum_nonneg fun s _ => by split; exact div_nonneg (hb s) (by positivity); exact le_rfl

private lemma post_integrate (b f : (Fin T → Bool) → ℝ) :
    ∑ x, post b x * f x = ∑ s, b s * ((∑ x ∈ parityClass s, f x) / (parityClass s).card) := by
  unfold post
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [ite_mul, zero_mul, ← Finset.sum_filter, ← Finset.mul_sum]
  rw [show Finset.univ.filter (fun x => x ∈ parityClass s) = parityClass s by ext; simp]
  ring

private lemma post_mass (b : (Fin T → Bool) → ℝ) : ∑ x, post b x = ∑ x, b x := by
  have h := post_integrate b (fun _ => 1)
  have hn (s : Fin T → Bool) : ((parityClass s).card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr ⟨_,zero_mem_parityClass s⟩).ne'
  simpa only [Finset.sum_const, nsmul_eq_mul, mul_one, div_self (hn _)] using h

private lemma post_law (b : (Fin T → Bool) → ENNReal) (hb : ∀ s, b s ≠ ⊤) (z : ℝ)
    (B : TTree) (l : List TOut) :
    (∑ s, b s * B.leafLaw (vz z) (parityLaw T s) l) =
      ENNReal.ofReal (∑ x, post (fun i => (b i).toReal) x *
        B.dens (vz z) (extendBlock (bitsToReal x)) 0 l) := by
  have hv : 0 ≤ vz z := by unfold vz; positivity
  rw [post_integrate, ENNReal.ofReal_sum_of_nonneg (fun s _ =>
    mul_nonneg ENNReal.toReal_nonneg
      (div_nonneg (Finset.sum_nonneg (fun x _ => pwDens_nonneg _ hv _ _ _)) (by positivity)))]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [leafParity_eq s B hv, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hb s)]

end RWeightedParity

open RWeightedParity in
theorem rparity_budget (h30 : L30) (h36 : L36) (T : ℕ) (hT : 1 ≤ T) (z : ℝ) (hz : 1 ≤ z) :
    RBlockBudget z (parityLaw T) (Real.exp (-(Real.exp (-3 * z ^ 2))*T/90)) := by
  intro B hB a b ha hb
  let A := a.toReal * (2 * (nonzeroStrs T).card : ℝ)
  let β := fun i => (b i).toReal
  have hA : 0 ≤ A := by unfold A; positivity
  have hβ : ∀ x, 0 ≤ post β x := post_nonneg β (fun _ => ENNReal.toReal_nonneg)
  have hAe : ENNReal.ofReal A = a * (2 * (nonzeroStrs T).card) := by
    unfold A
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal ha,
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
  have H := product_budget h36 rweighted_unit z hz T 0 B hB A _ hA hβ
  refine le_trans ?_ (H.trans ?_)
  · apply (lower_runT B).mono
    intro l
    have hv : 0 ≤ vz z := by unfold vz; positivity
    rw [ENNReal.ofReal_add (mul_nonneg hA (fprod_nonneg _ _ _))
      (Finset.sum_nonneg fun x _ => mul_nonneg (hβ x) (pwDens_nonneg _ hv _ _ _)),
      ENNReal.ofReal_mul hA, hAe, post_law b hb]
    rw [mul_assoc a]
    exact add_le_add (mul_le_mul_right (sum_dev h30 hT z hz B hB l) _) le_rfl
  · rw [Nat.sub_zero, ENNReal.ofReal_add (mul_nonneg hA (decay_pos _ _).le)
      (Finset.sum_nonneg fun x _ => hβ x), ENNReal.ofReal_mul hA, hAe, mul_assoc a, post_mass,
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => ENNReal.toReal_nonneg)]
    simp only [ENNReal.ofReal_toReal (hb _), decay, le_refl]

end SqueezeSense
end

-- RFinal39
section
namespace SqueezeSense
open MeasureTheory

private lemma r_runProb_mono {T : ℕ} {α : Type} (F : FTree T α) (v : ℝ)
    (q : ProbabilityMeasure (Fin T → ℝ)) (f g : α → Bool)
    (h : ∀ a, f a = true → g a = true) : F.runProb v q f ≤ F.runProb v q g := by
  refine (lower_runF F).mono fun l => mul_le_mul_right ?_ _
  unfold FTree.ansInd
  cases F.ans l with
  | none => exact le_rfl
  | some a =>
    by_cases hf : f a = true
    · simp [hf, h a hf]
    · simp [hf]

/-- A correct identification yields a correct binary test against each
nonzero label simultaneously. -/
private lemma r_guess_to_test {T : ℕ} (hT : 1 ≤ T) (v : ℝ) (F : FTree T (Fin T → Bool))
    (h : ∀ s, (2 / 3 : ENNReal) ≤ F.runProb v (parityLaw T s) (fun a => decide (a = s))) :
    (2 / 3 : ENNReal) ≤ run26 v (F.relabel fun a s => decide (a = s)) (parityLaw T) := by
  refine (avg_constant hT (2 / 3)).ge.trans ?_
  apply avg_mono
  intro s hs
  simp only [FTree.relabel_runProb]
  have h₀ := (h (zeroStr T)).trans (r_runProb_mono F v (parityLaw T (zeroStr T))
    _ (fun a => !(decide (a = s))) (by
      intro a ha
      rw [decide_eq_true_eq] at ha
      simp [ha, Ne.symm hs]))
  refine le_trans ?_ (mul_le_mul_right (add_le_add h₀ (h s)) _)
  rw [← two_mul, ← mul_assoc, one_div, ENNReal.inv_mul_cancel (by norm_num) (by simp), one_mul]

theorem final39 (bridge : Bridge) (h27 : L27) (h30 : L30) (h36 : L36)
    (T : ℕ) (hT : 1 ≤ T) (z : ℝ) (hz : 1 ≤ z) (φ : ℝ → ℝ) (hφ : IsPulseShape φ) :
    (∀ (S : ℝ) (G : GTree (Fin T → Bool)), IsGaussProtocol z S (pulsedSig φ) G →
      Solves14 T (pulsedSig φ) G →
      (T : ℝ) * ((1 / 3) * Real.exp (Real.exp (-3 * z ^ 2) * T / 90) - 1) ≤ S) ∧
    (∀ (S : ℝ) (G : GTree ((Fin T → Bool) → Bool)), IsGaussProtocol z S (pulsedSig φ) G →
      Solves17 T (pulsedSig φ) G →
      (T : ℝ) * ((1 / 3) * Real.exp (Real.exp (-3 * z ^ 2) * T / 90) - 1) ≤ S) := by

  constructor
  · intro S G hG hsol
    obtain ⟨F, hF, hs⟩ := bridge T hT z hz φ hφ S G hG
    have hid (s : Fin T → Bool) :
        (2 / 3 : ENNReal) ≤ F.runProb (vz z) (parityLaw T s) (fun a => decide (a = s)) := by
      refine (hsol s).trans ?_
      simpa using hs (parityLaw T s) (fun a => decide (a = s))
    exact from_block_ceiling hT (by positivity)
      (run38 h27 (rparity_budget h30 h36) T hT z hz _ _ (F.relabel_valid _ _ _ _ hF)
        (r_guess_to_test hT _ F hid))
  · intro S G hG hsol
    obtain ⟨F, hF, hs⟩ := bridge T hT z hz φ hφ S G hG
    have ht : (2 / 3 : ENNReal) ≤ run26 (vz z) F (parityLaw T) := by
      refine le_trans (show (2 / 3 : ENNReal) ≤ _ from hsol) ?_
      apply avg_mono
      intro s _
      apply mul_le_mul_right
      refine add_le_add ?_ ?_
      · simpa using hs (parityLaw T (zeroStr T)) (fun a => !(a s))
      · exact hs (parityLaw T s) (fun a => a s)
    exact from_block_ceiling hT (by positivity)
      (run38 h27 (rparity_budget h30 h36) T hT z hz _ F hF ht)

end SqueezeSense
end

-- Solutions.Lemma27
section
open MeasureTheory SqueezeSense

namespace SqueezeSense.ProductShift

variable {X : Type} [MeasurableSpace X]

private lemma ediff_meas {f g : X → ENNReal} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x => ediff (f x) (g x)) :=
  (hf.sub hg).add (hg.sub hf)

private lemma sub_lintegral_le (μ : Measure X) (f g : X → ENNReal) (hg : Measurable g) :
    (∫⁻ x, f x ∂μ) - (∫⁻ x, g x ∂μ) ≤ ∫⁻ x, f x - g x ∂μ := by
  rw [tsub_le_iff_right, ← lintegral_add_right _ hg]
  exact lintegral_mono fun _ => le_tsub_add

private lemma ediff_lintegral_le (μ : Measure X) (f g : X → ENNReal)
    (hf : Measurable f) (hg : Measurable g) :
    ediff (∫⁻ x, f x ∂μ) (∫⁻ x, g x ∂μ) ≤ ∫⁻ x, ediff (f x) (g x) ∂μ := by
  unfold ediff
  rw [lintegral_add_left (show Measurable (fun x => f x - g x) from hf.sub hg)]
  exact add_le_add (sub_lintegral_le μ f g hg) (sub_lintegral_le μ g f hf)

private noncomputable def gap (f g : E2 → ENNReal) : ENNReal :=
  ∫⁻ y, ediff (f y) (g y)

private lemma gap_triangle {f g h : E2 → ENNReal} (hf : Measurable f) (hg : Measurable g) :
    gap f h ≤ gap f g + gap g h := by
  unfold gap
  rw [← lintegral_add_left (ediff_meas hf hg)]
  apply lintegral_mono
  intro y
  unfold ediff
  refine (add_le_add (tsub_le_tsub_add_tsub (b := g y))
    (tsub_le_tsub_add_tsub (b := g y))).trans_eq ?_
  ac_rfl

/-- Mixing both densities against the same random translation contracts their L¹ gap. -/
private lemma gap_shift (μ : Measure X) [IsProbabilityMeasure μ] (u : X → E2)
    (hu : Measurable u) {f g : E2 → ENNReal} (hf : Measurable f) (hg : Measurable g) :
    gap (fun y => ∫⁻ x, f (y - u x) ∂μ) (fun y => ∫⁻ x, g (y - u x) ∂μ) ≤ gap f g := by
  unfold gap
  refine (lintegral_mono (fun y => ediff_lintegral_le μ (fun x => f (y - u x))
    (fun x => g (y - u x)) (hf.comp (measurable_const.sub hu))
      (hg.comp (measurable_const.sub hu)))).trans_eq ?_
  have hm : Measurable (fun p : E2 × X => ediff (f (p.1 - u p.2)) (g (p.1 - u p.2))) :=
    (ediff_meas hf hg).comp (measurable_fst.sub (hu.comp measurable_snd))
  rw [lintegral_lintegral_swap (f := fun y x => ediff (f (y - u x)) (g (y - u x)))
    hm.aemeasurable]
  have ht (x : X) : (∫⁻ y, ediff (f (y - u x)) (g (y - u x))) =
      ∫⁻ y, ediff (f y) (g y) :=
    lintegral_sub_right_eq_self (fun y => ediff (f y) (g y)) (u x)
  simp only [ht, lintegral_const, measure_univ, mul_one]

private noncomputable def mixture (v : ℝ) (u : X → E2) (μ : Measure X) (y : E2) : ENNReal :=
  ∫⁻ x, ENNReal.ofReal (g2 (u x) v y) ∂μ

private lemma kernel_meas (v : ℝ) {u w : X → E2} (hu : Measurable u) (hw : Measurable w) :
    Measurable (fun x => ENNReal.ofReal (g2 (u x) v (w x))) := by
  unfold g2
  apply Measurable.ennreal_ofReal
  fun_prop

private lemma mixture_meas (v : ℝ) {u : X → E2} (hu : Measurable u)
    (μ : Measure X) [SFinite μ] : Measurable (mixture v u μ) := by
  unfold mixture
  apply Measurable.lintegral_prod_right
  exact kernel_meas v (hu.comp measurable_snd) measurable_fst

variable {τ : ℕ}

private noncomputable def total (u : Fin τ → X → E2) (x : Fin τ → X) : E2 :=
  ∑ j, u j (x j)

private lemma total_meas {u : Fin τ → X → E2} (hu : ∀ j, Measurable (u j)) :
    Measurable (total u) := by
  unfold total
  exact Finset.measurable_sum _ (fun j _ => (hu j).comp (measurable_pi_apply j))

omit [MeasurableSpace X] in
private lemma total_update (u : Fin τ → X → E2) (x : Fin τ → X) (i : Fin τ) (m : X) :
    total u (Function.update x i m) =
      (∑ j ∈ Finset.univ.erase i, u j (x j)) + u i m := by
  unfold total
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), Function.update_self]
  congr 1
  exact Finset.sum_congr rfl fun j hj => by
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

/-- Integrating out a selected block yields its own density translated by the sum
of the remaining blocks. -/
private lemma split_mixture (v : ℝ) {u : Fin τ → X → E2} (hu : ∀ j, Measurable (u j))
    (μ : Fin τ → Measure X) [∀ j, IsProbabilityMeasure (μ j)] (i : Fin τ) (x₀ : Fin τ → X) :
    mixture v (total u) (Measure.pi μ) =
      fun y => ∫⁻ x, mixture v (u i) (μ i)
        (y - ∑ j ∈ Finset.univ.erase i, u j (Function.updateFinset x₀ (Finset.univ.erase i) x j))
          ∂Measure.pi (fun j : Finset.univ.erase i => μ j) := by
  funext y
  unfold mixture
  rw [lintegral_eq_lmarginal_univ x₀, lmarginal_erase' _
    (kernel_meas v (total_meas hu) measurable_const) (Finset.mem_univ i)]
  unfold lmarginal
  simp only [total_update, g2, sub_add_eq_sub_sub]

private lemma gap_coordinate [Nonempty X] (v : ℝ) {u : Fin τ → X → E2}
    (hu : ∀ j, Measurable (u j)) (μ ν : Fin τ → Measure X)
    [∀ j, IsProbabilityMeasure (μ j)] [∀ j, IsProbabilityMeasure (ν j)]
    (i : Fin τ) (same : ∀ j, j ≠ i → μ j = ν j) :
    gap (mixture v (total u) (Measure.pi μ)) (mixture v (total u) (Measure.pi ν)) ≤
      gap (mixture v (u i) (μ i)) (mixture v (u i) (ν i)) := by
  let s := Finset.univ.erase i
  let x₀ : Fin τ → X := fun _ => Classical.arbitrary X
  have eq : (fun j : s => μ j) = (fun j : s => ν j) := by
    funext j
    exact same j (Finset.mem_erase.mp j.property).1
  rw [split_mixture v hu μ i x₀, split_mixture v hu ν i x₀, eq]
  apply gap_shift _ _ _ (mixture_meas v (hu i) (μ i)) (mixture_meas v (hu i) (ν i))
  exact Finset.measurable_sum _ (fun j _ => (hu j).comp
    ((measurable_pi_apply j).comp (measurable_updateFinset (s := s) (x := x₀))))

/-- Replace the block distributions one at a time. The conditional law of the
other blocks is shared by the two adjacent products. -/
private lemma gap_product [Nonempty X] (v : ℝ) {u : Fin τ → X → E2}
    (hu : ∀ j, Measurable (u j)) (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    gap (mixture v (total u) (Measure.pi fun _ => μ))
      (mixture v (total u) (Measure.pi fun _ => ν)) ≤
      ∑ i, gap (mixture v (u i) μ) (mixture v (u i) ν) := by
  let ρ (s : Finset (Fin τ)) (i : Fin τ) := if i ∈ s then μ else ν
  have (s : Finset (Fin τ)) : ∀ i, IsProbabilityMeasure (ρ s i) := by
    intro i
    unfold ρ
    split <;> infer_instance
  have H (s : Finset (Fin τ)) : gap (mixture v (total u) (Measure.pi (ρ s)))
      (mixture v (total u) (Measure.pi fun _ => ν)) ≤
      ∑ i ∈ s, gap (mixture v (u i) μ) (mixture v (u i) ν) := by
    induction s using Finset.induction with
    | empty => simp [ρ, gap, ediff]
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      have hstep := gap_coordinate v hu (ρ (insert i s)) (ρ s) i
        (fun j hj => by simp [ρ, hj])
      refine (gap_triangle (mixture_meas v (total_meas hu) _)
        (mixture_meas v (total_meas hu) (Measure.pi (ρ s)))).trans (add_le_add ?_ ih)
      simpa [ρ, hi] using hstep
  simpa [ρ] using H Finset.univ

variable {T : ℕ}

private lemma vec_meas (a b : Fin T → ℝ) :
    Measurable (fun m => vec2 (a ⬝ᵥ m) (b ⬝ᵥ m)) := by
  apply Continuous.measurable
  unfold vec2
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp ?_
  apply continuous_pi
  intro i
  fin_cases i
  · change Continuous (fun m => a ⬝ᵥ m)
    unfold dotProduct
    fun_prop
  · change Continuous (fun m => b ⬝ᵥ m)
    unfold dotProduct
    fun_prop

private lemma vec_total (a b : Fin τ → Fin T → ℝ) :
    total (fun i m => vec2 (a i ⬝ᵥ m) (b i ⬝ᵥ m)) =
      fun ms => vec2 (∑ i, a i ⬝ᵥ ms i) (∑ i, b i ⬝ᵥ ms i) := by
  funext ms
  unfold total
  induction (Finset.univ : Finset (Fin τ)) using Finset.induction with
  | empty => ext j; fin_cases j <;> simp [vec2]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi, ih]
    ext j
    fin_cases j <;> simp [vec2]

private lemma avg_le (F : (Fin T → Bool) → ENNReal)
    (D : Fin τ → (Fin T → Bool) → ENNReal) (B : ENNReal)
    (hF : ∀ s, F s ≤ ∑ i, D i s)
    (hD : ∀ i, avgNonzero (fun s => (1 / 2 : ENNReal) * D i s) ≤ B) :
    avgNonzero (fun s => (1 / 2 : ENNReal) * F s) ≤ τ * B := by
  calc
    _ ≤ avgNonzero (fun s => (1 / 2 : ENNReal) * ∑ i, D i s) := by
      unfold avgNonzero
      apply ENNReal.div_le_div_right
      exact Finset.sum_le_sum fun s _ => mul_le_mul_right (hF s) _
    _ = ∑ i, avgNonzero (fun s => (1 / 2 : ENNReal) * D i s) := by
      simp only [avgNonzero, Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul]
      exact Finset.sum_comm
    _ ≤ ∑ _i : Fin τ, B := Finset.sum_le_sum fun i _ => hD i
    _ = τ * B := by simp [nsmul_eq_mul]

end SqueezeSense.ProductShift

open SqueezeSense.ProductShift

theorem l27_direct (T : ℕ) (hT : 1 ≤ T) (z : ℝ) (hz : 1 ≤ z)
    (q : (Fin T → Bool) → ProbabilityMeasure (Fin T → ℝ)) (τ : ℕ) (hτ : 1 ≤ τ)
    (a b : Fin τ → Fin T → ℝ) (hab : ∀ i j, a i j ^ 2 + b i j ^ 2 ≤ 1) :
    avgNonzero (T := T) (fun s => (1 / 2 : ENNReal) * ∫⁻ y : E2,
        ediff
          (∫⁻ ms, ENNReal.ofReal (g2 (vec2 (∑ i, a i ⬝ᵥ ms i) (∑ i, b i ⬝ᵥ ms i)) (vz z) y)
            ∂(Measure.pi fun _ : Fin τ => ((q s : ProbabilityMeasure (Fin T → ℝ)) : Measure (Fin T → ℝ))))
          (∫⁻ ms, ENNReal.ofReal (g2 (vec2 (∑ i, a i ⬝ᵥ ms i) (∑ i, b i ⬝ᵥ ms i)) (vz z) y)
            ∂(Measure.pi fun _ : Fin τ =>
              ((q (zeroStr T) : ProbabilityMeasure (Fin T → ℝ)) : Measure (Fin T → ℝ))))) ≤
      (τ : ENNReal) *
        ⨆ (a' : Fin T → ℝ) (b' : Fin T → ℝ) (_ : ∀ j, a' j ^ 2 + b' j ^ 2 ≤ 1),
          avgNonzero (T := T) (fun s => (1 / 2 : ENNReal) * ∫⁻ y : E2,
            ediff
              (∫⁻ m, ENNReal.ofReal (g2 (vec2 (a' ⬝ᵥ m) (b' ⬝ᵥ m)) (vz z) y)
                ∂((q s : ProbabilityMeasure (Fin T → ℝ)) : Measure (Fin T → ℝ)))
              (∫⁻ m, ENNReal.ofReal (g2 (vec2 (a' ⬝ᵥ m) (b' ⬝ᵥ m)) (vz z) y)
                ∂((q (zeroStr T) : ProbabilityMeasure (Fin T → ℝ)) : Measure (Fin T → ℝ))))
    := by
  -- Contraction uses only that each input law has total mass one.
  have _domain := And.intro hT (And.intro hz hτ)
  let D (i : Fin τ) (s : Fin T → Bool) :=
    gap (mixture (vz z) (fun m => vec2 (a i ⬝ᵥ m) (b i ⬝ᵥ m)) (q s))
      (mixture (vz z) (fun m => vec2 (a i ⬝ᵥ m) (b i ⬝ᵥ m)) (q (zeroStr T)))
  apply avg_le _ D
  · intro s
    have H := gap_product (vz z) (fun i => vec_meas (a i) (b i)) (q s) (q (zeroStr T))
    rw [vec_total] at H
    exact H
  · intro i
    exact le_iSup_of_le (a i) (le_iSup_of_le (b i) (le_iSup_of_le (hab i) le_rfl))
end

-- LowerLocal
section
open MeasureTheory ProbabilityTheory
namespace SqueezeSense

theorem parity_rates (coin_total : intE2 (fun y => ENNReal.ofReal (coinDens y)) = 1)
    (h31 : L31) (h35 : L35) : L36 := by
  intro z hz
  refine ⟨?_, h35 z hz, ?_⟩
  · intro U hU
    refine (h31 z hz U hU).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
    have h := Real.exp_le_exp.mpr (show -3 * z^2 ≤ -5 * z^2 / 2 by nlinarith [sq_nonneg z])
    linarith [Real.exp_pos (-3 * z ^ 2)]
  · simp [coin_total]

end SqueezeSense
end

-- HTWeighted
section
namespace SqueezeSense

/-- The two local Walsh modes at a unit node, integrated together. This
form avoids a subadditivity assumption for lower integrals over adaptive paths. -/
def HTWeightedUnit : Prop :=
  ∀ (z : ℝ), 1 ≤ z → ∀ U : UTree, U.Valid 1 1 0 →
    ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      uInt (fun ys => ENNReal.ofReal
        (a * |walsh (pHTUnit (vz z) U) (fun _ => false) ys| +
         b * |walsh (pHTUnit (vz z) U) (fun _ => true) ys|)) ≤
        ENNReal.ofReal (a + b * Real.exp (-gammaZ z))

end SqueezeSense
end

-- UnitWrappers
section
namespace SqueezeSense

private theorem unit_sum_bool (f : (Fin 1 → Bool) → ℝ) :
    (∑ x, f x) = f (fun _ => false) + f (fun _ => true) := by
  let e : (Fin 1 → Bool) ≃ Bool :=
    ⟨fun x => x 0, fun b _ => b,
      fun x => funext fun i => congrArg x (Subsingleton.elim 0 i), fun _ => rfl⟩
  simpa [e, add_comm] using
    (Fintype.sum_equiv e f (fun b => f (fun _ => b)) (fun x => congrArg f (e.left_inv x).symm))

private theorem unit_walsh_pos {X : Type} (p : (Fin 1 → Bool) → X → ℝ) (y : X)
    (hp : ∀ x, 0 ≤ p x y) :
    |walsh p (fun _ => false) y| = (p (fun _ => false) y + p (fun _ => true) y)/2 := by
  simp only [walsh, avgAll, unit_sum_bool, walshSign_product, Fin.prod_univ_one,
    Bool.false_eq_true, if_false, one_mul, pow_one]
  exact abs_of_nonneg (div_nonneg (add_nonneg (hp _) (hp _)) (by norm_num))

private theorem unit_walsh_neg {X : Type} (p : (Fin 1 → Bool) → X → ℝ) (y : X) :
    |walsh p (fun _ => true) y| = |p (fun _ => false) y - p (fun _ => true) y|/2 := by
  simp [walsh, avgAll, unit_sum_bool, walshSign_product, sgn, abs_div,
    sub_eq_add_neg]

theorem of_unit_mixture_parity : L31 := by
  intro z hz U hU
  let p := pParityUnit (vz z) U
  have hP (y : List E2) (x : Fin 1 → Bool) : 0 ≤ p x y := unit_dens_nonneg _ _ _ _
  refine le_trans ?_ ((unit_l31 z hz U hU (1/2) (1/2) (by norm_num) (by norm_num)).trans ?_)
  · apply lower_uInt.mono
    intro y
    apply ENNReal.ofReal_le_ofReal
    change localF p y ≤ _
    rw [localF_eq_avgWalsh p y (hP y), avgAll, unit_sum_bool, unit_walsh_pos p y (hP y),
      unit_walsh_neg]
    unfold p
    exact le_of_eq (by ring)
  · apply ENNReal.ofReal_le_ofReal
    linarith [Real.add_one_le_exp (-(1/12) * Real.exp (-5*z^2/2)), Real.exp_pos (-5*z^2/2)]

theorem of_unit_mixture_testing : L41 := by
  intro z hz U hU σ
  have hfalse := unit_l41 z hz U hU 1 0 zero_le_one le_rfl
  have htrue := unit_l41 z hz U hU 0 1 le_rfl zero_le_one
  let p := pHTUnit (vz z) U
  have hP (y : List E2) : ∀ x, 0 ≤ p x y := fun x => unit_l41_nonneg z hz U x y
  have hσ : σ = fun _ => σ 0 := funext fun i => congrArg σ (Subsingleton.elim i 0)
  rw [hσ]
  cases σ 0 with
  | false =>
    have he (y : List E2) := unit_walsh_pos (pHTUnit (vz z) U) y (hP y)
    simp only [he]
    simpa [hw] using hfalse
  | true =>
    simp only [unit_walsh_neg]
    have hh : hw (fun _ : Fin 1 => true) = 1 := by simp [hw]
    rw [hh, Nat.cast_one, mul_one]
    refine le_trans ?_ (le_trans htrue ?_)
    · simp only [one_mul, zero_mul, zero_add, le_refl]
    apply ENNReal.ofReal_le_ofReal
    linarith [Real.add_one_le_exp (-(1/6) * Real.exp (-45*z^2/2)), Real.exp_pos (-45*z^2/2)]

theorem of_unit_mixture_weighted : HTWeightedUnit := by
  intro z hz U hU a b ha hb
  refine le_trans ?_ ((unit_l41 z hz U hU a b ha hb).trans ?_)
  · apply lower_uInt.mono
    intro y
    rw [unit_walsh_pos _ _ (fun x => unit_l41_nonneg z hz U x y), unit_walsh_neg]
  · apply ENNReal.ofReal_le_ofReal
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hb)
    unfold gammaZ
    have hm := Real.exp_le_exp.mpr (show -25*z^2 ≤ -45*z^2/2 by nlinarith [sq_nonneg z])
    linarith [Real.add_one_le_exp (-(Real.exp (-25*z^2)/30)), Real.exp_pos (-25*z^2)]

end SqueezeSense
end

-- ParityFactor
section
open MeasureTheory

namespace SqueezeSense

private lemma large_parity_prefix (t z : ℝ) (hz : 1 ≤ z) (ht : 20*z ≤ t) :
    4 * Real.sqrt 5 * t * z / (Real.sqrt Real.pi * (2 : ℝ) ^ (t / 2)) ≤
    (3/4) * Real.exp (-t / 90) := by
  have ht20 : 20 ≤ t := by linarith
  have h0 : 0 ≤ t := by linarith
  have hexp : (300:ℝ) ≤ Real.exp 6 := by
    have h := Real.sum_le_exp_of_nonneg (x := 6) (by norm_num) 9
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have hbase : (t / 20)^2 ≤ Real.exp ((3/10)*t - 6) := by
    have h0' : t / 20 ≤ Real.exp ((3/20)*t - 3) :=
      le_trans (by linarith) (Real.add_one_le_exp _)
    rw [show (3/10)*t - 6 = ((3/20)*t - 3) + ((3/20)*t - 3) by ring, Real.exp_add, ← sq]
    gcongr
  have he : 300 * (t/20)^2 ≤ Real.exp ((3/10)*t) := by
    calc
      _ ≤ Real.exp 6 * Real.exp ((3/10)*t-6) := by gcongr
      _ = _ := by rw [← Real.exp_add]; ring_nf
  have hlog : 0.68 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hs : Real.sqrt 5 ≤ 3 := by
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hp : (3:ℝ)/2 ≤ Real.sqrt Real.pi :=
    Real.le_sqrt_of_sq_le (by linarith [Real.pi_gt_three])
  rw [div_le_iff₀ (by positivity), Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
  calc
    _ ≤ 4 * 3 * t * (t / 20) := by gcongr; linarith
    _ ≤ (3/4) * (3/2) * (300 * (t/20)^2) := by nlinarith [sq_nonneg t]
    _ ≤ (3/4) * Real.sqrt Real.pi * Real.exp ((3/10)*t) := by gcongr
    _ ≤ (3/4) * Real.sqrt Real.pi * Real.exp (-t / 90 + Real.log 2 * (t/2)) := by
      gcongr
      nlinarith
    _ = _ := by rw [Real.exp_add]; ring

lemma parity_numeric_bound (z : ℝ) (hz : 1 ≤ z) (t : ℕ) (ht : 2 ≤ t)
    (v : ℝ) (hv : 0 ≤ v)
    (h33 : v ≤ 4 * Real.sqrt 5 * t * z / (Real.sqrt Real.pi * (2 : ℝ) ^ ((t : ℝ) / 2)) +
        2 * Real.exp (-(t : ℝ) ^ 2 / 2))
    (h34 : v ≤ Real.exp (-(1 / 3) * Real.exp (-5 * z ^ 2 / 2))) :
    1 / (2:ℝ)^t + (1 - 1 / (2:ℝ)^t) * v ≤
    Real.exp (-(Real.exp (-3 * z ^ 2)) * t / 90) := by
  have hu : 1 / (2:ℝ)^t ≤ 1/4 := by
    have h := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) ht
    exact one_div_le_one_div_of_le (by norm_num) (by norm_num at h; exact h)
  by_cases ht' : (t:ℝ) ≤ 20*z
  · let x := Real.exp (-5*z^2 / 2)
    have hx : 0 < x := Real.exp_pos _
    have hx1 : x ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg z])
    have hgap : v ≤ 1 - x/4 := by
      refine h34.trans ?_
      change Real.exp (-(1/3:ℝ) * x) ≤ _
      rw [show -(1/3:ℝ) * x = -(x/3) by ring, Real.exp_neg, inv_le_iff_one_le_mul₀ (by positivity)]
      have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (x/3))
        (show 0 ≤ 1 - x/4 by linarith)
      nlinarith
    have hcomp : Real.exp (-3*z^2) * t / 90 ≤ 3*x/16 := by
      have hz' : (3/2)*z ≤ Real.exp (z^2/2) := by
        rw [show z^2/2 = 1/2 + (z^2-1)/2 by ring, Real.exp_add]
        exact mul_le_mul (by linarith [Real.add_one_le_exp (1/2)])
          (by nlinarith [sq_nonneg (z-1), Real.add_one_le_exp ((z^2-1)/2)])
          (by linarith) (by positivity)
      have he : x = Real.exp (-3*z^2)*Real.exp (z^2/2) := by
        unfold x
        rw [← Real.exp_add]
        ring_nf
      rw [he]
      nlinarith [mul_le_mul_of_nonneg_left (show (t:ℝ) ≤ (27/2)*Real.exp (z^2/2) by linarith)
        (Real.exp_pos (-3*z^2)).le]
    refine le_trans ?_ (Real.add_one_le_exp _)
    nlinarith [mul_le_mul_of_nonneg_left hgap (show 0 ≤ 1-1/(2:ℝ)^t by linarith),
      mul_le_mul_of_nonneg_right hu hx.le]
  · have ht20 : 20 ≤ (t:ℝ) := by linarith
    have hlog : 0.68 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hrate : Real.exp (-3*z^2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg z])
    have htail : 2 * Real.exp (-(t:ℝ)^2 / 2) ≤ (1/8) * Real.exp (-(t:ℝ)/90) := by
      have hk : (16:ℝ) ≤ Real.exp ((t:ℝ)^2/2 - t/90) :=
        le_trans (by nlinarith) (Real.add_one_le_exp _)
      have hh := mul_le_mul_of_nonneg_right hk (Real.exp_pos (-(t:ℝ)^2/2)).le
      rw [← Real.exp_add, show (t:ℝ)^2/2 - t/90 + (-(t:ℝ)^2/2) = -(t:ℝ)/90 by ring] at hh
      linarith
    have hu' : 1 / (2:ℝ)^t ≤ 1/8 * Real.exp (-(t:ℝ)/90) := by
      rw [div_le_iff₀ (by positivity), ← Real.rpow_natCast]
      rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2), mul_assoc, ← Real.exp_add]
      have hh := Real.add_one_le_exp (-(t:ℝ)/90 + Real.log 2 * (t:ℝ))
      nlinarith
    refine le_trans (b := Real.exp (-(t:ℝ)/90)) ?_ (Real.exp_le_exp.mpr ?_)
    · nlinarith [large_parity_prefix t z hz (le_of_not_ge ht'),
        mul_nonneg (by positivity : 0 ≤ 1/(2:ℝ)^t) hv]
    · nlinarith

private lemma integral_avg_all {t : ℕ} (f : (Fin t → Bool) → E2 → ℝ)
    (hm : ∀ x, Measurable (f x)) (hn : ∀ x y, 0 ≤ f x y) :
    eLpNorm (fun y => avgAll fun x => f x y) 1 volume =
      (∑ x, eLpNorm (f x) 1 volume) / (2:ENNReal)^t := by
  have hf (y : E2) : 0 ≤ avgAll (fun x => f x y) :=
    div_nonneg (Finset.sum_nonneg (fun i _ => hn i y)) (by positivity)
  simp only [eLpNorm_one_eq_lintegral_enorm, Real.enorm_eq_ofReal_abs,
    abs_of_nonneg (hf _), abs_of_nonneg (hn _ _)]
  have h (y : E2) : ENNReal.ofReal (avgAll fun x => f x y) =
      ((2:ENNReal)^t)⁻¹ * ∑ x, ENNReal.ofReal (f x y) := by
    rw [avgAll, ENNReal.ofReal_div_of_pos (by positivity),
      ENNReal.ofReal_sum_of_nonneg (fun x _ => hn x y),
      ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat, ENNReal.div_eq_inv_mul]
  simp_rw [h]
  rw [lintegral_const_mul' _ _ (by simp), lintegral_finsetSum _ (fun i _ => (hm i).ennreal_ofReal),
    ENNReal.div_eq_inv_mul]

private lemma local_parity_integral (z : ℝ) (hz : 1 ≤ z) (t : ℕ) (a b : Fin t → ℝ) :
    eLpNorm (localF (pParity (vz z) a b)) 1 volume =
      (1 + ∑ s ∈ nonzeroStrs t, eLpNorm (walsh (pParity (vz z) a b) s) 1 volume) /
      (2:ENNReal)^t := by
  let p := pParity (vz z) a b
  have hz' : 0 < z := by linarith
  have hv : 0 < vz z := by unfold vz; positivity
  have hp (x) : Continuous (p x) := by unfold p pParity g2; fun_prop
  have hn (x y) : 0 ≤ p x y := by unfold p pParity g2; positivity
  have hw (s) : Measurable (fun y => |walsh p s y|) := by
    apply Continuous.measurable
    unfold walsh avgAll
    fun_prop
  have hl : localF p = fun y => avgAll (fun s => |walsh p s y|) :=
    funext fun y => localF_eq_avgWalsh p y (fun x => hn x y)
  have hnorm (s) : eLpNorm (fun y => |walsh p s y|) 1 volume = eLpNorm (walsh p s) 1 volume := by
    simp [eLpNorm_one_eq_lintegral_enorm, Real.enorm_eq_ofReal_abs]
  have h0 : eLpNorm (walsh p (zeroStr t)) 1 volume = 1 := by
    have he : walsh p (zeroStr t) = fun y => avgAll (fun x => p x y) := by
      funext y
      simp [walsh, walsh_zero]
    have hmass (x) : eLpNorm (p x) 1 volume = 1 := by
      simp only [eLpNorm_one_eq_lintegral_enorm, Real.enorm_eq_ofReal_abs, abs_of_nonneg (hn x _)]
      exact gauss_total _ _ hv
    rw [he, integral_avg_all p (fun x => (hp x).measurable) hn]
    simp [hmass, ENNReal.div_self]
  change eLpNorm (localF p) 1 volume = _
  rw [hl, integral_avg_all _ hw (fun _ _ => abs_nonneg _)]
  simp_rw [hnorm]
  rw [nonzeroStrs, Finset.filter_ne',
      ← Finset.add_sum_erase Finset.univ (fun s => eLpNorm (walsh p s) 1 volume)
        (Finset.mem_univ (zeroStr t)), h0]

theorem parity_factor (h33 : L33) (h34 : L34) : L35 := by
  intro z hz t ht a b hab
  let v := avgNonzero (T := t) (fun σ => eLpNorm (walsh (pParity (vz z) a b) σ) 1 volume)
  have hA := h33 z hz t ht a b hab
  have hB := h34 z hz t ht a b hab
  have hv : v ≠ ⊤ := (lt_of_le_of_lt hB ENNReal.ofReal_lt_top).ne
  have ht' : 1 < (2:ℝ)^t := one_lt_pow₀ (by norm_num) (by omega)
  have hn : ENNReal.ofReal ((2:ℝ)^t - 1) = 2^t - 1 := by
    rw [ENNReal.ofReal_sub _ (by norm_num), ENNReal.ofReal_pow (by norm_num)]
    simp
  have hN : 0 < (2 : ENNReal)^t - 1 := by rw [← hn]; exact ENNReal.ofReal_pos.mpr (by linarith)
  have hfin : (2 : ENNReal)^t - 1 ≠ ⊤ := by rw [← hn]; exact ENNReal.ofReal_ne_top
  have hbound := parity_numeric_bound z hz t ht v.toReal ENNReal.toReal_nonneg
    (ENNReal.toReal_le_of_le_ofReal (by positivity) hA)
    (ENNReal.toReal_le_of_le_ofReal (by positivity) hB)
  rw [local_parity_integral z hz t a b]
  refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal hbound)
  rw [show 1/(2:ℝ)^t + (1 - 1/(2:ℝ)^t) * v.toReal =
    (1 + ((2:ℝ)^t - 1) * v.toReal)/(2:ℝ)^t by field_simp]
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_add (by norm_num)
    (mul_nonneg (by linarith) ENNReal.toReal_nonneg),
    ENNReal.ofReal_mul (by linarith), ENNReal.ofReal_toReal hv, hn,
    ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  unfold v avgNonzero
  rw [ENNReal.mul_div_cancel hN.ne' hfin]
end SqueezeSense
end

-- ParityTail
section
open MeasureTheory

namespace SqueezeSense
namespace ParityTail

private def box (t : ℕ) : Set E2 :=
  WithLp.ofLp (p := 2) ⁻¹' Set.Icc (fun _ : Fin 2 => -2*(t:ℝ)) (fun _ => 2*(t:ℝ))

private theorem box_meas (t : ℕ) : MeasurableSet (box t) :=
  measurableSet_Icc.preimage (PiLp.volume_preserving_ofLp (Fin 2)).measurable

private theorem box_vol (t : ℕ) :
    volume (box t) = (ENNReal.ofReal (4*t))^2 := by
  rw [box, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage measurableSet_Icc.nullMeasurableSet,
    Real.volume_Icc_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [show 2*(t:ℝ) - -2*t = 4*t by ring]

private theorem inner_le (t : ℕ) (f : E2 → ℝ) (hf : Continuous f) :
    (∫⁻ y in box t, ‖f y‖ₑ) ≤ eLpNorm f 2 volume * ENNReal.ofReal (4*t) := by
  rw [← eLpNorm_one_eq_lintegral_enorm]
  refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (q := 2) (by norm_num)
    hf.aestronglyMeasurable).trans ?_
  rw [Measure.restrict_apply_univ, box_vol, ← ENNReal.rpow_natCast_mul]
  norm_num
  exact mul_le_mul_left (eLpNorm_mono_measure f Measure.restrict_le_self) _

private theorem far {t : ℕ} {μ y : E2} (hx : ∀ i : Fin 2, |μ i| ≤ t) (hy : y ∉ box t) :
    (t:ℝ) ≤ ‖y - μ‖ := by
  by_contra! h
  apply hy
  have hb (i : Fin 2) : |y i| ≤ 2 * t := by
    have hu : |y i - μ i| ≤ ‖y-μ‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y-μ) i
    obtain ⟨h₁, h₂⟩ := abs_le.mp (hu.trans h.le)
    obtain ⟨h₃,h₄⟩ := abs_le.mp (hx i)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  exact ⟨fun i => by simpa [neg_mul] using (abs_le.mp (hb i)).1, fun i => (abs_le.mp (hb i)).2⟩

private theorem coord_le {t : ℕ} (a : Fin t → ℝ) (x : Fin t → Bool)
    (ha : ∀ i, a i ^ 2 ≤ 1) : |∑ j, a j * bit (x j)| ≤ t := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ (1 : ℝ) ?_).trans (by simp)
  intro i _
  cases h : x i
  · simp [bit]
  · simp only [bit, if_true, mul_one]
    exact abs_le.mpr ⟨by nlinarith [ha i],by nlinarith [ha i]⟩

private theorem compare_gauss {t : ℕ} {v : ℝ} (hv : 0 < v) (hv' : v ≤ 1/2)
    {μ y : E2} (hy : (t:ℝ) ≤ ‖y - μ‖) :
    g2 μ v y ≤ 2 * Real.exp (-(t:ℝ)^2/2) * g2 μ (2*v) y := by
  have hsq : (t:ℝ)^2 ≤ ‖y-μ‖^2 := by gcongr
  have h : -‖y-μ‖^2 / (2*v) ≤ -(t:ℝ)^2/2 + -‖y-μ‖^2 / (2*(2*v)) := by
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hv' (sq_nonneg (t:ℝ))]
  unfold g2
  refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h)
    (show 0 ≤ (2 * Real.pi * v)⁻¹ by positivity)).trans ?_
  rw [Real.exp_add]
  exact le_of_eq (by field_simp)

private theorem outer_le (z : ℝ) (hz : 1 ≤ z) {t : ℕ} (a b : Fin t → ℝ)
    (hab : ∀ i, a i ^ 2 + b i ^ 2 ≤ 1) (σ : Fin t → Bool) :
    (∫⁻ y in (box t)ᶜ, ‖walsh (pParity (vz z) a b) σ y‖ₑ) ≤
      ENNReal.ofReal (2 * Real.exp (-(t:ℝ)^2/2)) := by
  let w := 2 * Real.exp (-(t:ℝ)^2/2)
  let μ (x : Fin t → Bool) := vec2 (∑ j, a j * bit (x j)) (∑ j, b j * bit (x j))
  let g (x : Fin t → Bool) (y : E2) := g2 (μ x) (2 * vz z) y
  have hw : 0 ≤ w := by unfold w; positivity
  have hv : 0 < vz z := by
    have h : 0 < z := by linarith
    unfold vz
    positivity
  have hv' : vz z ≤ 1/2 :=
    one_div_le_one_div_of_le (by norm_num) (by nlinarith : 2 ≤ 10*z^2)
  have hm (x : Fin t → Bool) (i : Fin 2) : |μ x i| ≤ t := by
    fin_cases i
    · exact coord_le a x fun j => by nlinarith [hab j, sq_nonneg (b j)]
    · exact coord_le b x fun j => by nlinarith [hab j, sq_nonneg (a j)]
  have hg (x : Fin t → Bool) (y : E2) : 0 ≤ g x y := by unfold g g2; positivity
  have hgm (x : Fin t → Bool) : Measurable (fun y => ENNReal.ofReal (g x y)) := by
    have hcg : Continuous (g x) := by unfold g g2; fun_prop
    exact hcg.measurable.ennreal_ofReal
  have hgn (x : Fin t → Bool) :
      (∫⁻ y, ENNReal.ofReal (g x y)) = 1 :=
    gauss_total (μ x) _ (by positivity)
  let major := fun y => ENNReal.ofReal (w / 2^t) *
    ∑ x, ENNReal.ofReal (g x y)
  have hmaj : (∫⁻ y, major y) = ENNReal.ofReal w := by
    unfold major
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_finsetSum _ (fun x _ => hgm x)]
    simp_rw [hgn]
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => zero_le_one),
      ← ENNReal.ofReal_mul (by positivity)]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat, div_mul_cancel₀ _ (by positivity : (2:ℝ)^t ≠ 0)]
  change _ ≤ ENNReal.ofReal w
  rw [← hmaj]
  refine le_trans ?_ (lintegral_mono' (Measure.restrict_le_self (s := (box t)ᶜ)) (le_refl major))
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (box_meas t).compl] with y hy
  unfold major
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_sum_of_nonneg (fun x _ => hg x y),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [walsh, avgAll, abs_div, abs_of_pos (by positivity : 0 < (2:ℝ)^t),
    div_mul_eq_mul_div, Finset.mul_sum]
  refine div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum ?_)) (by positivity)
  intro x _
  have hsign : |walshSign x σ| = 1 := by unfold walshSign; split <;> norm_num
  rw [abs_mul, hsign, one_mul, abs_of_nonneg (show 0 ≤ pParity (vz z) a b x y by
    unfold pParity g2; positivity)]
  exact compare_gauss hv hv' (far (hm x) hy)

end ParityTail
end SqueezeSense

namespace SqueezeSense
open ParityTail

private theorem avgLinear {t : ℕ} (ht : 2 ≤ t) {f g : (Fin t → Bool) → ENNReal}
    (c d : ENNReal) (h : ∀ s, f s ≤ g s * c + d) :
    avgNonzero f ≤ avgNonzero g * c + d := by
  have hc : ((nonzeroStrs t).card : ENNReal) = 2^t - 1 := by
    rw [nonzeroStrs, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp [ENNReal.natCast_sub]
  have hn : (2:ENNReal)^t - 1 ≠ 0 :=
    (tsub_pos_iff_lt.mpr (one_lt_pow₀ (by norm_num) (by omega))).ne'
  have hfin : (2:ENNReal)^t - 1 ≠ ⊤ := ne_top_of_le_ne_top (by finiteness) tsub_le_self
  unfold avgNonzero
  refine (ENNReal.div_le_div_right (Finset.sum_le_sum (fun s _ => h s)) _).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul, hc,
    ENNReal.add_div, mul_comm _ d, ENNReal.mul_div_cancel_right hn hfin,
    div_eq_mul_inv, div_eq_mul_inv, mul_right_comm]

/-- Compare the Walsh L¹ and L² norms inside the square of side 4t.
Outside, each Gaussian density is dominated by its doubled-variance
counterpart times the tail factor. -/
theorem parity_tail (h32 : L32) : L33 := by
  intro z hz t ht a b hab
  have hz' : 0 < z := by linarith
  let f := fun s => walsh (pParity (vz z) a b) s
  have hcont (s) : Continuous (f s) := by
    unfold f walsh avgAll pParity g2
    fun_prop
  have hcmp (s : Fin t → Bool) : eLpNorm (f s) 1 volume ≤
      eLpNorm (f s) 2 volume * ENNReal.ofReal (4*t) + ENNReal.ofReal (2 * Real.exp (-(t:ℝ)^2/2)) := by
    rw [eLpNorm_one_eq_lintegral_enorm, ← lintegral_add_compl _ (box_meas t)]
    exact add_le_add (inner_le t _ (hcont s)) (outer_le z hz a b hab s)
  refine (avgLinear ht _ _ hcmp).trans ?_
  refine (add_le_add (mul_le_mul_left (h32 z hz t ht a b hab) _) le_rfl).trans ?_
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by positivity),Real.sqrt_div (by norm_num)]
  exact le_of_eq (by congr 2; ring)
end SqueezeSense
end

-- WalshEnergy
section
open MeasureTheory

namespace SqueezeSense
namespace WalshEnergy

private lemma orthog {t : ℕ} (x y : Fin t → Bool) :
    ∑ s, walshSign x s * walshSign y s = if x = y then (2:ℝ)^t else 0 := by
  split
  next h =>
    subst y
    have h1 (s : Fin t → Bool) : walshSign x s * walshSign x s = 1 := by
      unfold walshSign
      split <;> norm_num
    simp [h1]
  next h =>
    simp_rw [walshSign_product, ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (κ := fun _ : Fin t => Bool) (fun i b =>
      (if b then sgn (x i) else 1) * (if b then sgn (y i) else 1))]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    cases hx : x i <;> cases hy : y i <;> simp [hx, hy, sgn] at hi ⊢

private lemma parseval {t : ℕ} (p : (Fin t → Bool) → E2 → ℝ) (y : E2) :
    ∑ s, (walsh p s y)^2 = (∑ x, (p x y)^2) / (2:ℝ)^t := by
  have oneTerm (s : Fin t → Bool) :
      (walsh p s y)^2 = (∑ x, ∑ w, (walshSign x s * walshSign w s) *
          (p x y * p w y)) / ((2:ℝ)^t)^2 := by
    unfold walsh avgAll
    rw [div_pow, sq (∑ _, _), Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun w _ => by ring
  simp_rw [oneTerm]
  rw [← Finset.sum_div, Finset.sum_comm]
  have inner (x : Fin t → Bool) :
      (∑ s, ∑ w, (walshSign x s * walshSign w s) *
          (p x y * p w y)) = (2:ℝ)^t * (p x y)^2 := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, orthog, ite_mul, zero_mul]
    simp [sq]
  simp_rw [inner]
  rw [← Finset.mul_sum]
  field_simp

private lemma gaussian_sq (μ : E2) (v : ℝ) (hv : 0 < v) :
    (∫⁻ y, ENNReal.ofReal (g2 μ v y ^ 2)) = ENNReal.ofReal (1/(4 * Real.pi * v)) := by
  have he (y : E2) : g2 μ v y ^ 2 = 1 / (4 * Real.pi * v) * g2 μ (v/2) y := by
    unfold g2
    rw [mul_pow, ← Real.exp_nat_mul]
    push_cast
    rw [show 2 * (-‖y - μ‖ ^ 2 / (2 * v)) = -‖y - μ‖ ^ 2 / (2 * (v/2)) by ring]
    field_simp
    ring
  have hm := gauss_total μ (v/2) (by positivity)
  unfold intE2 at hm
  simp_rw [he, ENNReal.ofReal_mul (show 0 ≤ 1 / (4 * Real.pi * v) by positivity)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hm, mul_one]

private lemma norm_sq (f : E2 → ℝ) :
    eLpNorm f 2 volume ^ 2 = ∫⁻ y, ENNReal.ofReal (f y ^ 2) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp)]
  norm_num only [ENNReal.toReal_ofNat]
  rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
  norm_num [Real.enorm_eq_ofReal_abs, ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _)]

private lemma energy (z : ℝ) (hz : 1 ≤ z) (t : ℕ) (a b : Fin t → ℝ) :
    (∑ s, eLpNorm (walsh (pParity (vz z) a b) s) 2 volume ^ 2) =
      ENNReal.ofReal (5 * z ^ 2 / (2 * Real.pi)) := by
  let p := pParity (vz z) a b
  have hz0 : 0 < z := by linarith
  have hv : 0 < vz z := by unfold vz; positivity
  have cp (x) : Continuous (p x) := by unfold p pParity g2; fun_prop
  have cw (s) : Continuous (walsh p s) := by
    unfold walsh avgAll
    fun_prop
  have hs (x) : (∫⁻ y, ENNReal.ofReal (p x y ^ 2)) = ENNReal.ofReal (1/(4*Real.pi*vz z)) :=
    gaussian_sq _ _ hv
  change (∑ s, eLpNorm (walsh p s) 2 volume ^ 2) = _
  simp_rw [norm_sq]
  rw [← lintegral_finsetSum _ (fun s _ => show Measurable (fun y => ENNReal.ofReal (walsh p s y ^ 2)) from ((cw s).pow 2).measurable.ennreal_ofReal)]
  have he (y) : (∑ s, ENNReal.ofReal (walsh p s y ^ 2)) =
      ENNReal.ofReal (((2:ℝ)^t)⁻¹) * ∑ x, ENNReal.ofReal (p x y ^ 2) := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _), parseval, div_eq_inv_mul,
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  simp_rw [he]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_finsetSum _ (fun x _ => show Measurable (fun y => ENNReal.ofReal (p x y ^ 2)) from ((cp x).pow 2).measurable.ennreal_ofReal)]
  simp_rw [hs]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  unfold vz
  field_simp
  ring

private lemma mean_sq {t : ℕ} (ht : 2 ≤ t) (f : (Fin t → Bool) → ENNReal) (M : ℝ)
    (hm : 0 ≤ M) (h : (∑ s, (f s)^2) ≤ ENNReal.ofReal M) :
    avgNonzero f ≤ ENNReal.ofReal (Real.sqrt (2*M / (2:ℝ)^t)) := by
  have hf (s : Fin t → Bool) : f s ≠ ⊤ := by
    have hh := lt_of_le_of_lt ((Finset.single_le_sum (f := fun s => (f s)^2)
      (fun _ _ => bot_le) (Finset.mem_univ s)).trans h) ENNReal.ofReal_lt_top
    intro hs
    simp [hs] at hh
  let g := fun s => (f s).toReal
  let S := nonzeroStrs t
  have card : S.card = 2^t - 1 := by
    simp [S, nonzeroStrs, Finset.filter_ne']
  have htwo : 2 ≤ (2:ℝ)^t :=
    le_trans (by norm_num : (2:ℝ) ≤ 2^2) (pow_le_pow_right₀ (by norm_num) ht)
  have hc : (S.card : ℝ) = 2^t - 1 := by
    rw [card, Nat.cast_sub (one_le_pow₀ (by norm_num))]
    simp
  have hg : (∑ s ∈ S, g s ^ 2) ≤ M := by
    apply (ENNReal.ofReal_le_ofReal_iff hm).mp
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
    simp only [g, ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hf _)]
    exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => bot_le)) h
  have hpos : 0 < (S.card : ℝ) := by linarith
  have hg' : (∑ s ∈ S, g s) / S.card ≤ Real.sqrt (2*M / (2:ℝ)^t) := by
    apply Real.le_sqrt_of_sq_le
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    have cs : (∑ s ∈ S, g s)^2 ≤ S.card * (∑ s ∈ S, g s^2) := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) g
    calc
      _ ≤ (S.card : ℝ) * M * (2:ℝ)^t := by
        exact mul_le_mul_of_nonneg_right (cs.trans (by gcongr)) (by positivity)
      _ ≤ 2*M*S.card^2 := by
        have := mul_nonneg (mul_nonneg hpos.le hm) (show 0 ≤ 2*(S.card:ℝ) - 2^t by linarith)
        nlinarith only [this]
  have hfinal := ENNReal.ofReal_le_ofReal hg'
  rw [ENNReal.ofReal_div_of_pos hpos, ENNReal.ofReal_sum_of_nonneg (fun _ _ => ENNReal.toReal_nonneg),
    hc, ENNReal.ofReal_sub _ (show (0:ℝ) ≤ 1 by norm_num), ENNReal.ofReal_pow (show (0:ℝ) ≤ 2 by norm_num)] at hfinal
  simpa [avgNonzero, S, g, ENNReal.ofReal_toReal (hf _)] using hfinal

end WalshEnergy

theorem parity_l2 : L32 := by
  intro z hz t ht a b _
  have h := WalshEnergy.mean_sq ht _ _ (by positivity) (WalshEnergy.energy z hz t a b).le
  refine h.trans (le_of_eq ?_)
  congr 1
  rw [show 2 * (5 * z ^ 2 / (2 * Real.pi)) / (2:ℝ)^t =
    5 / Real.pi * z ^ 2 / (2:ℝ)^t by ring, Real.sqrt_div (by positivity),
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by linarith), Real.sqrt_eq_rpow,
    Real.sqrt_eq_rpow, ← Real.rpow_natCast_mul (by norm_num)]
  ring_nf
end SqueezeSense
end

-- PairGauss
section
namespace SqueezeSense
open MeasureTheory

private lemma gauss_prod_center (z : ℝ) (u v y : E2) :
    g2 u (vz z) y * g2 v (vz z) y =
      Real.exp (-(5 / 2) * z ^ 2 * ‖u-v‖^2) *
        (g2 ((1/2:ℝ) • (u+v)) (vz z) y)^2 := by
  have he (x : E2) : -(‖y - x‖ ^ 2) / (2 * vz z) =
      -5 * z^2 * ‖y-x‖^2 := by
    rw [vz, div_eq_mul_inv, mul_inv, one_div, inv_inv]
    ring
  unfold g2
  simp only [he]
  rw [mul_mul_mul_comm, ← Real.exp_add, mul_pow, pow_two (Real.exp _), ← Real.exp_add,
    mul_left_comm (Real.exp _), ← Real.exp_add, ← pow_two]
  congr 2
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs]
  ring

private lemma abs_pair_real {P Q R δ : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hR : 0 ≤ R) (hδ : 0 ≤ δ) (h : 2*δ*R^2 ≤ P*Q) :
    |P-Q|/2 + 2*δ*R ≤ ((1+δ)/2)*(P+Q) := by
  have h₁ : 4*δ*R ≤ δ*P+2*Q := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    linarith only [mul_le_mul_of_nonneg_left h hδ, sq_nonneg (δ*P-2*Q)]
  have h₂ : 4*δ*R ≤ δ*Q+2*P := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    linarith only [mul_le_mul_of_nonneg_left h hδ, sq_nonneg (δ*Q-2*P)]
  rcases le_total P Q with h' | h'
  · rw [abs_of_nonpos (sub_nonpos.mpr h')]
    linarith [mul_nonneg hδ hP]
  · rw [abs_of_nonneg (sub_nonneg.mpr h')]
    linarith [mul_nonneg hδ hQ]

private lemma gauss_int (μ : E2) (z : ℝ) (hz : 1 ≤ z) :
    Integrable (g2 μ (vz z)) volume ∧ (∫ y, g2 μ (vz z) y) = 1 := by
  have hn : ∀ y, 0 ≤ g2 μ (vz z) y := fun y => by unfold g2 vz; positivity
  have hz0 : 0 < z := by linarith
  have h := gauss_total μ (vz z) (by unfold vz; positivity)
  have hi : Integrable (g2 μ (vz z)) volume := by
    refine ⟨(show Continuous (g2 μ (vz z)) from by unfold g2; fun_prop).aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    simp_rw [Real.enorm_eq_ofReal (hn _)]
    exact lt_of_eq_of_lt h ENNReal.one_lt_top
  exact ⟨hi, ENNReal.ofReal_eq_one.mp ((ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ hn)).trans h)⟩

/-- Gaussian overlap via a pointwise majorant involving the midpoint density. -/
theorem gauss_pair_l1 (z : ℝ) (hz : 1 ≤ z) (u v : E2) (D : ℝ) (h : ‖u - v‖ ^ 2 ≤ D) :
    (∫⁻ y, ENNReal.ofReal (|g2 u (vz z) y - g2 v (vz z) y| / 2)) ≤
      ENNReal.ofReal (1 - Real.exp (-(5 / 2) * z^2 * D) / 2) := by
  let δ := Real.exp (-(5 / 2) * z^2 * D) / 2
  let m := (1/2:ℝ) • (u+v)
  let P := g2 u (vz z)
  let Q := g2 v (vz z)
  let R := g2 m (vz z)
  have hδ : 0 ≤ δ := by unfold δ; positivity
  have ha (y : E2) : |P y-Q y|/2 + 2*δ*R y ≤ ((1+δ)/2)*(P y+Q y) := by
    refine abs_pair_real (by unfold P g2 vz; positivity) (by unfold Q g2 vz; positivity)
      (by unfold R g2 vz; positivity) hδ ?_
    dsimp only [P,Q,R,m,δ]
    rw [gauss_prod_center, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
    exact mul_le_mul_of_nonpos_left h (by nlinarith [sq_nonneg z])
  obtain ⟨hP,hu⟩ := gauss_int u z hz
  obtain ⟨hQ,hv⟩ := gauss_int v z hz
  obtain ⟨hR,hm⟩ := gauss_int m z hz
  have hd : Integrable (fun y => |P y - Q y|/2) volume := (hP.sub hQ).abs.div_const _
  have hg := integral_mono (hd.add (hR.const_mul (2*δ)))
    ((hP.add hQ).const_mul ((1+δ)/2)) ha
  simp only [Pi.add_apply] at hg
  rw [integral_add hd (hR.const_mul _), integral_const_mul, hm, integral_const_mul,
    integral_add hP hQ, hu,hv] at hg
  rw [← ofReal_integral_eq_lintegral_ofReal hd (ae_of_all _ (fun y => by
    change 0 ≤ |P y-Q y|/2
    positivity))]
  apply ENNReal.ofReal_le_ofReal
  change (∫ y, |P y-Q y|/2) ≤ 1-δ
  linarith only [hg]

end SqueezeSense
end

-- CoeffPair
section
open MeasureTheory

namespace SqueezeSense
namespace WalshPair

variable {t : ℕ}

def flip (i : Fin t) : (Fin t → Bool) ≃ (Fin t → Bool) where
  toFun x := fun j => if j = i then !(x j) else x j
  invFun x := fun j => if j = i then !(x j) else x j
  left_inv x := by funext j; by_cases h : j = i <;> simp [h]
  right_inv x := by funext j; by_cases h : j = i <;> simp [h]

@[simp] lemma flip_eq (i : Fin t) (x : Fin t → Bool) : flip i x i = !(x i) := by simp [flip]
lemma flip_ne {i j : Fin t} (x : Fin t → Bool) (h : j ≠ i) : flip i x j = x j := by simp [flip,h]

lemma sign_flip (s : Fin t → Bool) (i : Fin t) (hi : s i = true) (x : Fin t → Bool) :
    walshSign (flip i x) s = -walshSign x s := by
  simp only [walshSign_product]
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), ← Finset.prod_erase_mul _
    (fun j => if s j then sgn (x j) else 1) (Finset.mem_univ i)]
  have he := Finset.prod_congr (s₁ := Finset.univ.erase i) (s₂ := Finset.univ.erase i)
    (f := fun j => if s j then sgn (flip i x j) else 1)
    (g := fun j => if s j then sgn (x j) else 1) rfl
    (fun j hj => by rw [flip_ne x (Finset.mem_erase.mp hj).1])
  rw [he, flip_eq]
  cases hx : x i <;> simp [hi, sgn]

lemma paired_bound (s : Fin t → Bool) (i : Fin t) (hi : s i = true)
    (f : (Fin t → Bool) → E2 → ℝ) (y : E2) :
    |walsh f s y| ≤ avgAll (fun x => |f x y - f (flip i x) y| / 2) := by
  have he (x : Fin t → Bool) :
      walshSign x s * f x y + walshSign (flip i x) s * f (flip i x) y =
      walshSign x s * (f x y - f (flip i x) y) := by rw [sign_flip s i hi x]; ring
  have hu : ∑ x, walshSign x s * f x y =
      (∑ x, walshSign x s * (f x y - f (flip i x) y)) / 2 := by
    simp_rw [← he, Finset.sum_add_distrib]
    rw [Equiv.sum_comp (flip i) (fun x => walshSign x s * f x y)]
    ring
  unfold walsh avgAll
  rw [hu, abs_div, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2),
    abs_of_pos (by positivity : (0:ℝ) < 2^t), ← Finset.sum_div]
  refine div_le_div_of_nonneg_right (div_le_div_of_nonneg_right ?_ (by norm_num)) (by positivity)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl ?_))
  intro x _
  rw [abs_mul, show |walshSign x s| = 1 by unfold walshSign; split <;> norm_num, one_mul]

theorem paired_l1 (s : Fin t → Bool) (i : Fin t) (hi : s i = true)
    (f : (Fin t → Bool) → E2 → ℝ) (hf : ∀ x, Measurable (f x)) (C : ENNReal)
    (hC : ∀ x, (∫⁻ y, ENNReal.ofReal (|f x y - f (flip i x) y| / 2)) ≤ C) :
    eLpNorm (walsh f s) 1 volume ≤ C := by
  rw [eLpNorm_one_eq_lintegral_enorm]
  simp_rw [Real.enorm_eq_ofReal_abs]
  refine le_trans (lintegral_mono fun y => ENNReal.ofReal_le_ofReal (paired_bound s i hi f y)) ?_
  unfold avgAll
  have hpos (y : E2) (x : Fin t → Bool) (_ : x ∈ Finset.univ) : 0 ≤ |f x y - f (flip i x) y| / 2 := by positivity
  simp_rw [ENNReal.ofReal_div_of_pos (by positivity : (0:ℝ) < 2^t),
    ENNReal.ofReal_sum_of_nonneg (hpos _), ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 2),
    ENNReal.ofReal_ofNat, ENNReal.div_eq_inv_mul]
  rw [lintegral_const_mul' _ _ (by simp),
    lintegral_finsetSum (f := fun x y => ENNReal.ofReal (|f x y - f (flip i x) y| / 2)) _ (fun x _ => (((hf x).sub (hf (flip i x))).abs.div_const 2).ennreal_ofReal)]
  refine le_trans (mul_le_mul_right (Finset.sum_le_sum fun x _ => hC x) _) ?_
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  rw [← mul_assoc, ENNReal.inv_mul_cancel (by positivity) (by finiteness), one_mul]

theorem flip_diff {M : Type} [AddCommGroup M] (i : Fin t) (x : Fin t → Bool)
    (g : Fin t → Bool → M) :
    (∑ j, g j (x j)) - (∑ j, g j (flip i x j)) = g i (x i) - g i (!(x i)) := by
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem i (Finset.mem_univ _), flip_eq]
  intro j _ hj
  rw [flip_ne x hj, sub_self]

end WalshPair
end SqueezeSense
end

-- ParityUniform
section
open MeasureTheory
namespace SqueezeSense

namespace WalshPair

private lemma center_diff {t : ℕ} (i : Fin t) (a b : Fin t → ℝ)
    (hab : ∀ j, a j^2 + b j^2 ≤ 1) (x : Fin t → Bool) :
    ‖vec2 (∑ j, a j * bit (x j)) (∑ j, b j * bit (x j)) -
      vec2 (∑ j, a j * bit (flip i x j)) (∑ j, b j * bit (flip i x j))‖^2 ≤ 1 := by
  simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs,
    vec2, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [flip_diff i x (fun j r => a j * bit r), flip_diff i x (fun j r => b j * bit r)]
  cases hx : x i <;> simpa [bit] using hab i

theorem single_parity (z : ℝ) (hz : 1 ≤ z) (t : ℕ)
    (a b : Fin t → ℝ) (hab : ∀ j, a j ^ 2 + b j ^ 2 ≤ 1) (s : Fin t → Bool)
    (hs : s ≠ zeroStr t) :
    eLpNorm (walsh (pParity (vz z) a b) s) 1 volume ≤
      ENNReal.ofReal (Real.exp (-(1 / 3) * Real.exp (-5 * z ^ 2 / 2))) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hs
  have hi' : s i = true := by cases h : s i <;> simp [h,zeroStr] at hi ⊢
  refine paired_l1 s i hi' _ (fun x => ?_) _ (fun x => ?_)
  · unfold pParity g2
    fun_prop
  · refine (gauss_pair_l1 z hz _ _ 1 (center_diff i a b hab x)).trans ?_
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ (Real.add_one_le_exp _))
    rw [show -(5/2:ℝ) * z^2 * 1 = -5 * z^2 / 2 by ring]
    linarith [Real.exp_pos (-5*z^2/2)]

end WalshPair

theorem parity_uniform : L34 := by
  intro z hz t ht a b hab
  unfold avgNonzero
  refine (ENNReal.div_le_div_right (Finset.sum_le_sum fun s hs =>
    WalshPair.single_parity z hz t a b hab s (Finset.mem_filter.mp hs).2) _).trans ?_
  have hcard : (nonzeroStrs t).card = 2 ^ t - 1 := by
    rw [nonzeroStrs, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp
  have hgt : 1 < (2 : ℕ) ^ t := one_lt_pow₀ (by norm_num) (by omega)
  have hne : ((2 ^ t - 1 : ℕ) : ENNReal) ≠ 0 := by exact_mod_cast (show 2 ^ t - 1 ≠ 0 by omega)
  have he : ((2 ^ t - 1 : ℕ) : ENNReal) = 2 ^ t - 1 := by
    rw [ENNReal.natCast_sub]; simp
  unfold nonzeroStrs at hcard
  rw [Finset.sum_const, nsmul_eq_mul, hcard, ← he, mul_comm, ENNReal.mul_div_cancel_right hne (by simp)]

end SqueezeSense
end


open MeasureTheory ProbabilityTheory Filter Topology SqueezeSense

theorem solution (T : ℕ) (hT : 1 ≤ T) (z : ℝ) (hz : 1 ≤ z) (φ : ℝ → ℝ) (hφ : IsPulseShape φ) :
    (∀ (S : ℝ) (G : GTree (Fin T → Bool)), IsGaussProtocol z S (pulsedSig φ) G →
      Solves14 T (pulsedSig φ) G →
      (T : ℝ) * ((1 / 3) * Real.exp (Real.exp (-3 * z ^ 2) * T / 90) - 1) ≤ S) ∧
    (∀ (S : ℝ) (G : GTree ((Fin T → Bool) → Bool)), IsGaussProtocol z S (pulsedSig φ) G →
      Solves17 T (pulsedSig φ) G →
      (T : ℝ) * ((1 / 3) * Real.exp (Real.exp (-3 * z ^ 2) * T / 90) - 1) ≤ S) := by
  exact (final39 pulse_bridge (l27_direct) (parity_leaf) (parity_rates coin_total (of_unit_mixture_parity) (parity_factor (parity_tail (parity_l2)) (parity_uniform)))) T hT z hz φ hφ
