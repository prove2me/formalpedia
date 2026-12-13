-- Prove2me | solution 1 for SqueezeSense.lemma_38
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-13T19:35:30.363438+00:00
-- url     : https://prove2.me/submissions/45f66b3c-eb28-4f10-bdbf-452b3551fceb

import Mathlib
import Definitions.hex_f5.hex_b8.Def_SqueezeSense_Basic
import Definitions.hex_13.hex_d4.Def_SqueezeSense_Signal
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

def L38 : Prop :=
  ∀ (T : ℕ) (_hT : 1 ≤ T) (z : ℝ) (_hz : 1 ≤ z) (n : ℕ)
    (F : FTree T ((Fin T → Bool) → Bool)) (_hF : F.Valid ((n * T : ℕ) : ℝ) n 0)
    (_hsucc : (2 / 3 : ENNReal) ≤ succ26 (vz z) F (parityLaw T)), (1 / 3) * Real.exp (Real.exp (-3 * z ^ 2) * T / 90) ≤ n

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

-- GameEnd
section
namespace SqueezeSense
open MeasureTheory
def GameBound {T : ℕ} (z : ℝ) (q : (Fin T → Bool) → ProbabilityMeasure (Fin T → ℝ))
    (C : ℝ) (n : ℕ) (F : FTree T ((Fin T → Bool) → Bool)) : Prop :=
  fInt (fun l => ∑ s ∈ nonzeroStrs T,
    2 * max (F.leafLaw (vz z) (q (zeroStr T)) l) (F.leafLaw (vz z) (q s) l)) ≤
    2 * (nonzeroStrs T).card + 2 * (nonzeroStrs T).card * ENNReal.ofReal C * n
end SqueezeSense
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

-- CondBudget
section
namespace SqueezeSense
open MeasureTheory
namespace CondRow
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

private lemma tInt_direct (g : List TOut → ENNReal) :
    (∫⁻ y, g [.inl y]) ≤ tInt g := by
  have h := ENNReal.le_tsum
    (f := fun n => iterInt (intSum intE2 uInt) n g) 1
  exact le_trans le_self_add h

private lemma tInt_unit (g : List TOut → ENNReal) :
    (∫⁻ y, g [.inr [y]]) ≤ tInt g := by
  have h := ENNReal.le_tsum
    (f := fun n => iterInt (intSum intE2 uInt) n g) 1
  have hu := ENNReal.le_tsum
    (f := fun n => iterInt intE2 n (fun l => g [.inr l])) 1
  exact le_trans hu (le_trans le_add_self h)

private noncomputable def dens (z : ℝ) (a b : Fin T → ℝ)
    (q : ProbabilityMeasure (Fin T → ℝ)) (y : E2) : ENNReal :=
  ∫⁻ m, ENNReal.ofReal (g2 (vec2 (a ⬝ᵥ m) (b ⬝ᵥ m)) (vz z) y)
      ∂(q : Measure (Fin T → ℝ))

private lemma single (hT : 1 ≤ T) (z : ℝ) (a b : Fin T → ℝ) (hab : ∀ j, a j ^ 2 + b j ^ 2 ≤ 1) :
    ∃ (B : TTree) (l : E2 → List TOut), B.IsTTimeTree T ∧
      (∀ g : List TOut → ENNReal, (∫⁻ y, g (l y)) ≤ tInt g) ∧
      (∀ q y, B.leafLaw (vz z) q (l y) = dens z a b q y) := by
  by_cases h : 2 ≤ T
  · refine ⟨TTree.cond2 T a b (fun _ => .leaf), fun y => [.inl y], ?_, tInt_direct, ?_⟩
    · simpa [TTree.IsTTimeTree, TTree.Valid] using And.intro h hab
    intro q y
    simp [TTree.leafLaw, TTree.dens, dens, extendBlock, dotProduct]
  · obtain rfl : T = 1 := by omega
    let U := UTree.exp 1 (a 0) (b 0) (fun _ => .leaf)
    refine ⟨TTree.unit U (fun _ => .leaf), fun y => [.inr [y]], ?_, tInt_unit, ?_⟩
    · have hs : Real.sqrt (a 0 ^ 2 + b 0 ^ 2) ≤ 1 := Real.sqrt_le_iff.mpr
        ⟨by norm_num, by simpa using hab 0⟩
      simp [U, TTree.IsTTimeTree, TTree.Valid, UTree.Valid, hs]
    intro q y
    simp [TTree.leafLaw, TTree.dens, UTree.dens, U, dens, extendBlock, dotProduct,
      mul_comm]

private lemma marginal_gap (hT : 1 ≤ T) (z : ℝ) (q : (Fin T → Bool) → ProbabilityMeasure (Fin T → ℝ))
    (C : ℝ) (hB : BlockBudget z q C)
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

end CondRow
end SqueezeSense

namespace SqueezeSense
open MeasureTheory
namespace CondRow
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

end CondRow

open CondRow in
theorem cond_budget (h27 : L27) {T : ℕ} (hT : 1 ≤ T) (z : ℝ) (hz : 1 ≤ z)
    (q : (Fin T → Bool) → ProbabilityMeasure (Fin T → ℝ))
    (C : ℝ) (hB : BlockBudget z q C) (τ : ℕ) (hτ : 2 ≤ τ)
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

-- GameTree
section
namespace SqueezeSense
open MeasureTheory

private lemma coin_budget {T : ℕ} (C : ℝ) :
    RowBudget (T := T) intE2 (fun _ y => ENNReal.ofReal (coinDens y)) 0 C := by
  intro a b _ hb
  have hf : (∑ s, b s) ≠ ⊤ := ENNReal.sum_ne_top.mpr (fun s _ => hb s)
  simp only [ediff, tsub_self, add_zero, Finset.sum_const_zero, mul_zero, zero_add,
    Nat.cast_zero, ← Finset.sum_mul, lower_intE2.const_mul _ _ hf, coin_total, mul_one, le_refl]

private lemma coin_law {T : ℕ} {α : Type} (N : E2 → FTree T α) (v : ℝ)
    (q : ProbabilityMeasure (Fin T → ℝ)) (k : ℕ) (y : E2) (l : List FOut) :
    fullLaw (.coin N) v q k (.inl y :: l) =
      ENNReal.ofReal (coinDens y) * fullLaw (N y) v q k l := by
  have h : 0 ≤ coinDens y := by unfold coinDens; split <;> norm_num
  simp only [fullLaw, FTree.dens, ENNReal.ofReal_mul h,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- Carry arbitrary likelihood weights through the tree. Each observation
updates both weights before the continuation bound is applied. -/
private theorem game_weighted (h27 : L27) (step : GameStep) {T : ℕ} (hT : 1 ≤ T)
    (z : ℝ) (hz : 1 ≤ z) (q : (Fin T → Bool) → ProbabilityMeasure (Fin T → ℝ))
    (C : ℝ) (hB : BlockBudget z q C) (n k : ℕ)
    (F : FTree T ((Fin T → Bool) → Bool)) (hF : F.Valid ((n * T : ℕ) : ℝ) n k)
    (a : ENNReal) (b : (Fin T → Bool) → ENNReal) :
    fInt (fun l => ∑ s ∈ nonzeroStrs T,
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
    refine (fInt_cons_le _).trans ?_
    simp [fullLaw, FTree.dens, hm, lower_fInt.zero, lower_tInt.zero, lower_intE2.zero, hF]
  | coin N ih =>
    rw [FTree.Valid] at hF
    have hem (q') : fullLaw (.coin N) (vz z) q' k [] = 0 := by simp [fullLaw, FTree.dens]
    have hno (q' y l) : fullLaw (.coin N) (vz z) q' k (.inr y :: l) = 0 := by
      simp [fullLaw, FTree.dens]
    refine (fInt_cons_le _).trans ?_
    simp only [hem, hno, coin_law, mul_zero, max_self, Finset.sum_const_zero,
      lower_fInt.zero, lower_tInt.zero, add_zero, zero_add]
    have hs := step hT lower_intE2 (coin_budget (T := T) C) a b (n-k)
    rw [Nat.zero_add] at hs
    refine le_trans (lower_intE2.mono fun y => ?_) hs
    simpa only [mul_assoc] using ih y k (hF y) (a * ENNReal.ofReal (coinDens y))
      (fun s => b s * ENNReal.ofReal (coinDens y))
  | cond3 τ u w N ih =>
    rw [FTree.Valid] at hF
    obtain ⟨hτ, hle, huw, _, hn⟩ := hF
    have hem (q') : fullLaw (.cond3 τ u w N) (vz z) q' k [] = 0 := by
      simp [fullLaw, FTree.dens]
    have hno (q' y l) : fullLaw (.cond3 τ u w N) (vz z) q' k (.inr y :: l) = 0 := by
      simp [fullLaw, FTree.dens]
    refine (fInt_cons_le _).trans ?_
    simp only [hem, hno, fullLaw_cond3 hT τ u w N _ hv, mul_zero, max_self,
      Finset.sum_const_zero, lower_fInt.zero, lower_tInt.zero, add_zero, zero_add]
    have hs := step hT lower_intE2 (cond_budget h27 hT z hz q C hB τ hτ u w huw)
      a b (n - (k + τ))
    rw [show τ + (n - (k + τ)) = n-k by omega] at hs
    refine le_trans (lower_intE2.mono fun y => ?_) hs
    simp only [← mul_assoc _ _ (fullLaw _ _ _ _ _)]
    exact ih y (k+τ) (hn y) _ _
  | block B N ih =>
    rw [FTree.Valid] at hF
    obtain ⟨hle, hb, hn⟩ := hF
    have hem (q') : fullLaw (.block B N) (vz z) q' k [] = 0 := by simp [fullLaw, FTree.dens]
    have hno (q' y l) : fullLaw (.block B N) (vz z) q' k (.inl y :: l) = 0 := by
      simp [fullLaw, FTree.dens]
    refine (fInt_cons_le _).trans ?_
    simp only [hem, hno, fullLaw_block hT B N _ hv _ _ hb, mul_zero, max_self,
      Finset.sum_const_zero, lower_fInt.zero, lower_intE2.zero, zero_add]
    have hr : RowBudget tInt (fun s => B.leafLaw (vz z) (q s)) 1 C := by
      intro x d hx hd
      simpa only [Nat.cast_one, mul_one] using hB B (full_block_rebase hb) x d hx hd
    have hs := step hT lower_tInt hr a b (n - (k + 1))
    rw [show 1 + (n - (k + 1)) = n-k by omega] at hs
    refine le_trans (lower_tInt.mono fun y => ?_) hs
    simpa only [mul_assoc] using ih y (k+1) (hn y) (a * B.leafLaw (vz z) (q (zeroStr T)) y)
      (fun s => b s * B.leafLaw (vz z) (q s) y)

theorem game_bound (h27 : L27) (step : GameStep) {T : ℕ} (hT : 1 ≤ T)
    (z : ℝ) (hz : 1 ≤ z) (q : (Fin T → Bool) → ProbabilityMeasure (Fin T → ℝ))
    (C : ℝ) (hB : BlockBudget z q C) (n : ℕ)
    (F : FTree T ((Fin T → Bool) → Bool)) (hF : F.Valid ((n * T : ℕ) : ℝ) n 0) :
    GameBound z q C n F := by
  have h := game_weighted h27 step hT z hz q C hB n 0 F hF 1 (fun _ => 1)
  unfold GameBound
  simpa only [FTree.leafLaw, fullLaw, one_mul, max_self, mul_one, Finset.sum_const, nsmul_eq_mul,
    Nat.sub_zero, mul_comm ((nonzeroStrs T).card : ENNReal) 2] using h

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

-- GameConclusion
section
namespace SqueezeSense
open MeasureTheory

private lemma guess_bound {T : ℕ} (z : ℝ)
    (q : (Fin T → Bool) → ProbabilityMeasure (Fin T → ℝ))
    (F : FTree T ((Fin T → Bool) → Bool)) (s : Fin T → Bool) :
    4 * ((1 / 2 : ENNReal) *
      (F.succProb (vz z) (q (zeroStr T)) (fun a => !(a s)) +
       F.succProb (vz z) (q s) (fun a => a s))) ≤
    fInt (fun l => 2 * max (F.leafLaw (vz z) (q (zeroStr T)) l)
      (F.leafLaw (vz z) (q s) l)) := by
  have h4 : (4:ENNReal) * (1/2) = 2 := by
    rw [show (4:ENNReal) = 2*2 by norm_num, mul_assoc, one_div,
      ENNReal.mul_inv_cancel (by norm_num) (by simp), mul_one]
  rw [← mul_assoc, h4, lower_fInt.const_mul 2 _ (by simp)]
  apply mul_le_mul_right
  unfold FTree.succProb
  refine (lower_fInt.add_le _ _).trans (lower_fInt.mono ?_)
  intro l
  unfold FTree.ansInd
  cases F.ans l with
  | none => simp
  | some a => cases hs : a s <;> simp [hs]

/-- The success criterion forces the sum of the pointwise larger of the two
leaf densities to be large. Lower-integral superadditivity suffices throughout. -/
theorem game_conclusion {T : ℕ} (hT : 1 ≤ T) (z : ℝ)
    (q : (Fin T → Bool) → ProbabilityMeasure (Fin T → ℝ))
    (C : ℝ) (hC : 0 < C) (n : ℕ) (F : FTree T ((Fin T → Bool) → Bool))
    (hg : GameBound z q C n F) (hsucc : (2 / 3 : ENNReal) ≤ succ26 (vz z) F q) :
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
  unfold succ26 avgNonzero at hsucc
  rw [← he] at hsucc
  have h := mul_le_mul_right ((ENNReal.le_div_iff_mul_le
    (Or.inl (by positivity)) (Or.inl (by simp))).mp hsucc) 4
  rw [Finset.mul_sum] at h
  have hup : (4:ENNReal) * (2/3 * S.card) ≤ 2 * S.card + 2 * S.card * ENNReal.ofReal C * n := by
    refine h.trans ((Finset.sum_le_sum (fun s _ => guess_bound z q F s)).trans ?_)
    exact (lower_fInt.sum_le S (fun s l => 2 * max (F.leafLaw (vz z) (q (zeroStr T)) l)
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

-- BlockSolves
section
namespace SqueezeSense
open MeasureTheory

/-- A weighted single-block estimate controls the success of any adaptive tree. -/
theorem block_solves (h27 : L27) {T : ℕ} (hT : 1 ≤ T)
    (z : ℝ) (hz : 1 ≤ z) (q : (Fin T → Bool) → ProbabilityMeasure (Fin T → ℝ))
    (C : ℝ) (hC : 0 < C) (hB : BlockBudget z q C) (n : ℕ)
    (F : FTree T ((Fin T → Bool) → Bool)) (hF : F.Valid ((n * T : ℕ) : ℝ) n 0)
    (hsucc : (2 / 3 : ENNReal) ≤ succ26 (vz z) F q) : 1 / (3 * C) ≤ n :=
  game_conclusion hT z q C hC n F (game_bound h27 game_step hT z hz q C hB n F hF) hsucc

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
private structure Law (K : ℝ → E2 → ℝ) : Prop where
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

private noncomputable def mass (p q : ℝ → ℝ) (r a b c : ℝ) (f : ℝ → ℝ) : ℝ :=
  a * (∫ x, f (p x) ∂(ampLaw : Measure ℝ)) + b * (∫ x, f (q x) ∂(ampLaw : Measure ℝ)) - c * f r

private lemma conserve {K : ℝ → E2 → ℝ} (hK : Law K) (p q : ℝ → ℝ)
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

private lemma coin_law : Law (fun _ => coinDens) := by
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

private lemma gauss_law (z : ℝ) (hz : 1 ≤ z) (a b : ℝ) :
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

-- WeightedUnit
section
namespace SqueezeSense
open MeasureTheory
namespace WeightedUnit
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

private lemma local_unit (z : ℝ) (U : UTree) (ys : List E2) :
    localF (pParityUnit (vz z) U) ys =
      (U.dens (vz z) 0 ys + U.dens (vz z) 1 ys +
        |U.dens (vz z) 0 ys - U.dens (vz z) 1 ys|)/4 := by
  let p := pParityUnit (vz z) U
  have hp (x : Fin 1 → Bool) : 0 ≤ p x ys := unit_dens_nonneg _ _ _ _
  rw [localF_eq_avgWalsh p ys hp, avgAll, unit_sum_bool, unit_walsh_pos p ys hp,
      unit_walsh_neg]
  simp only [p, pParityUnit, bit, Bool.false_eq_true, if_false, if_true]
  ring
end WeightedUnit

/-- Bound all three payoffs together by a signed mixture of the laws at
signals zero, one and one half. This works for lower integrals even when
the branch function of the adaptive tree need not be measurable. -/
theorem weighted_unit (z : ℝ) (hz : 1 ≤ z) (U : UTree) (hU : U.Valid 1 1 0)
    (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    uInt (fun ys => ENNReal.ofReal (a * localF (pParityUnit (vz z) U) ys +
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
    rw [WeightedUnit.local_unit]
    change 0 ≤ a * ((P ys + Q ys + |P ys - Q ys|)/4) + b * P ys + c * Q ys
    positivity
  have he (ys) : g ys ≤ (w+b) * P ys + (w+c) * Q ys - (a*δ) * R ys := by
    have hd : |P ys - Q ys| ≤ (1+δ)*(P ys + Q ys) - 4*δ*R ys := by
      simpa [integral_const, probReal_univ, P, Q, R] using unit_mix_overlap z U hU
        (fun _ => 0) (fun _ => 1) continuous_const continuous_const (1/2) 1 δ
        (by intro; norm_num) (by intros; norm_num) (by unfold δ; congr 2; ring) ys
    unfold g w
    rw [WeightedUnit.local_unit]
    change a * ((P ys + Q ys + |P ys - Q ys|)/4) + b * P ys + c * Q ys ≤ _
    linarith only [mul_le_mul_of_nonneg_left hd ha]
  have hlin := unit_linear z hz U hU (fun _ => 0) (fun _ => 1)
      continuous_const continuous_const (1/2) (w+b) (w+c) (a*δ)
      (fun ys => by simpa [integral_const, probReal_univ, P, Q, R] using (hg ys).trans (he ys))
  simp only [integral_const, probReal_univ, one_smul] at hlin
  refine (lower_uInt.mono (fun ys => ENNReal.ofReal_le_ofReal (he ys))).trans (hlin.trans ?_)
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

-- WeightedParity
section
open MeasureTheory
namespace SqueezeSense
namespace WeightedParity

private def WeightedUnit : Prop :=
  ∀ (z : ℝ) (_hz : 1 ≤ z) (U : UTree) (_hU : U.Valid 1 1 0)
    (a b c : ℝ) (_ha : 0 ≤ a) (_hb : 0 ≤ b) (_hc : 0 ≤ c),
    uInt (fun ys => ENNReal.ofReal (a * localF (pParityUnit (vz z) U) ys +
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
    uInt (fun ys => ENNReal.ofReal (a * localF (pParityUnit (vz z) U) ys +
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

end WeightedParity
end SqueezeSense

namespace SqueezeSense.WeightedParity

private lemma product_budget (h36 : L36) (hunit : WeightedUnit)
    (z : ℝ) (hz : 1 ≤ z) (T t : ℕ) (B : TTree) (hB : B.Valid T T t)
    (a : ℝ) (b : (Fin T → Bool) → ℝ) (ha : 0 ≤ a) (hb : ∀ x, 0 ≤ b x) :
    tInt (fun l => ENNReal.ofReal (a * B.fProd (vz z) l +
      ∑ x, b x * B.dens (vz z) (extendBlock (bitsToReal x)) t l)) ≤
      ENNReal.ofReal (a * decay z (T-t) + ∑ x, b x) := by
  induction B generalizing t a b with
  | leaf =>
    rw [TTree.Valid] at hB
    refine (tInt_cons_le _).trans ?_
    simp only [TTree.fProd, TTree.dens, mul_one, mul_zero, Finset.sum_const_zero,
      ENNReal.ofReal_zero, lower_tInt.zero, lower_intE2.zero, lower_uInt.zero, add_zero, hB,
      Nat.sub_self]
    simp [decay]
  | coin next ih =>
    rw [TTree.Valid] at hB
    refine (tInt_cons_le _).trans ?_
    simp only [TTree.fProd, TTree.dens, mul_zero, Finset.sum_const_zero,
      ENNReal.ofReal_zero, lower_tInt.zero, lower_uInt.zero, zero_add, add_zero]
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
    refine (tInt_cons_le _).trans ?_
    simp only [TTree.fProd, TTree.dens, mul_zero, Finset.sum_const_zero,
      ENNReal.ofReal_zero, lower_tInt.zero, lower_uInt.zero, zero_add, add_zero]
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
    refine (tInt_cons_le _).trans ?_
    simp only [TTree.fProd, TTree.dens, mul_zero, Finset.sum_const_zero,
      ENNReal.ofReal_zero, lower_tInt.zero, lower_intE2.zero, zero_add]
    let w := localF (pParityUnit (vz z) U)
    have hw : ∀ y, 0 ≤ w y := local_nonneg _ (fun _ y => unit_dens_nonneg z U _ y)
    let ξ : (Fin T → Bool) → Bool := fun x => extendBits x t
    have he (x : Fin T → Bool) : extendBlock (bitsToReal x) t = bit (ξ x) := by
      simp only [extendBlock, ξ, extendBits, dif_pos (show t < T by omega), bitsToReal]
    have hx := mixed_unit hunit z hz U (unit_shift_valid hu) ξ _
      b (mul_nonneg ha (decay_pos z (T-(t+1))).le) hb
    rw [mul_assoc a, decay_mul hle] at hx
    refine le_trans (lower_uInt.mono ?_) hx
    intro y
    specialize ih y _ (hn y) (a*w y) (fun x => b x * U.dens (vz z) (bit (ξ x)) y)
      (mul_nonneg ha (hw y)) (fun x => mul_nonneg (hb x) (unit_dens_nonneg z U _ y))
    rw [mul_right_comm a (w y) (decay z (T-(t+1)))] at ih
    simp only [he]
    simpa only [mul_assoc] using ih

end SqueezeSense.WeightedParity

namespace SqueezeSense
namespace WeightedParity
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

end WeightedParity

open WeightedParity in
theorem parity_budget (h30 : L30) (h36 : L36) (T : ℕ) (hT : 1 ≤ T) (z : ℝ) (hz : 1 ≤ z) :
    BlockBudget z (parityLaw T) (Real.exp (-(Real.exp (-3 * z ^ 2))*T/90)) := by
  intro B hB a b ha hb
  let A := a.toReal * (2 * (nonzeroStrs T).card : ℝ)
  let β := fun i => (b i).toReal
  have hA : 0 ≤ A := by unfold A; positivity
  have hβ : ∀ x, 0 ≤ post β x := post_nonneg β (fun _ => ENNReal.toReal_nonneg)
  have hAe : ENNReal.ofReal A = a * (2 * (nonzeroStrs T).card) := by
    unfold A
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal ha,
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
  have H := product_budget h36 weighted_unit z hz T 0 B hB A _ hA hβ
  refine le_trans ?_ (H.trans ?_)
  · apply lower_tInt.mono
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

-- Direct38
section
namespace SqueezeSense

theorem direct38 (h27 : L27) (h30 : L30) (h36 : L36) : L38 := by
  intro T hT z hz n F hF hsucc
  have h := block_solves h27 hT z hz (parityLaw T)
    (Real.exp (-(Real.exp (-3 * z ^ 2)) * T / 90)) (Real.exp_pos _)
    (parity_budget h30 h36 T hT z hz) n F hF hsucc
  rw [neg_mul, neg_div, Real.exp_neg] at h
  convert h using 1
  field_simp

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


open MeasureTheory ProbabilityTheory SqueezeSense

theorem solution (T : ℕ) (hT : 1 ≤ T) (z : ℝ) (hz : 1 ≤ z) (n : ℕ)
    (F : FTree T ((Fin T → Bool) → Bool)) (hF : F.Valid ((n * T : ℕ) : ℝ) n 0)
    (hsucc : (2 / 3 : ENNReal) ≤ succ26 (vz z) F (parityLaw T)) :
    (1 / 3) * Real.exp (Real.exp (-3 * z ^ 2) * T / 90) ≤ n := by
  exact (direct38 (l27_direct) (parity_leaf) (parity_rates coin_total (of_unit_mixture_parity) (parity_factor (parity_tail (parity_l2)) (parity_uniform)))) T hT z hz n F hF hsucc
