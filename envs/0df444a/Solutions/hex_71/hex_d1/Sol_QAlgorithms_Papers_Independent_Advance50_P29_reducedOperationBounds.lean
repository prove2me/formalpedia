-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Advance50.P29.reducedOperationBounds
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-18T16:38:13.167104+00:00
-- url     : https://prove2.me/submissions/d27c9575-5dec-466d-a2ec-2e6c68a9dcbc

import Definitions.hex_68.hex_41.Def_QAlgorithms_Papers_Independent_Advance50_P29
noncomputable section

open QAlgorithms
open QAlgorithms.Papers.Independent.Advance50.P29

open QAlgorithms MeasureTheory Filter

open QAlgorithms.Papers.Independent.Information100.P22
  (densityPurification coherentInformation singleUseInformation mixed)

open QAlgorithms.Papers.Independent.Information100.P27 (shannon)

open QAlgorithms.Papers.Independent.Dependency50.P48 (wordProbability)

open QAlgorithms.Papers.Independent.Bridge50.P43 (tensorDensity)

open scoped Matrix ComplexConjugate ComplexOrder Topology

attribute [local instance] Classical.propDecidable

variable {I J E L : Type} [Fintype I] [DecidableEq I]

variable [Fintype J] [DecidableEq J] [Fintype E] [DecidableEq E]

variable [Fintype L] [DecidableEq L]


theorem local70d7 [Nonempty L] (P : L → ℝ)
    (hP : ∀ i, 0 ≤ P i) (hsum : ∑ i, P i = 1)
    (epsilon : ℝ) (he : 0 < epsilon) (n : ℕ) (hn : 0 < n) :
    ((weakTypicalWords P epsilon n).card : ℝ) <
      (2 : ℝ) ^ ((n : ℝ) * (shannon P + epsilon)) := by
  let H := shannon P
  have hx : ∃ x, (2:ℝ) ^ (-(H + epsilon)) < P x := by
    by_contra! h
    have hle : ∑ i, P i * Real.logb 2 (P i) ≤ ∑ i, P i * (-(H + epsilon)) := by
      apply Finset.sum_le_sum
      intro i _
      rcases (hP i).eq_or_lt with hi|hi
      · simp [← hi]
      exact mul_le_mul_of_nonneg_left
        ((Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ) < 2) hi).2 (h i)) hi.le
    rw [← Finset.sum_mul,hsum,one_mul] at hle
    unfold H shannon at hle
    linarith
  obtain ⟨x,hx⟩ := hx
  let a := (2:ℝ) ^ (-(n:ℝ) * (H + epsilon))
  let T := weakTypicalWords P epsilon n
  have hp (w : Fin n → L) : 0 ≤ wordProbability P w :=
    Finset.prod_nonneg (fun i _ => hP (w i))
  have hstrict : a < wordProbability P (fun _ : Fin n => x) := by
    unfold a wordProbability
    rw [show -(n:ℝ)*(H+epsilon) = -(H+epsilon)*(n:ℝ) by ring,
      Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2), Finset.prod_const,
      Finset.card_univ,Fintype.card_fin]
    exact pow_lt_pow_left₀ hx (by positivity) hn.ne'
  have ht : (∑ w : Fin n → L, if w ∈ T then a else 0) <
      ∑ w : Fin n → L, wordProbability P w := by
    apply Finset.sum_lt_sum
    · intro w _
      split
      · rename_i hw
        exact (Finset.mem_filter.mp hw).2.1
      · exact hp w
    · refine ⟨fun _ => x,Finset.mem_univ _,?_⟩
      split
      · exact hstrict
      · exact lt_trans (by unfold a; positivity) hstrict
  have norm : (∑ w : Fin n → L, wordProbability P w) = 1 := by
    simpa [hsum,wordProbability] using
      (Fintype.prod_sum (κ := fun _ : Fin n => L) (fun _ i => P i)).symm
  rw [norm,← Finset.sum_filter,show Finset.univ.filter (fun w => w ∈ T) = T by ext; simp,
    Finset.sum_const,nsmul_eq_mul] at ht
  unfold a at ht
  rw [neg_mul,Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),← div_eq_mul_inv] at ht
  have hz := (div_lt_iff₀ (by positivity : 0 < (2:ℝ) ^ ((n:ℝ)*(H+epsilon)))).mp ht
  rwa [one_mul] at hz

namespace TypicalTail

def mgf (P D : L → ℝ) (t : ℝ) := ∑ i, P i * Real.exp (t * D i)

theorem tilt (P D : L → ℝ) (hn : ∑ i, P i = 1)
    (h : ∑ i, P i * D i < 0) : ∃ t : ℝ, 0 < t ∧ mgf P D t < 1 := by
  have hd : HasDerivAt (mgf P D) (∑ i, P i * D i) 0 := by
    apply HasDerivAt.fun_sum (A := fun i t => P i * Real.exp (t * D i))
    intro i _
    simpa using (((hasDerivAt_id' (0:ℝ)).mul_const (D i)).exp.const_mul (P i))
  obtain ⟨t,ht,hs⟩ := (eventually_mem_nhdsWithin.and
    (hd.tendsto_slope_zero_right.eventually (gt_mem_nhds h))).exists
  change 0 < t at ht
  change t⁻¹ * (mgf P D (0 + t) - mgf P D 0) < 0 at hs
  rw [zero_add,show mgf P D 0 = 1 by simp [mgf,hn]] at hs
  exact ⟨t,ht,sub_neg.mp (lt_of_not_ge fun hh =>
    (not_lt_of_ge (mul_nonneg (inv_nonneg.mpr ht.le) hh)) hs)⟩

def term (P D : L → ℝ) (t : ℝ) {n : ℕ} (w : Fin n → L) :=
  wordProbability P w * Real.exp (t * ∑ j, D (w j))

theorem total (P D : L → ℝ) (t : ℝ) (n : ℕ) :
    (∑ w : Fin n → L, term P D t w) = mgf P D t ^ n := by
  have h := (Fintype.prod_sum (κ := fun _ : Fin n => L)
    (fun _ i => P i * Real.exp (t * D i))).symm
  simpa only [term,wordProbability,Finset.mul_sum,Real.exp_sum,mgf,Finset.prod_mul_distrib,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin] using h

end TypicalTail

open TypicalTail

theorem local6bf1 [Nonempty L] (P : L → ℝ)
    (hP : ∀ i, 0 ≤ P i) (hsum : ∑ i, P i = 1)
    (epsilon : ℝ) (he : 0 < epsilon) :
    ∃ psi : ℝ, 0 < psi ∧ ∀ n : ℕ, 0 < n →
      1 - 2 * Real.exp (-(n : ℝ) * psi) < weakTypicalMass P epsilon n := by
  let H := shannon P
  let A := fun i => -Real.logb 2 (P i) - (H + epsilon)
  let B := fun i => (H - epsilon) + Real.logb 2 (P i)
  have ha : ∑ i, P i * A i < 0 := by
    simp only [A,mul_sub,mul_neg,Finset.sum_sub_distrib,Finset.sum_neg_distrib,
      ← Finset.sum_mul,hsum,one_mul]
    unfold H shannon
    linarith
  have hb : ∑ i, P i * B i < 0 := by
    simp only [B,mul_add,Finset.sum_add_distrib,← Finset.sum_mul,hsum,one_mul]
    unfold H shannon
    linarith
  obtain ⟨s,hs,hs'⟩ := tilt P A hsum ha
  obtain ⟨t,ht,ht'⟩ := tilt P B hsum hb
  have hn0 (D : L → ℝ) (u : ℝ) : 0 ≤ mgf P D u :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hP i) (Real.exp_pos _).le
  let r := (1 + max (mgf P A s) (mgf P B t)) / 2
  have hr : 0 < r := by
    have := le_trans (hn0 A s) (le_max_left (mgf P A s) (mgf P B t))
    unfold r
    linarith
  have hm := max_lt hs' ht'
  have hmr : max (mgf P A s) (mgf P B t) < r := by unfold r; linarith
  refine ⟨-Real.log r, neg_pos.mpr (Real.log_neg hr (by unfold r; linarith)),?_⟩
  intro n hn
  let T := weakTypicalWords P epsilon n
  have bound (w : Fin n → L) : wordProbability P w ≤
      (if w ∈ T then wordProbability P w else 0) + term P A s w + term P B t w := by
    have hw : 0 ≤ wordProbability P w := Finset.prod_nonneg fun i _ => hP (w i)
    have hterm (D : L → ℝ) (u : ℝ) : 0 ≤ term P D u w :=
      mul_nonneg hw (Real.exp_pos _).le
    have hbig (D : L → ℝ) (u : ℝ) (hu : 0 < u) (hd : 0 < ∑ j, D (w j)) :
        wordProbability P w ≤ term P D u w :=
      le_mul_of_one_le_right hw (Real.one_le_exp_iff.mpr (mul_pos hu hd).le)
    split
    · exact le_trans (le_add_of_nonneg_right (hterm A s)) (le_add_of_nonneg_right (hterm B t))
    rename_i hout
    rw [zero_add]
    rcases hw.eq_or_lt with hz|hp
    · exact hz.ge.trans (add_nonneg (hterm A s) (hterm B t))
    by_cases h1 : 0 < ∑ j, A (w j)
    · exact (hbig A s hs h1).trans (le_add_of_nonneg_right (hterm B t))
    by_cases h2 : 0 < ∑ j, B (w j)
    · exact (hbig B t ht h2).trans (le_add_of_nonneg_left (hterm A s))
    exfalso
    apply hout
    simp only [A,B,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_neg_distrib,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,not_lt] at h1 h2
    have hl : Real.logb 2 (wordProbability P w) = ∑ j, Real.logb 2 (P (w j)) :=
      Real.logb_prod _ _ (Finset.prod_ne_zero_iff.mp hp.ne')
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,?_⟩
    · by_contra! h
      have hlt := Real.logb_lt_logb (by norm_num : (1:ℝ) < 2) hp h
      rw [hl,Real.logb_rpow (by norm_num) (by norm_num)] at hlt
      unfold H at h1
      linarith
    · apply (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ) < 2) hp).mp
      rw [hl]
      unfold H at h2
      linarith
  have hsumw : (∑ w : Fin n → L, wordProbability P w) = 1 := by
    simpa [hsum,wordProbability] using
      (Fintype.prod_sum (κ := fun _ : Fin n => L) (fun _ i => P i)).symm
  have hall := Finset.sum_le_sum (s := Finset.univ) (fun w _ => bound w)
  rw [hsumw,Finset.sum_add_distrib,Finset.sum_add_distrib,total,total,← Finset.sum_filter,
    show Finset.univ.filter (fun w => w ∈ T) = T by ext; simp] at hall
  have ha' := pow_lt_pow_left₀ (max_lt_iff.mp hmr).1 (hn0 A s) hn.ne'
  have hb' := pow_lt_pow_left₀ (max_lt_iff.mp hmr).2 (hn0 B t) hn.ne'
  rw [neg_mul_neg,Real.exp_nat_mul,Real.exp_log hr]
  change 1 - 2 * r ^ n < ∑ w ∈ T, wordProbability P w
  linarith

open Matrix
open scoped ComplexConjugate
namespace Exchange
attribute [local instance] Classical.decEq
variable {K F X : Type*} [Fintype K] [Fintype F] [Fintype X] [DecidableEq K] [DecidableEq F]

def g (z : ℂ) : ℝ := z.re * Real.logb 2 z.re

lemma spectral (M : Matrix K K ℂ) (h : M.IsHermitian) :
    vnEntropy M = -((M.charpoly.roots.map g).sum) := by
  let V : Matrix K K ℂ := h.eigenvectorUnitary
  have hv : Vᴴ * V = 1 := h.eigenvectorUnitary.property.1
  have hh (f : ℝ → ℝ) : cfc f M =
      V * diagonal (fun i => (f (h.eigenvalues i):ℂ)) * Vᴴ := by
    rw [h.cfc_eq,Matrix.IsHermitian.cfc,Unitary.conjStarAlgAut_apply]
    rfl
  rw [vnEntropy,hh,trace_mul_cycle,hv,Matrix.one_mul,trace_diagonal,Complex.re_sum,
    h.roots_charpoly_eq_eigenvalues]
  simp only [Multiset.map_map,Function.comp_def,g,RCLike.ofReal_eq_complex_ofReal,Complex.ofReal_re]
  rfl

lemma gram (M : Matrix K F ℂ) :
    vnEntropy (M * Mᴴ) = vnEntropy (Mᴴ * M) := by
  rw [spectral _ (isHermitian_mul_conjTranspose_self _),
    spectral _ (isHermitian_conjTranspose_mul_self _)]
  have h := charpoly_mul_comm' M Mᴴ
  have r := congrArg Polynomial.roots h
  rw [Polynomial.roots_mul (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero)
      (charpoly_monic _).ne_zero),Polynomial.roots_mul (mul_ne_zero
      (pow_ne_zero _ Polynomial.X_ne_zero) (charpoly_monic _).ne_zero)] at r
  have e := congrArg (fun a : Multiset ℂ => (a.map g).sum) r
  have hz : g 0 = 0 := by simp [g]
  have zeros (n : ℕ) : ((n • ({0} : Multiset ℂ)).map g).sum = 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [succ_nsmul,Multiset.map_add,Multiset.sum_add,ih]; simp [hz]
  simpa [zeros] using e

lemma diagEnt (p : L → ℝ) : vnEntropy (diagonal (fun i => (p i:ℂ))) = shannon p := by
  have h : (diagonal (fun i => (p i:ℂ))).IsHermitian :=
    isHermitian_diagonal_of_self_adjoint _ (by ext; simp [← starRingEnd_apply])
  have ne := (charpoly_monic (diagonal (fun i => (p i:ℂ)))).ne_zero
  rw [charpoly_diagonal] at ne
  rw [spectral _ h,Matrix.charpoly_diagonal,Polynomial.roots_prod _ _ ne]
  simp only [Polynomial.roots_X_sub_C,Multiset.bind_singleton,Multiset.map_map,g,shannon,
    Function.comp_def,Complex.ofReal_re]
  rfl

def factor (I : Type) [Fintype I] : ℂ := (Real.sqrt (Fintype.card I : ℝ)⁻¹ : ℂ)
lemma mixedSqrt (I : Type) [Fintype I] [DecidableEq I] :
    cfc Real.sqrt (mixed I) = factor I • (1 : Matrix I I ℂ) := by
  have alg (r : ℝ) : algebraMap ℝ (Matrix I I ℂ) r = (r:ℂ) • (1 : Matrix I I ℂ) := by
    rw [Algebra.algebraMap_eq_smul_one]
    ext i j
    simp [Complex.real_smul]
  have he : mixed I = algebraMap ℝ (Matrix I I ℂ) (Fintype.card I:ℝ)⁻¹ := by rw [alg]; simp [mixed]
  rw [he,cfc_algebraMap,alg]; rfl

def columns (A : L → Matrix J I ℂ) : Matrix (I × J) L ℂ :=
  Matrix.of fun p k => factor I * A k p.2 p.1

lemma state (A : L → Matrix J I ℂ) :
    idTensorSuperop (R := I) (krausApply A) (pureDensity (densityPurification (mixed I))) =
    columns A * (columns A)ᴴ := by
  ext ⟨a,b⟩ ⟨c,d⟩
  simp only [idTensorSuperop,krausApply,Matrix.of_apply,Matrix.sum_apply,Matrix.mul_apply,
    Matrix.conjTranspose_apply,pureDensity,densityPurification,mixedSqrt,Matrix.smul_apply,
    smul_eq_mul,columns,Matrix.one_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [apply_ite,ite_mul]
  ring

lemma scale (I : Type) [Fintype I] :
    star (factor I) * factor I = (Fintype.card I:ℂ)⁻¹ := by
  simp only [factor,← starRingEnd_apply,Complex.conj_ofReal,← Complex.ofReal_mul,Real.mul_self_sqrt (show 0 ≤ (Fintype.card I : ℝ)⁻¹ by positivity),Complex.ofReal_inv,Complex.ofReal_natCast]

lemma dot (A : L → Matrix J I ℂ) (i j : L) :
    ((columns A)ᴴ * columns A) i j = ((A i)ᴴ * A j).trace * (Fintype.card I:ℂ)⁻¹ := by
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,columns,Matrix.of_apply,
    Fintype.sum_prod_type,Matrix.trace,Matrix.diag_apply,Finset.sum_mul,star_mul]
  rw [← scale]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma pos (X : Matrix J I ℂ) : 0 ≤ (Xᴴ * X).trace := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.conjTranspose_apply]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => star_mul_self_nonneg _

lemma diagonalGram (A : L → Matrix J I ℂ) (ho : ∀ i j, i ≠ j → ((A i)ᴴ * A j).trace = 0) :
    (columns A)ᴴ * columns A = diagonal (fun i => (krausWeight A i:ℂ)) := by
  ext i j
  rw [dot,Matrix.diagonal_apply]
  split_ifs with h
  · subst j
    have he : (((A i)ᴴ*A i).trace.re:ℂ) = ((A i)ᴴ*A i).trace :=
      Complex.ext rfl (Complex.nonneg_iff.mp (pos (A i))).2
    simp [krausWeight,he,div_eq_mul_inv]
  · rw [ho i j h,zero_mul]
end Exchange

theorem localbe03 [Nonempty I] [Nonempty J] [Nonempty L]
    (A : L → Matrix J I ℂ) (hA : IsKrausFamily A) (hm : MinimalKraus A)
    (ho : ∀ i j, i ≠ j → ((A i)ᴴ * A j).trace = 0) :
    (∀ i, 0 ≤ krausWeight A i) ∧ (∑ i, krausWeight A i) = 1 ∧
    shannon (krausWeight A) = exchangeEntropy (krausApply A) (mixed I) := by
  refine ⟨fun i => div_nonneg (Complex.nonneg_iff.mp (Exchange.pos (A i))).1 (by positivity),?_,?_⟩
  · unfold IsKrausFamily at hA
    unfold krausWeight
    rw [← Finset.sum_div,← Complex.re_sum,← Matrix.trace_sum,hA,Matrix.trace_one,Complex.natCast_re]
    exact div_self (by positivity)
  · rw [exchangeEntropy,Exchange.state,Exchange.gram,Exchange.diagonalGram A ho,Exchange.diagEnt]

namespace TypicalMap

lemma productTrace (A : L → Matrix J I ℂ) {n : ℕ} (w : Fin n → L) :
    ((tensorKraus A w)ᴴ * tensorKraus A w).trace =
      ∏ t, ((A (w t))ᴴ * A (w t)).trace := by
  have e (x : Fin n → I) :
      ((tensorKraus A w)ᴴ * tensorKraus A w) x x =
        ∏ t, ((A (w t))ᴴ * A (w t)) (x t) (x t) := by
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,tensorKraus]
    rw [Fintype.prod_sum (κ := fun _ : Fin n => J)
      (fun t y => star (A (w t) y (x t)) * A (w t) y (x t))]
    simp [Finset.prod_mul_distrib]
  simp only [Matrix.trace,Matrix.diag_apply,e]
  exact (Fintype.prod_sum (κ := fun _ : Fin n => I)
    (fun t x => ((A (w t))ᴴ * A (w t)) x x)).symm

lemma prob (A : L → Matrix J I ℂ) {n : ℕ} (w : Fin n → L) :
    (tensorKraus A w * mixed (Fin n → I) * (tensorKraus A w)ᴴ).trace.re =
      wordProbability (krausWeight A) w := by
  have hc (i : L) : (((A i)ᴴ * A i).trace.re:ℂ) = ((A i)ᴴ * A i).trace :=
    Complex.ext rfl (Complex.nonneg_iff.mp (Exchange.pos (A i))).2
  have he : ((wordProbability (krausWeight A) w : ℝ):ℂ) =
      (tensorKraus A w * mixed (Fin n → I) * (tensorKraus A w)ᴴ).trace := by
    rw [Matrix.trace_mul_cycle,mixed,Matrix.mul_smul,Matrix.mul_one,
      Matrix.trace_smul,productTrace]
    simp only [wordProbability,krausWeight,Complex.ofReal_prod,Complex.ofReal_div,hc,
      Complex.ofReal_natCast,Finset.prod_div_distrib,Finset.prod_const,Finset.card_univ,
      Fintype.card_fin,Fintype.card_fun,Nat.cast_pow,smul_eq_mul]
    rw [div_eq_mul_inv]
    simp [mul_comm]
  rw [← he,Complex.ofReal_re]

lemma lengthBound (A : L → Matrix J I ℂ) (epsilon : ℝ) (n : ℕ) :
    operationLength (typicalOperation A epsilon n) ≤
      (weakTypicalWords (krausWeight A) epsilon n).card := by
  let T := weakTypicalWords (krausWeight A) epsilon n
  let e := T.equivFin
  refine Nat.sInf_le (s := {r : ℕ | ∃ B : Fin r → Matrix (Fin n → J) (Fin n → I) ℂ,
    ∀ X, typicalOperation A epsilon n X = krausApply B X})
    ⟨fun i => tensorKraus A (e.symm i).val,fun X => ?_⟩
  unfold typicalOperation krausApply
  rw [e.symm.sum_comp (fun i : T =>
    tensorKraus A i.val * X * (tensorKraus A i.val)ᴴ)]
  simp [T]
  exact (Finset.sum_attach T (fun w => tensorKraus A w * X * (tensorKraus A w)ᴴ)).symm

end TypicalMap

theorem local9ae1 [Nonempty I] [Nonempty J] [Nonempty L]
    (A : L → Matrix J I ℂ) (hA : IsKrausFamily A) (hm : MinimalKraus A)
    (ho : ∀ i j, i ≠ j → ((A i)ᴴ * A j).trace = 0)
    (epsilon : ℝ) (he : 0 < epsilon) :
    ∃ psi : ℝ, 0 < psi ∧ ∀ n : ℕ, 0 < n →
      (operationLength (typicalOperation A epsilon n) : ℝ) ≤
        (2 : ℝ) ^ ((n : ℝ) * (exchangeEntropy (krausApply A) (mixed I) + epsilon)) ∧
      1 - 2 * Real.exp (-(n : ℝ) * psi) ≤
        (typicalOperation A epsilon n (mixed (Fin n → I))).trace.re := by
  obtain ⟨hp,hs,hx⟩ := localbe03 A hA hm ho
  obtain ⟨psi,hpsi,hb⟩ := local6bf1 (krausWeight A) hp hs epsilon he
  refine ⟨psi,hpsi,fun n hn => ⟨?_,?_⟩⟩
  · rw [← hx]
    exact le_trans (Nat.cast_le.mpr (TypicalMap.lengthBound A epsilon n))
      (local70d7 (krausWeight A) hp hs epsilon he n hn).le
  · rw [typicalOperation,Matrix.trace_sum,Complex.re_sum]
    simp only [TypicalMap.prob]
    exact (hb n hn).le

open Matrix Finset
namespace SpectralWords
abbrev Mat (X : Type) := Matrix X X ℂ
variable {Y : Mat I}
def tensorPower (n : ℕ) (M : Mat I) := tensorDensity M n
lemma tensorMul (n : ℕ) (A B : Mat I) :
    tensorPower n (A * B) = tensorPower n A * tensorPower n B := by
  ext i j
  simp only [tensorPower,tensorDensity, Matrix.mul_apply]
  rw [Fintype.prod_sum (fun l k => A (i l) k * B k (j l))]
  simp [prod_mul_distrib]

lemma tensorDiag (n : ℕ) (p : I → ℝ) :
    tensorPower n (diagonal fun i => (p i:ℂ)) =
      diagonal (fun w : Fin n → I => (wordProbability p w:ℂ)) := by
  ext i j
  simp only [tensorPower,tensorDensity,diagonal_apply,prod_ite_zero, mem_univ,forall_true_left,
    wordProbability,Complex.ofReal_prod,funext_iff]

lemma tensorOne (n : ℕ) :
    tensorPower n (1 : Mat I) = 1 := by
  ext i j
  simp only [tensorPower,tensorDensity,Matrix.one_apply,prod_ite_zero, mem_univ,forall_true_left,prod_const_one,funext_iff]

lemma tensorStar (n : ℕ) (A : Mat I) :
    tensorPower n Aᴴ = (tensorPower n A)ᴴ := by
  ext i j
  simp [tensorPower,tensorDensity,conjTranspose_apply]

lemma trOne (hY : IsDensityMatrix Y) : ∑ i, hY.1.isHermitian.eigenvalues i = 1 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_one]
  have e := hY.2
  rw [hY.1.isHermitian.trace_eq_sum_eigenvalues] at e
  exact e

lemma tensorState (hY : IsDensityMatrix Y) (n : ℕ) :
    ∃ h : (tensorPower n Y).IsHermitian, ∀ g : ℝ → ℝ,
      ∑ i, g ((h.eigenvalues i)) = ∑ w : Fin n → I, g (wordProbability hY.1.isHermitian.eigenvalues w) := by
  let p := hY.1.isHermitian.eigenvalues
  let V : Mat I := hY.1.isHermitian.eigenvectorUnitary
  let U := tensorPower n V
  let D := diagonal (fun w : Fin n → I => (wordProbability p w:ℂ))
  have hv : Vᴴ * V = 1 := hY.1.isHermitian.eigenvectorUnitary.property.1
  have hu : Uᴴ * U = 1 := by unfold U; rw [← tensorStar,← tensorMul,hv,tensorOne]
  have sp : Y = V * diagonal (fun i => (p i:ℂ)) * Vᴴ := by
    have hs := hY.1.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    exact hs
  have eq : tensorPower n Y = U * D * Uᴴ := by
    calc
      _ = tensorPower n (V * diagonal (fun i => (p i:ℂ)) * Vᴴ) := congrArg (tensorPower n) sp
      _ = _ := by rw [tensorMul,tensorMul,tensorDiag,tensorStar]
  have hd : D.PosSemidef := PosSemidef.diagonal (fun w => Complex.zero_le_real.mpr
    (prod_nonneg fun i _ => hY.1.eigenvalues_nonneg _))
  have ht : (tensorPower n Y).IsHermitian := by
    rw [eq]
    exact (hd.mul_mul_conjTranspose_same _).isHermitian
  refine ⟨ht,?_⟩
  intro g
  have hc : (tensorPower n Y).charpoly = D.charpoly := by
    rw [eq,charpoly_mul_comm,← Matrix.mul_assoc,hu,Matrix.one_mul]
  have hr := ht.roots_charpoly_eq_eigenvalues
  rw [hc] at hr
  have hd' : D.charpoly.roots = Multiset.map
      (fun w : Fin n → I => (wordProbability p w:ℂ)) Finset.univ.val := by
    unfold D
    rw [charpoly_diagonal, Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have e := congrArg (fun m : Multiset ℂ => (m.map fun c => g c.re).sum) (hr.symm.trans hd')
  simp only [Multiset.map_map,Function.comp_def,RCLike.ofReal_eq_complex_ofReal,Complex.ofReal_re] at e
  exact e

lemma entropy (hY : IsDensityMatrix Y) :
    vnEntropy Y = shannon hY.1.isHermitian.eigenvalues := by
  let V : Mat I := hY.1.isHermitian.eigenvectorUnitary
  have hv : Vᴴ * V = 1 := hY.1.isHermitian.eigenvectorUnitary.property.1
  have hh (g : ℝ → ℝ) : cfc g Y =
      V * diagonal (fun i => (g (hY.1.isHermitian.eigenvalues i):ℂ)) * Vᴴ := by
    rw [hY.1.isHermitian.cfc_eq,Matrix.IsHermitian.cfc,Unitary.conjStarAlgAut_apply]
    rfl
  rw [vnEntropy,hh,trace_mul_cycle,hv,Matrix.one_mul,trace_diagonal,Complex.re_sum]
  simp only [Complex.ofReal_re,shannon]

lemma spectral (h : Y.IsHermitian) (g : ℝ → ℝ) :
    (cfc g Y).trace.re = ∑ i, g (h.eigenvalues i) ∧
    (cfc g Y * Y).trace.re = ∑ i, g (h.eigenvalues i) * h.eigenvalues i := by
  let V : Mat I := h.eigenvectorUnitary
  have hv : Vᴴ * V = 1 := h.eigenvectorUnitary.property.1
  have hh : cfc g Y =
      V * diagonal (fun i => (g (h.eigenvalues i):ℂ)) * Vᴴ := by
    rw [h.cfc_eq,Matrix.IsHermitian.cfc,Unitary.conjStarAlgAut_apply]
    rfl
  have hy : Y = V * diagonal (fun i => (h.eigenvalues i:ℂ)) * Vᴴ := by
    refine h.spectral_theorem.trans ?_
    rw [Unitary.conjStarAlgAut_apply]
    rfl
  constructor
  · rw [hh,trace_mul_cycle,hv,Matrix.one_mul,trace_diagonal,Complex.re_sum]
    simp only [Complex.ofReal_re]
  · rw [hh]
    conv => lhs; arg 1; arg 1; arg 2; rw [hy]
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ Vᴴ,hv,Matrix.mul_one,
      Matrix.mul_assoc V,diagonal_mul_diagonal,trace_mul_cycle,hv,Matrix.one_mul,
      trace_diagonal,Complex.re_sum]
    simp

end SpectralWords
open SpectralWords

theorem local990f [Nonempty I] (rho : Matrix I I ℂ)
    (hrho : IsDensityMatrix rho) (epsilon : ℝ) (he : 0 < epsilon) :
    ∃ psi : ℝ, 0 < psi ∧ ∀ n : ℕ, 0 < n →
      1 - 2 * Real.exp (-(n : ℝ) * psi) <
        (weakTypicalProjector rho epsilon n * tensorDensity rho n).trace.re := by
  let P := hrho.1.isHermitian.eigenvalues
  obtain ⟨psi,hpsi,hm⟩ := local6bf1 P hrho.1.eigenvalues_nonneg (trOne hrho) epsilon he
  refine ⟨psi,hpsi,fun n hn => ?_⟩
  obtain ⟨h,hh⟩ := tensorState hrho n
  rw [weakTypicalProjector,entropy hrho]
  unfold tensorPower at h hh
  rw [(spectral h _).2,hh (fun x => (if
    (2:ℝ)^(-(n:ℝ)*(shannon P + epsilon)) ≤ x ∧ x ≤ (2:ℝ)^(-(n:ℝ)*(shannon P - epsilon))
    then 1 else 0) * x)]
  simpa only [weakTypicalMass,weakTypicalWords,Finset.sum_filter,ite_mul,one_mul,zero_mul] using hm n hn

namespace Reduced
open Matrix
set_option maxHeartbeats 1000000
lemma posTrace {A B : Mat I} (a : A.PosSemidef) (b : B.PosSemidef) :
    0 ≤ (A * B).trace.re := by
  let U : Mat I := a.isHermitian.eigenvectorUnitary
  let d := a.isHermitian.eigenvalues
  have eq : A = U * diagonal (fun i => (d i:ℂ)) * Uᴴ := by
    refine a.isHermitian.spectral_theorem.trans ?_
    rw [Unitary.conjStarAlgAut_apply]
    rfl
  rw [eq, Matrix.mul_assoc _ Uᴴ B, trace_mul_cycle, Matrix.mul_assoc Uᴴ,
    ← Matrix.mul_assoc Uᴴ B]
  have p := b.conjTranspose_mul_mul_same U
  rw [Matrix.trace,Complex.re_sum]
  apply Finset.sum_nonneg
  intro i _
  rw [diag_apply,mul_diagonal]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  exact mul_nonneg (Complex.nonneg_iff.mp (show 0 ≤ (Uᴴ * B * U) i i from p.diag_nonneg)).1 (a.eigenvalues_nonneg i)

lemma window {S : Mat I} (h : S.IsHermitian) (a b : ℝ) (hb : 0 ≤ b) :
    let P := cfc (fun x : ℝ => if a ≤ x ∧ x ≤ b then 1 else 0) S
    Pᴴ = P ∧ P * P = P ∧ ((b:ℂ) • (1:Mat I) - P * S * P).PosSemidef := by
  let U : Mat I := h.eigenvectorUnitary
  let d := h.eigenvalues
  let e := fun i => if a ≤ d i ∧ d i ≤ b then (1:ℂ) else 0
  have hu : Uᴴ * U = 1 := h.eigenvectorUnitary.property.1
  have hu' : U * Uᴴ = 1 := h.eigenvectorUnitary.property.2
  have hs : S = U * diagonal (fun i => (d i:ℂ)) * Uᴴ := by
    refine h.spectral_theorem.trans ?_
    rw [Unitary.conjStarAlgAut_apply]
    rfl
  have hp : cfc (fun x : ℝ => if a ≤ x ∧ x ≤ b then 1 else 0) S =
      U * diagonal e * Uᴴ := by
    rw [h.cfc_eq,Matrix.IsHermitian.cfc,Unitary.conjStarAlgAut_apply]
    simp only [Function.comp_def,apply_ite,Complex.ofReal_one,Complex.ofReal_zero,RCLike.ofReal_eq_complex_ofReal]
    rfl
  have mul (x y : I → ℂ) :
      U * diagonal x * Uᴴ * (U * diagonal y * Uᴴ) =
      U * diagonal (fun i => x i * y i) * Uᴴ := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ Uᴴ,hu,Matrix.mul_one,
      Matrix.mul_assoc U,diagonal_mul_diagonal]
  dsimp only
  rw [hp]
  refine ⟨?_,?_,?_⟩
  · rw [conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_mul,
      ← Matrix.mul_assoc]
    have he : (diagonal e)ᴴ = diagonal e := by
      ext i j
      by_cases hij : i = j
      · subst j; simp [e,apply_ite]
      · simp [conjTranspose_apply,diagonal_apply,hij,Ne.symm hij]
    rw [he]
  · rw [mul,show (fun i => e i * e i) = e by funext i; unfold e; split <;> simp]
  · rw [hs,mul,mul]
    have hd : (diagonal (fun i : I => (b:ℂ)) -
        diagonal (fun i => e i * (d i:ℂ) * e i)).PosSemidef := by
      rw [diagonal_sub]
      apply PosSemidef.diagonal
      intro i
      change 0 ≤ (b:ℂ) - e i * (d i:ℂ) * e i
      unfold e
      split
      · rename_i hi
        simpa [Complex.ofReal_sub] using Complex.zero_le_real.mpr (sub_nonneg.mpr hi.2)
      · simpa using Complex.zero_le_real.mpr hb
    have hh := hd.mul_mul_conjTranspose_same U
    have eq : diagonal (fun _ : I => (b:ℂ)) = (b:ℂ) • (1 : Mat I) := by
      ext i j
      simp [diagonal_apply,Matrix.one_apply,mul_ite]
    rw [eq,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,hu'] at hh
    exact hh

lemma compress {S T P : Mat I} (hS : S.trace = 1) (hT : T.PosSemidef)
    (hD : (S - T).PosSemidef) (hp : Pᴴ = P) (h2 : P * P = P)
    (b : ℝ) (hb : 0 ≤ b) (hw : ((b:ℂ) • (1:Mat I) - P * S * P).PosSemidef) :
    (P*S).trace.re - 1 + T.trace.re ≤ (P*T*P).trace.re ∧
    frobeniusSq (P*T*P) ≤ b := by
  have ht (X : Mat I) (hx : X.PosSemidef) :
      0 ≤ (P*X).trace.re ∧ (P*X).trace.re ≤ X.trace.re := by
    have p := posSemidef_conjTranspose_mul_self P
    rw [hp,h2] at p
    refine ⟨posTrace p hx,?_⟩
    have q := posSemidef_conjTranspose_mul_self (1-P)
    rw [conjTranspose_sub,conjTranspose_one,hp,Matrix.sub_mul,Matrix.one_mul,
      Matrix.mul_sub,Matrix.mul_one,h2,sub_self,sub_zero] at q
    have z := posTrace q hx
    rw [Matrix.sub_mul,Matrix.one_mul,trace_sub,Complex.sub_re] at z
    exact sub_nonneg.mp z
  have he : (P*T*P).trace = (P*T).trace := by rw [trace_mul_cycle,h2]
  have hd := (ht _ hD).2
  rw [Matrix.mul_sub,trace_sub,trace_sub,hS,Complex.sub_re,Complex.sub_re,Complex.one_re] at hd
  refine ⟨by rw [he]; linarith,?_⟩
  let R := P*T*P
  have r : R.PosSemidef := by simpa only [hp] using hT.mul_mul_conjTranspose_same P
  have w := hw.add (hD.mul_mul_conjTranspose_same P)
  rw [hp,Matrix.mul_sub,Matrix.sub_mul,sub_add_sub_cancel] at w
  have z := posTrace w r
  rw [Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,trace_sub,trace_smul,smul_eq_mul,
    Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at z
  have hu : R.trace.re ≤ 1 := by
    have q := (Complex.nonneg_iff.mp hD.trace_nonneg).1
    rw [trace_sub,hS,Complex.sub_re,Complex.one_re] at q
    unfold R
    rw [he]
    exact (ht _ hT).2.trans (sub_nonneg.mp q)
  have hf : frobeniusSq R = (R*Rᴴ).trace.re := by
    simp only [frobeniusSq,Matrix.trace,diag_apply,Matrix.mul_apply,conjTranspose_apply,
      Complex.re_sum,← starRingEnd_apply,Complex.mul_conj,Complex.ofReal_re]
  change frobeniusSq R ≤ b
  rw [hf,r.isHermitian.eq]
  exact (sub_nonneg.mp z).trans (mul_le_of_le_one_right hb hu)


lemma mix (I : Type) [DecidableEq I] [Fintype I] : (mixed I).PosSemidef := by
  have h := posSemidef_self_mul_conjTranspose (1 : Mat I)
  rw [conjTranspose_one,Matrix.one_mul] at h
  have hz : 0 ≤ (Fintype.card I : ℝ)⁻¹ := by positivity
  exact h.smul (by simpa using Complex.zero_le_real.mpr hz : (0:ℂ) ≤ (Fintype.card I:ℂ)⁻¹)

lemma output [Nonempty I] (A : L → Matrix J I ℂ) (ha : IsKrausFamily A) :
    IsDensityMatrix (krausApply A (mixed I)) := by
  unfold krausApply
  refine ⟨posSemidef_sum _ fun i _ => (mix I).mul_mul_conjTranspose_same _,?_⟩
  rw [trace_sum]
  simp only [trace_mul_cycle (A _) (mixed I)]
  rw [← trace_sum,← Matrix.sum_mul,show ∑ i, (A i)ᴴ * A i = 1 from ha,
    Matrix.one_mul,mixed,trace_smul,trace_one,smul_eq_mul,inv_mul_cancel₀ (by positivity)]

lemma tensorTr (S : Mat J) (hs : S.trace = 1) (n : ℕ) : (tensorDensity S n).trace = 1 := by
  simp only [Matrix.trace,diag_apply,tensorDensity] at hs ⊢
  rw [← Fintype.prod_sum (κ := fun _ : Fin n => J) (fun _ j => S j j)]
  simp [hs]

lemma tensorOut (A : L → Matrix J I ℂ) (n : ℕ) :
    tensorDensity (krausApply A (mixed I)) n =
    ∑ w : Fin n → L, tensorKraus A w * mixed (Fin n → I) * (tensorKraus A w)ᴴ := by
  have single (w : Fin n → L) (x y : Fin n → J) :
      (tensorKraus A w * mixed (Fin n → I) * (tensorKraus A w)ᴴ) x y =
      ∏ t, (A (w t) * mixed I * (A (w t))ᴴ) (x t) (y t) := by
    simp only [mixed,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,Matrix.smul_apply,
      smul_eq_mul,Matrix.mul_apply,conjTranspose_apply,tensorKraus,Fintype.card_fun,
      Fintype.card_fin,Nat.cast_pow,Finset.prod_mul_distrib,Finset.prod_const,
      Finset.card_univ,inv_pow]
    rw [Fintype.prod_sum (κ := fun _ : Fin n => I)
      (fun t j => (Fintype.card I : ℂ)⁻¹ * A (w t) (x t) j * star (A (w t) (y t) j))]
    simp [Finset.prod_mul_distrib,inv_pow]
  ext x y
  simp only [tensorDensity,krausApply,Matrix.sum_apply,single]
  exact Fintype.prod_sum (κ := fun _ : Fin n => L)
    (fun t l => (A l * mixed I * (A l)ᴴ) (x t) (y t))

lemma len (A : L → Matrix J I ℂ) (epsilon : ℝ) (n : ℕ)
    (P : Mat (Fin n → J)) (hp : Pᴴ = P) :
    operationLength (fun X => P * typicalOperation A epsilon n X * P) ≤
      (weakTypicalWords (krausWeight A) epsilon n).card := by
  let T := weakTypicalWords (krausWeight A) epsilon n
  let e := T.equivFin
  refine Nat.sInf_le (s := {r : ℕ | ∃ B : Fin r → Matrix (Fin n → J) (Fin n → I) ℂ,
    ∀ X, P * typicalOperation A epsilon n X * P = krausApply B X})
    ⟨fun i => P * tensorKraus A (e.symm i).val,fun X => ?_⟩
  unfold typicalOperation krausApply
  rw [e.symm.sum_comp (fun i : T =>
    P * tensorKraus A i.val * X * (P * tensorKraus A i.val)ᴴ)]
  simp only [Matrix.mul_sum,Matrix.sum_mul,conjTranspose_mul,hp,Matrix.mul_assoc]
  exact (Finset.sum_attach T (fun w => P * (tensorKraus A w * (X * ((tensorKraus A w)ᴴ * P))))).symm

end Reduced
open Reduced

theorem solution [Nonempty I] [Nonempty J] [Nonempty L]
    (A : L → Matrix J I ℂ) (hA : IsKrausFamily A) (hm : MinimalKraus A)
    (ho : ∀ i j, i ≠ j → ((A i)ᴴ * A j).trace = 0)
    (epsilon : ℝ) (he : 0 < epsilon) :
    ∃ psi : ℝ, 0 < psi ∧ ∀ n : ℕ, 0 < n →
      (operationLength (reducedOperation A epsilon n) : ℝ) ≤
        (2 : ℝ) ^ ((n : ℝ) * (exchangeEntropy (krausApply A) (mixed I) + epsilon)) ∧
      1 - 4 * Real.exp (-(n : ℝ) * psi) ≤
        (reducedOperation A epsilon n (mixed (Fin n → I))).trace.re ∧
      frobeniusSq (reducedOperation A epsilon n (mixed (Fin n → I))) ≤
        (2 : ℝ) ^ (-(n : ℝ) * (vnEntropy (krausApply A (mixed I)) - 3 * epsilon)) := by
  let S := krausApply A (mixed I)
  have hs : IsDensityMatrix S := output A hA
  obtain ⟨u,hu,hU⟩ := local9ae1 A hA hm ho epsilon he
  obtain ⟨v,hv,hV⟩ := local990f S hs epsilon he
  refine ⟨min u v, lt_min hu hv, fun n hn => ?_⟩
  let T := typicalOperation A epsilon n (mixed (Fin n → I))
  let P := weakTypicalProjector S epsilon n
  let b := (2:ℝ)^(-(n:ℝ)*(vnEntropy S - epsilon))
  have hb : 0 ≤ b := by unfold b; positivity
  obtain ⟨h,_⟩ := tensorState hs n
  obtain ⟨hp,h2,hw⟩ := window h ((2:ℝ)^(-(n:ℝ)*(vnEntropy S + epsilon))) b hb
  change Pᴴ = P at hp
  have ht : T.PosSemidef :=
    posSemidef_sum _ fun i _ => (mix _).mul_mul_conjTranspose_same _
  have hd : (tensorDensity S n - T).PosSemidef := by
    unfold S T typicalOperation
    rw [tensorOut,← Finset.sum_sdiff_eq_sub (Finset.subset_univ _)]
    exact posSemidef_sum _ fun i _ => (mix _).mul_mul_conjTranspose_same _
  obtain ⟨hl,hf⟩ := compress (P := P) (tensorTr S hs.2 n) ht hd hp h2 b hb hw
  have hM := (hU n hn).2
  change 1 - 2 * Real.exp (-(n:ℝ) * u) ≤ T.trace.re at hM
  have hN := hV n hn
  change 1 - 2 * Real.exp (-(n:ℝ) * v) < (P * tensorDensity S n).trace.re at hN
  refine ⟨?_,?_,hf.trans ?_⟩
  · obtain ⟨pp,ps,px⟩ := localbe03 A hA hm ho
    rw [← px]
    exact le_trans (Nat.cast_le.mpr (len A epsilon n P hp))
      (local70d7 _ pp ps epsilon he n hn).le
  · have hm' (x : ℝ) (hx : min u v ≤ x) :
        Real.exp (-(n:ℝ) * x) ≤ Real.exp (-(n:ℝ) * min u v) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hx (by simp))
    apply le_trans _ hl
    linarith [hm' u (min_le_left u v),hm' v (min_le_right u v)]
  · apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    apply mul_le_mul_of_nonpos_left _ (by simp)
    unfold S
    linarith

end
