-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Advance50.P29.typicalOperationBounds
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-18T15:49:42.695739+00:00
-- url     : https://prove2.me/submissions/64c8edf8-bc28-4520-9a7c-e28093d1a58e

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

theorem solution [Nonempty I] [Nonempty J] [Nonempty L]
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

end
