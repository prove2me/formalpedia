-- Prove2me | solution 1 for AgnGaussTomo.lemma_2_7
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-08T20:52:16.032482+00:00
-- url     : https://prove2.me/submissions/da31b564-3d47-4b05-8450-b756f07959a3

import Mathlib
import Definitions.hex_78.hex_dd.Def_BosonicLearn_traceDist
import Definitions.hex_4a.hex_90.Def_AgnGaussTomo_vacuum
import Definitions.hex_5e.hex_05.Def_AgnGaussTomo_psi
import Definitions.hex_a1.hex_37.Def_AgnGaussTomo_opNorm

open QAlgorithms.Papers.Independent.Dependency50.P33 (rankOne traceSize NuclearExpansion)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.RealRegisters (Hilbert)
open AgnGaussTomo
open scoped ENNReal BigOperators

namespace AgnGaussTomo
open scoped BigOperators

private lemma coord_sq (x y : ℝ) :
    ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [pow_two]

/-- The squared Euclidean norm in Bargmann coordinates includes the symmetric
quadratic parameter with weight one half. -/
theorem parameter_norm_sq {n : ℕ} (θ : Pspace n) :
    2 * (∑ i, ‖θ.b i‖ ^ 2) + (∑ i, ∑ j, ‖θ.A i j‖ ^ 2) = 2 * ‖θ‖ ^ 2 := by
  classical
  let w (i j : Fin n) : ℝ := if h : i ≤ j then
    ∑ c : Fin 2, θ (Sum.inr (⟨(i,j), h⟩, c)) ^ 2 else 0
  have hA (i j : Fin n) : ‖θ.A i j‖ ^ 2 = w i j + w j i := by
    have htwo := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    rcases lt_trichotomy i j with h | rfl | h
    · simp [Pspace.A, w, h.le, h.ne, not_le.mpr h,
        coord_sq, Fin.sum_univ_two]
    · simp [Pspace.A, w, mul_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), htwo, coord_sq, Fin.sum_univ_two]
      ring
    · simp [Pspace.A, w, h.le, h.ne', not_le.mpr h,
        coord_sq, Fin.sum_univ_two]
  have hw : ∑ i, ∑ j, w i j =
      ∑ p : {p : Fin n × Fin n // p.1 ≤ p.2}, ∑ c : Fin 2, θ (Sum.inr (p,c)) ^ 2 := by
    rw [← Fintype.sum_prod_type (fun p : Fin n × Fin n => w p.1 p.2)]
    let t : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => p.1 ≤ p.2)
    have ht (p : Fin n × Fin n) : p ∈ t ↔ p.1 ≤ p.2 := by simp [t]
    calc
      _ = ∑ p ∈ t, w p.1 p.2 := (Finset.sum_subset (Finset.subset_univ _) (by
        intro x _ hx
        simp [w, (ht x).not.mp hx])).symm
      _ = ∑ p : {p : Fin n × Fin n // p.1 ≤ p.2}, w p.val.1 p.val.2 :=
        Finset.sum_subtype t ht _
      _ = _ := by apply Finset.sum_congr rfl; intro p _; simp [w, p.property]
  simp_rw [hA, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => w j i), hw, EuclideanSpace.real_norm_sq_eq,
    Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Pspace.b, coord_sq, Fin.sum_univ_two]
  ring

end AgnGaussTomo
namespace NearVacuum
/-- The norm of every finite restriction of a column is at most the trace norm. -/
private theorem column_bound {I K : Type} [Fintype K] (X : Matrix I I ℂ) (j : I) (k : K → I)
    (hk : Function.Injective k) :
    ENNReal.ofReal (Real.sqrt (∑ t, ‖X (k t) j‖^2)) ≤ traceSize X := by
  classical
  apply le_iInf
  intro e
  let a (p : ℕ) : Hilbert I := star (e.right p j) • e.left p
  have ha (p) : ‖a p‖ ≤ ‖e.left p‖ * ‖e.right p‖ := by
    rw [show ‖a p‖ = ‖e.right p j‖ * ‖e.left p‖ by simp [a, norm_smul], mul_comm]
    gcongr
    exact lp.norm_apply_le_norm (by norm_num) _ _
  have hs : Summable (fun p => ‖a p‖) := e.summable.of_nonneg_of_le (fun _ => norm_nonneg _) ha
  have he (i : I) : (∑' p, a p) i = X i j := by
    rw [e.coefficients i j]
    have h := (lp.evalCLM ℂ (fun _ : I => ℂ) 2 i).map_tsum hs.of_norm
    change (∑' p, a p) i = ∑' p, a p i at h
    rw [h]
    apply tsum_congr
    intro p
    change star (e.right p j) * e.left p i = _
    ring
  have hn := (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum ha e.summable)
  apply ENNReal.ofReal_le_ofReal
  apply le_trans _ hn
  rw [Real.sqrt_le_iff]
  refine ⟨norm_nonneg _, ?_⟩
  simp_rw [← he]
  let emb : K ↪ I := ⟨k,hk⟩
  have hp := lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) (∑' p, a p) (Finset.univ.map emb)
  simpa [Finset.sum_map, emb] using hp

open MvPolynomial

private noncomputable def poly {n : ℕ} (θ : Pspace n) : MvPolynomial (Fin n) ℂ :=
  ∑ i, C (θ.b i) * X i + C (1/2 : ℂ) * ∑ i, ∑ j, C (θ.A i j) * X i * X j

private lemma asym {n : ℕ} (θ : Pspace n) (i j : Fin n) : θ.A i j = θ.A j i := by
  simp [Pspace.A, min_comm i j, max_comm i j, eq_comm (a := i) (b := j)]

private noncomputable def kidx {n : ℕ} (i : Fin n) : Fin n →₀ ℕ := Finsupp.single i 1

private lemma pdX {n : ℕ} (i j : Fin n) :
    pderiv i (X j : MvPolynomial (Fin n) ℂ) = if j = i then 1 else 0 := by
  by_cases h : j = i <;> simp [h]

private lemma pdpoly {n : ℕ} (θ : Pspace n) (i : Fin n) :
    pderiv i (poly θ) = C (θ.b i) + ∑ j, C (θ.A i j) * X j := by
  classical
  simp only [poly, map_add, map_sum, pderiv_mul, pderiv_C, pdX, mul_ite, ite_mul,
    mul_one, zero_mul, mul_zero, zero_add, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', if_true, Finset.mem_univ]
  simp_rw [fun j => asym θ j i]
  have hhalf : (C (1/2 : ℂ) : MvPolynomial (Fin n) ℂ) + C (1/2 : ℂ) = 1 := by
    rw [← map_add]
    norm_num
  linear_combination (∑ j, C (θ.A i j) * X j) * hhalf

private lemma jet0 {n : ℕ} (θ : Pspace n) : constantCoeff (poly θ) = 0 := by
  simp [poly]
private lemma jet1 {n : ℕ} (θ : Pspace n) (i : Fin n) :
    constantCoeff (pderiv i (poly θ)) = θ.b i := by simp [pdpoly]

private lemma jet2 {n : ℕ} (θ : Pspace n) (i j : Fin n) :
    constantCoeff (pderiv j (pderiv i (poly θ))) = θ.A i j := by
  simp only [pdpoly, map_add, pderiv_C, map_sum, pderiv_C_mul, pdX, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, zero_add, constantCoeff_C]

private lemma c1 {n : ℕ} (p : MvPolynomial (Fin n) ℂ) (i : Fin n) :
    coeff (kidx i) p = constantCoeff (pderiv i p) := by
  change _ = coeff 0 _
  simp [coeff_pderiv, kidx]

private lemma c2 {n : ℕ} (p : MvPolynomial (Fin n) ℂ) (i j : Fin n) :
    coeff (kidx i + kidx j) p * ((kidx i j : ℂ)+1) =
      constantCoeff (pderiv i (pderiv j p)) := by
  change _ = coeff 0 _
  simp [coeff_pderiv, kidx]

private lemma photon_sum_single {n : ℕ} (i : Fin n) : ∑ j, kidx i j = 1 := by
  simp [kidx, Finsupp.single_apply]

private lemma photon_sum_pair {n : ℕ} (i j : Fin n) :
    ∑ l, (kidx i + kidx j) l = 2 := by
  simp [Finsupp.add_apply, Finset.sum_add_distrib, photon_sum_single]

private lemma Phi_zero {n : ℕ} (θ : Pspace n) : Phi θ 0 = 1 := by
  have he : Finsupp.equivFunOnFinite.symm (0 : Fin n → ℕ) = 0 := by ext j; rfl
  simp [Phi, he]

private lemma Phi_one {n : ℕ} (θ : Pspace n) (i : Fin n) : Phi θ (kidx i) = θ.b i := by
  have hf (j : Fin n) : ((kidx i j).factorial : ℝ) = 1 := by
    by_cases h : i=j <;> simp [kidx,h]
  simp only [Phi, hf, Finset.prod_const_one, Real.sqrt_one, Complex.ofReal_one, one_mul,
    photon_sum_single, Finsupp.equivFunOnFinite_symm_coe]
  change (∑ k ∈ Finset.range (1+1), _ * coeff _ (poly θ ^ k)) = _
  simp [Finset.sum_range_succ, c1, jet1]

private lemma Phi_two_control {n : ℕ} (θ : Pspace n) (i j : Fin n) :
    ‖θ.A i j + θ.b i * θ.b j‖ ≤ 2 * ‖Phi θ (⇑(kidx i + kidx j))‖ := by
  let w := (kidx i + kidx j)
  let t := coeff w (poly θ) + (1/2 : ℂ)*coeff w ((poly θ)^2)
  let s := Real.sqrt (∏ l, (((w l).factorial : ℕ) : ℝ))
  have hs : 1 ≤ s := by
    apply Real.one_le_sqrt.mpr
    apply Finset.one_le_prod
    intro l _
    exact_mod_cast Nat.factorial_pos (w l)
  have hphi : Phi θ (⇑(kidx i + kidx j)) = (s : ℂ) * t := by
    unfold Phi
    rw [photon_sum_pair, Finsupp.equivFunOnFinite_symm_coe]
    change _ * (∑ k ∈ Finset.range (2+1), _ * coeff _ (poly θ ^ k)) = _
    congr 1
    have hz : kidx i + kidx j ≠ 0 := by
      intro he
      have hc := photon_sum_pair i j
      rw [he] at hc
      simp at hc
    simp [t,w,Finset.sum_range_succ, Nat.factorial, coeff_one, Ne.symm hz]
  have ht : t * ((kidx i j : ℂ)+1) = θ.A i j + θ.b i * θ.b j := by
    dsimp [t, w]
    rw [add_mul, mul_assoc, c2, c2]
    simp only [pow_two, pderiv_mul, map_add, map_mul, jet0, jet1, jet2]
    rw [asym θ j i]
    ring
  have hn : ‖((kidx i j : ℂ)+1)‖ ≤ 2 := by
    by_cases h : i=j <;> simp [kidx,h]
    norm_num
  rw [← ht, norm_mul, hphi, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  nlinarith [norm_nonneg t, mul_nonneg (norm_nonneg t) (sub_nonneg.mpr hn),
    mul_nonneg (norm_nonneg t) (sub_nonneg.mpr hs)]

private abbrev PairIdx (n : ℕ) := {p : Fin n × Fin n // p.1 ≤ p.2}

private noncomputable def singles {n : ℕ} (i : Fin n) : Fin n → ℕ := kidx i

private noncomputable def pairs {n : ℕ} (p : PairIdx n) : Fin n → ℕ :=
  ⇑(kidx p.val.1 + kidx p.val.2)

private lemma singles_injective {n : ℕ} : Function.Injective (@singles n) := by
  intro i j h
  by_contra he
  have h' := congrFun h i
  simp [singles,kidx,he] at h'

private lemma pairs_injective {n : ℕ} : Function.Injective (@pairs n) := by
  rintro ⟨⟨i,j⟩,hij⟩ ⟨⟨k,l⟩,hkl⟩ h
  change i ≤ j at hij
  change k ≤ l at hkl
  have memleft : i=k ∨ i=l := by
    by_contra! he
    have h' := congrFun h i
    simp [pairs,kidx,Finsupp.single_apply,he.1,he.2] at h'
  have memright : k=i ∨ k=j := by
    by_contra! he
    have h' := congrFun h k
    simp [pairs,kidx,Finsupp.single_apply,he.1,he.2] at h'
    omega
  have hik : i=k := by rcases memleft with h|h <;> rcases memright with h'|h' <;> omega
  subst k
  have hjl : j=l := by
    by_contra hne
    have h' := congrFun h j
    simp [pairs,kidx,Finsupp.single_apply,hne] at h'
  subst l
  rfl

private lemma twice_upper {n : ℕ} (M : Fin n → Fin n → ℝ) (hn : ∀ i j, 0 ≤ M i j)
    (hs : ∀ i j, M i j = M j i) :
    ∑ i, ∑ j, M i j ≤ 2 * ∑ p : PairIdx n, M p.val.1 p.val.2 := by
  classical
  let w (i j : Fin n) := if i ≤ j then M i j else 0
  have hw : ∑ i, ∑ j, w i j = ∑ p : PairIdx n, M p.val.1 p.val.2 := by
    rw [← Fintype.sum_prod_type (fun p : Fin n × Fin n => w p.1 p.2)]
    let t : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => p.1 ≤ p.2)
    have ht (p : Fin n × Fin n) : p ∈ t ↔ p.1 ≤ p.2 := by simp [t]
    calc
      _ = ∑ p ∈ t, w p.1 p.2 := (Finset.sum_subset (Finset.subset_univ _) (by
        intro x _ hx
        simp [w, (ht x).not.mp hx])).symm
      _ = ∑ p : PairIdx n, w p.val.1 p.val.2 := Finset.sum_subtype t ht _
      _ = _ := by apply Finset.sum_congr rfl; intro p _; simp [w, p.property]
  calc
    _ ≤ ∑ i, ∑ j, (w i j + w j i) := by
      gcongr with i j
      rcases lt_trichotomy i j with h | rfl | h
      · simp [w, h.le, not_le.mpr h]
      · simpa [w] using hn i i
      · simp [w, h.le, not_le.mpr h, hs i j]
    _ = _ := by
      simp_rw [Finset.sum_add_distrib]
      rw [Finset.sum_comm (f := fun i j => w j i), hw]
      ring

private lemma psi_proportional {n : ℕ} (θ : Pspace n) (u : Occupation (Fin n)) :
    psi θ u = Phi θ u * psi θ 0 := by
  unfold psi
  dsimp only
  split <;> simp [Phi_zero, mul_comm]

private noncomputable def vacuumDiff {n : ℕ} (θ : Pspace n) : Matrix (Occupation (Fin n)) (Occupation (Fin n)) ℂ :=
  rankOne (psi θ) - vacuum n

private noncomputable def weight {n : ℕ} (θ : Pspace n) := ‖psi θ 0‖ ^ 2

private lemma vacuumDiff_col {n : ℕ} (θ : Pspace n) (u : Occupation (Fin n)) :
    vacuumDiff θ u 0 = Phi θ u * (weight θ : ℂ) - (if u = 0 then 1 else 0) := by
  simp only [vacuumDiff, Matrix.sub_apply, rankOne, vacuum, and_true, Complex.star_def, weight]
  nth_rw 1 [psi_proportional θ u]
  rw [mul_assoc, Complex.mul_conj, Complex.sq_norm]

private lemma column_real {I K : Type} [Fintype K] (X Y : Matrix I I ℂ) (j : I) (k : K → I)
    (hk : Function.Injective k) (h : BosonicLearn.traceDist X Y ≠ ∞) :
    Real.sqrt (∑ t, ‖(X-Y) (k t) j‖^2) ≤ 2 * (BosonicLearn.traceDist X Y).toReal := by
  have he : traceSize (X-Y) = BosonicLearn.traceDist X Y * 2 :=
    (ENNReal.div_mul_cancel (by norm_num) (by norm_num)).symm
  have hh := column_bound (X-Y) j k hk
  rw [he] at hh
  have := ENNReal.toReal_mono (ENNReal.mul_ne_top h (by norm_num)) hh
  simpa [ENNReal.toReal_ofReal (Real.sqrt_nonneg _), ENNReal.toReal_mul, mul_comm] using this

private lemma vacuum_lower {n : ℕ} (θ : Pspace n) (d : ℝ)
    (hd : d = (BosonicLearn.traceDist (rankOne (psi θ)) (vacuum n)).toReal)
    (hf : BosonicLearn.traceDist (rankOne (psi θ)) (vacuum n) ≠ ∞) (hsmall : d ≤ 1/4) :
    1/2 ≤ weight θ := by
  have h := column_real (rankOne (psi θ)) (vacuum n) 0 (fun _ : Unit => 0)
    (fun _ _ _ => Subsingleton.elim _ _) hf
  change Real.sqrt (∑ _ : Unit, ‖vacuumDiff θ 0 0‖^2) ≤ _ at h
  simp only [Fintype.sum_unique, vacuumDiff_col, Phi_zero, one_mul, if_true,
    Real.sqrt_sq (norm_nonneg _)] at h
  rw [← hd, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h
  have := neg_le_abs (weight θ - 1)
  linarith

private lemma level_mass {n : ℕ} {K : Type} [Fintype K] (θ : Pspace n) (k : K → Occupation (Fin n))
    (hk : Function.Injective k) (hn : ∀ t, k t ≠ 0) (d : ℝ)
    (hd : d = (BosonicLearn.traceDist (rankOne (psi θ)) (vacuum n)).toReal)
    (hf : BosonicLearn.traceDist (rankOne (psi θ)) (vacuum n) ≠ ∞) (hsmall : d ≤ 1/4) :
    ∑ t, ‖Phi θ (k t)‖^2 ≤ 16*d^2 := by
  have hw := vacuum_lower θ d hd hf hsmall
  have h := column_real (rankOne (psi θ)) (vacuum n) 0 k hk hf
  change Real.sqrt (∑ t, ‖vacuumDiff θ (k t) 0‖^2) ≤ _ at h
  simp only [vacuumDiff_col, if_neg (hn _), sub_zero, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ weight θ by linarith), mul_pow,
    ← Finset.sum_mul, ← hd] at h
  have he : (∑ t, ‖Phi θ (k t)‖^2) * weight θ ^ 2 ≤ (2*d)^2 :=
    (Real.sqrt_le_iff.mp h).2
  have hsum : 0 ≤ ∑ t, ‖Phi θ (k t)‖^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hw2 : (1/2 : ℝ)^2 ≤ weight θ ^ 2 := by gcongr
  nlinarith [mul_nonneg hsum (sub_nonneg.mpr hw2)]

private lemma split_sq (x y : ℂ) :
    ‖x‖^2 ≤ 2*‖x+y‖^2 + 2*‖y‖^2 := by
  have h : ‖x‖ ≤ ‖x+y‖ + ‖y‖ := by simpa using norm_sub_le (x+y) y
  have hp := pow_le_pow_left₀ (norm_nonneg x) h 2
  nlinarith [sq_nonneg (‖x+y‖ - ‖y‖)]

private lemma parameter_bound {n : ℕ} (θ : Pspace n) (d : ℝ) (hd : 0 ≤ d) (hsmall : d ≤ 1/4)
    (h1 : ∑ i, ‖θ.b i‖^2 ≤ 16*d^2)
    (h2 : ∑ p : PairIdx n, ‖Phi θ (pairs p)‖^2 ≤ 16*d^2) :
    ‖θ‖ ≤ 32*d := by
  let B := ∑ i, ‖θ.b i‖^2
  let AA := ∑ i, ∑ j, ‖θ.A i j‖^2
  let c := fun i j => ‖θ.A i j + θ.b i * θ.b j‖^2
  have hcpos (i j : Fin n) : 0 ≤ c i j := sq_nonneg _
  have hcs (i j : Fin n) : c i j = c j i := by
    dsimp [c]
    rw [asym θ i j, mul_comm (θ.b i) (θ.b j)]
  have hc : ∑ i, ∑ j, c i j ≤ 128*d^2 := by
    calc
      _ ≤ 2 * ∑ p : PairIdx n, c p.val.1 p.val.2 := twice_upper _ hcpos hcs
      _ ≤ 2 * ∑ p : PairIdx n, (2 * ‖Phi θ (pairs p)‖)^2 := by
        gcongr with p
        exact pow_le_pow_left₀ (norm_nonneg _) (Phi_two_control θ _ _) 2
      _ = 8 * ∑ p : PairIdx n, ‖Phi θ (pairs p)‖^2 := by
        simp_rw [mul_pow, ← Finset.mul_sum]
        ring
      _ ≤ _ := by linarith
  have hAA : AA ≤ 2*(∑ i, ∑ j, c i j) + 2*(B*B) := by
    calc
      _ ≤ ∑ i, ∑ j, (2*c i j + 2*‖θ.b i * θ.b j‖^2) := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        exact split_sq _ _
      _ = _ := by
        simp only [Finset.sum_add_distrib, norm_mul, mul_pow, ← mul_assoc, ← Finset.mul_sum,
          ← Finset.sum_mul, B]
  have hb0 : 0 ≤ B := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hb : B ≤ 16*d^2 := h1
  have hsq : d^2 ≤ (1/4 : ℝ)^2 := by gcongr
  have hb1 : B ≤ 1 := by linarith
  have he : 2*B + AA = 2*‖θ‖^2 := AgnGaussTomo.parameter_norm_sq θ
  have hsmallB := mul_nonneg hb0 (sub_nonneg.mpr hb1)
  apply le_of_sq_le_sq _ (by positivity)
  nlinarith [sq_nonneg d]

end NearVacuum

open NearVacuum

theorem solution : ∃ ξ₀ : ℝ, 0 < ξ₀ ∧ ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ) (θ : Pspace n), opNorm (Pspace.A θ) < 1 →
      BosonicLearn.traceDist (rankOne (psi θ)) (vacuum n) ≤ ENNReal.ofReal ξ₀ →
      ENNReal.ofReal ‖θ‖ ≤
        ENNReal.ofReal C * BosonicLearn.traceDist (rankOne (psi θ)) (vacuum n) := by
  refine ⟨1/4, by norm_num, 32, by norm_num, ?_⟩
  intro n θ _ hnear
  let D := BosonicLearn.traceDist (rankOne (psi θ)) (vacuum n)
  let d := D.toReal
  have hfin : D ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hnear
  have hd0 : 0 ≤ d := ENNReal.toReal_nonneg
  have hdsmall : d ≤ 1/4 := by
    simpa [d,D,ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 1/4)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hnear
  have h1 := level_mass θ singles singles_injective (fun i hi => by
    have hc := photon_sum_single i
    change ∑ j, singles i j = 1 at hc
    rw [hi] at hc
    simp at hc) d rfl hfin hdsmall
  have h2 := level_mass θ pairs pairs_injective (fun p hp => by
    have hc := photon_sum_pair p.val.1 p.val.2
    change ∑ j, pairs p j = 2 at hc
    rw [hp] at hc
    simp at hc) d rfl hfin hdsmall
  have hp := parameter_bound θ d hd0 hdsmall (by simpa only [singles,Phi_one] using h1) h2
  change ENNReal.ofReal ‖θ‖ ≤ ENNReal.ofReal 32 * D
  rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal hp
