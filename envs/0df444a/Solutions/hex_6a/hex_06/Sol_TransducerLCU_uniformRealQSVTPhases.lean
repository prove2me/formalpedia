-- Prove2me | solution 1 for TransducerLCU.uniformRealQSVTPhases
-- status  : ACCEPTED   (prove)
-- author  : @Yuxin
-- created : 2026-12-12T19:52:21.526497+00:00
-- url     : https://prove2.me/submissions/e97c3c17-f322-41cc-bd83-2d728e9fd38b

import Definitions.hex_5f.hex_de.Def_QSVT19_Main_Setting
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Theorems.hex_a8.hex_27.Thm_QSVT19_Main_corollary_8
import Theorems.hex_cc.hex_e5.Thm_QSVT19_Main_corollary_10
import Theorems.hex_3d.hex_8d.Thm_QSVT19_Main_theorem_17

/-!
The auxiliary lemmas below are adapted from Mrnaiq's Prove2Me proof of QSVT19.Main.corollary_18
(submission 705d04a7-660c-4078-bd64-b03557a0ca1c, Apache-2.0).
The final declaration places phase synthesis before the unitary, projectors, and SVD.
-/

noncomputable section
open Polynomial Matrix QAlgorithms QSVT19.Main
open scoped ComplexConjugate
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace TransducerLCUUniformProof
lemma poly_conj_eval (P : ℂ[X]) (x : ℝ) : (P.map (starRingEnd ℂ)).eval (x:ℂ)=conj (P.eval (x:ℂ)) := by
  simpa only [Polynomial.eval_map,Complex.conj_ofReal] using (Polynomial.eval₂_at_apply (p:=P) (starRingEnd ℂ) (x:ℂ))
lemma Z_conj (a : ℝ) : (qspZ a).map (starRingEnd ℂ) = qspZ (-a) := by
  ext i j;fin_cases i <;>fin_cases j <;>simp [qspZ,← Complex.exp_conj]
lemma R_conj (x : ℝ) : (reflR x).map (starRingEnd ℂ) = reflR x := by
  ext i j;fin_cases i <;>fin_cases j <;>simp [reflR]
lemma qsp_neg {n : ℕ} (Φ : Fin n → ℝ) (x : ℝ) :
    qspRefl (-Φ) x = (qspRefl Φ x).map (starRingEnd ℂ) := by
  unfold qspRefl
  change _ = (starRingEnd ℂ).mapMatrix _
  rw [map_list_prod]
  rw [List.map_ofFn]
  congr 2
  funext j
  change qspZ (-Φ j)*reflR x = (qspZ (Φ j)*reflR x).map (starRingEnd ℂ)
  rw [Matrix.map_mul,Z_conj,R_conj]
lemma eval_real (p : ℝ[X]) (x : ℝ) : (p.map Complex.ofRealHom).eval (x:ℂ) = ((p.eval x:ℝ):ℂ) := by
  rw [eval_map]
  exact Polynomial.eval₂_at_apply (p:=p) Complex.ofRealHom x
lemma real_average (P : ℂ[X]) (PR : ℝ[X]) (h : RePartEq P PR) (x : ℝ) :
    P.eval (x:ℂ) + (P.map (starRingEnd ℂ)).eval (x:ℂ) = (2:ℂ)*(PR.eval x:ℝ) := by
  have he : P+P.map (starRingEnd ℂ) = C 2 * PR.map Complex.ofRealHom := by
    ext i
    simp only [coeff_add,coeff_map,coeff_C_mul]
    rw [← h i]
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im] <;> ring
  have hh := congrArg (Polynomial.eval (x:ℂ)) he
  simpa only [eval_add,eval_mul,eval_C,eval_real] using hh
lemma plus_average {ι : Type*} [Fintype ι] [DecidableEq ι] (A B V W : Matrix ι ι ℂ) :
    plusBra A * ctrlSel V W * plusKet B = (2:ℂ)⁻¹ • (A*V*B+A*W*B) := by
  have hs : (Real.sqrt 2:ℝ)^2=2 := Real.sq_sqrt (by norm_num)
  have hc : (Real.sqrt 2:ℂ)^2=2 := by exact_mod_cast hs
  have hz : (Real.sqrt 2:ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<2)))
  have hcoef : ((Real.sqrt 2:ℂ)⁻¹)^2 = (2:ℂ)⁻¹ := by rw [inv_pow,hc]
  ext i j
  simp only [plusBra,plusKet,ctrlSel,Matrix.mul_apply,Matrix.of_apply,Matrix.add_apply,
    Matrix.smul_apply,smul_eq_mul,Fintype.sum_prod_type,Fin.sum_univ_two,
    Matrix.kroneckerMap_apply,Matrix.single_apply]
  simp only [and_self,and_true,and_false,ite_true,ite_false,Fin.zero_ne_one,one_ne_zero,one_mul,zero_mul,add_zero,zero_add]
  rw [mul_add]
  simp only [Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  calc
    _ = ((Real.sqrt 2:ℂ)⁻¹)^2 * (A i b*V b a*B a j + A i b*W b a*B a j) := by ring
    _ = _ := by rw [hcoef];ring
end TransducerLCUUniformProof

noncomputable section
open Polynomial Matrix QAlgorithms QSVT19.Main
open scoped ComplexConjugate
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace TransducerLCUUniformProof
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
lemma qsp_conjugate {n : ℕ} (Φ : Fin n → ℝ) (P : ℂ[X])
    (h : ∀ x ∈ Set.Icc (-1:ℝ) 1, qspRefl Φ x 0 0=P.eval (x:ℂ)) :
    ∀ x ∈ Set.Icc (-1:ℝ) 1, qspRefl (-Φ) x 0 0=(P.map (starRingEnd ℂ)).eval (x:ℂ) := by
  intro x hx
  rw [qsp_neg]
  change conj (qspRefl Φ x 0 0) = _
  rw [h x hx,poly_conj_eval]
lemma svt_odd_average {U A B : Matrix ι ι ℂ} (S : ProjUnitarySVD U A B)
    (P : ℂ[X]) (PR : ℝ[X]) (h : RePartEq P PR) :
    svtOdd (fun x => ((PR.eval x:ℝ):ℂ)) S = (2:ℂ)⁻¹ •
      (svtOdd (fun x => P.eval (x:ℂ)) S + svtOdd (fun x => (P.map (starRingEnd ℂ)).eval (x:ℂ)) S) := by
  have hh (x : ℝ) : (2:ℂ)⁻¹*(P.eval (x:ℂ)+(P.map (starRingEnd ℂ)).eval (x:ℂ))=((PR.eval x:ℝ):ℂ) := by
    rw [real_average P PR h];ring
  simp only [svtOdd,Finset.smul_sum,← Finset.sum_add_distrib,← add_smul,smul_smul,hh]
lemma svt_even_average {U A B : Matrix ι ι ℂ} (S : ProjUnitarySVD U A B)
    (P : ℂ[X]) (PR : ℝ[X]) (h : RePartEq P PR) :
    svtEven (fun x => ((PR.eval x:ℝ):ℂ)) S = (2:ℂ)⁻¹ •
      (svtEven (fun x => P.eval (x:ℂ)) S + svtEven (fun x => (P.map (starRingEnd ℂ)).eval (x:ℂ)) S) := by
  have hh (x : ℝ) : (2:ℂ)⁻¹*(P.eval (x:ℂ)+(P.map (starRingEnd ℂ)).eval (x:ℂ))=((PR.eval x:ℝ):ℂ) := by
    rw [real_average P PR h];ring
  simp only [svtEven,Finset.smul_sum,← Finset.sum_add_distrib,← add_smul,smul_smul,hh]
end TransducerLCUUniformProof

theorem solution (n : ℕ) (hn : 1 ≤ n) (PR : ℝ[X]) (hdeg : PR.natDegree = n) (hpar : QAlgorithms.HasParity (PR.map Complex.ofRealHom) n) (hbd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |PR.eval x| ≤ 1) :
    ∃ Φ : Fin n → ℝ, ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (U Proj Projt : Matrix ι ι ℂ) (hU : U ∈ Matrix.unitaryGroup ι ℂ) (hProj : IsStarProjection Proj) (hProjt : IsStarProjection Projt),
      ∀ S : ProjUnitarySVD U Proj Projt, (Odd n → svtOdd (fun x : ℝ => ((PR.eval x : ℝ) : ℂ)) S = plusBra Projt * ctrlSel (altPhaseSeq U Proj Projt Φ) (altPhaseSeq U Proj Projt (-Φ)) * plusKet Proj) ∧ (Even n → svtEven (fun x : ℝ => ((PR.eval x : ℝ) : ℂ)) S = plusBra Proj * ctrlSel (altPhaseSeq U Proj Projt Φ) (altPhaseSeq U Proj Projt (-Φ)) * plusKet Proj) := by
  obtain ⟨P, hr, hP⟩ := corollary_10 n hn PR hdeg hpar hbd
  obtain ⟨Φ, hΦ, _⟩ := corollary_8 n hn P hP
  refine ⟨Φ, ?_⟩
  intro ι _ _ U Proj Projt hU hProj hProjt S
  have ht := theorem_17 U Proj Projt hU hProj hProjt n Φ P hΦ S
  have ht' := theorem_17 U Proj Projt hU hProj hProjt n (-Φ) (P.map (starRingEnd ℂ))
    (TransducerLCUUniformProof.qsp_conjugate Φ P hΦ) S
  constructor
  · intro ho
    rw [TransducerLCUUniformProof.plus_average, ← ht.1 ho, ← ht'.1 ho]
    exact TransducerLCUUniformProof.svt_odd_average S P PR hr
  · intro he
    rw [TransducerLCUUniformProof.plus_average, ← ht.2 he, ← ht'.2 he]
    exact TransducerLCUUniformProof.svt_even_average S P PR hr
