-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Information100.P63.depolarizingNormEntropy
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-18T06:34:32.58997+00:00
-- url     : https://prove2.me/submissions/e90964a8-e8e0-457a-93fc-e06f60b2b093

import Theorems.hex_41.hex_37.Thm_QAlgorithms_Papers_Independent_Information100_P63_logDeterminantOrdering
import Theorems.hex_df.hex_8f.Thm_QAlgorithms_Papers_Independent_Information100_P63_logDetNormEntropy
import Definitions.hex_25.hex_7e.Def_QAlgorithms_Papers_Independent_Information100_P63
noncomputable section

open scoped Matrix ComplexConjugate ComplexOrder

open Filter MeasureTheory

open QAlgorithms
open QAlgorithms.Papers.Independent.Information100.P63

attribute [local instance] Classical.propDecidable Classical.decEq

open Matrix
namespace Depol
variable {d n : ℕ} {p : ℝ}
set_option maxHeartbeats 1200000

lemma params (hd : 2 ≤ d) (hp : 0 < p) (hm : p ≤ pMax d) :
    0 < beta d p ∧ 0 ≤ beta d p + (1-p)*d ∧ 0 < alpha d p := by
  have h : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hd' : (0:ℝ) < d := by linarith
  have h2 : (0:ℝ) < (d:ℝ)^2 - 1 := by nlinarith
  have b := (le_div_iff₀ h2).mp hm
  have hc : 0 ≤ beta d p + (1-p)*d := by
    unfold beta
    field_simp
    nlinarith
  refine ⟨div_pos hp hd',hc,?_⟩
  unfold alpha
  field_simp
  nlinarith [mul_pos hp (show (0:ℝ) < (d:ℝ)-1 by linarith)]

def choi (hd : 0 < d) (p : ℝ) : Mat (Fin d × Fin d) :=
  fun a b => QuditFidelity.depolarizingMap d hd p (single a.1 b.1 1) a.2 b.2

lemma tr (i j : Fin d) : (single i j (1:ℂ)).trace = if i = j then 1 else 0 := by
  simp [trace,single_apply,ite_and,eq_comm]

lemma cp (hd : 2 ≤ d) (hp : 0 < p) (hm : p ≤ pMax d) :
    (choi (by omega : 0 < d) p).PosSemidef := by
  let v : Fin d × Fin d → ℂ := fun a => if a.1 = a.2 then 1 else 0
  let W := vecMulVec v (star v)
  have hw : W.PosSemidef := posSemidef_vecMulVec_self_star v
  have ww : W * W = (d:ℂ) • W := by
    have hv : star v ⬝ᵥ v = (d:ℂ) := by
      simp [dotProduct,Fintype.sum_prod_type,v]
    unfold W
    rw [vecMulVec_mul_vecMulVec,hv]
    ext i j
    simp [mul_left_comm]
  let P := (d:ℂ)⁻¹ • W
  have dp : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have dn : (d:ℂ) ≠ 0 := by exact_mod_cast dp.ne'
  have pp : P * P = P := by
    unfold P
    rw [smul_mul_assoc,mul_smul_comm,ww,smul_smul,smul_smul,mul_assoc,inv_mul_cancel₀ dn,mul_one]
  have ph : P.PosSemidef := hw.smul (by simpa using Complex.zero_le_real.mpr (inv_nonneg.mpr dp.le) : (0:ℂ) ≤ (d:ℂ)⁻¹)
  have qh : (1-P).PosSemidef := by
    have h := posSemidef_self_mul_conjTranspose (1-P)
    rwa [conjTranspose_sub,conjTranspose_one,ph.isHermitian.eq,sub_mul,one_mul,mul_sub,mul_one,pp,sub_self,sub_zero] at h
  obtain ⟨hb,hc,_⟩ := params hd hp hm
  have ident : choi (by omega : 0 < d) p =
      (beta d p : ℂ) • (1-P) + ((beta d p + (1-p)*d : ℝ):ℂ) • P := by
    have e : choi (by omega : 0 < d) p = (beta d p : ℂ) • (1 : Mat (Fin d × Fin d)) +
        ((1-p:ℝ):ℂ) • W := by
      ext ⟨i,j⟩ ⟨k,l⟩
      simp only [choi,QuditFidelity.depolarizingMap,tr,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,one_apply,single_apply,W,vecMulVec_apply,Pi.star_apply,v,beta,Prod.mk.injEq]
      split_ifs <;> simp <;> grind
    rw [e,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_natCast,smul_sub,add_smul,
      show ((↑(1-p:ℝ):ℂ) * d) • P = ((1-p:ℝ):ℂ) • W by
        unfold P; rw [smul_smul,mul_assoc,mul_inv_cancel₀ dn,mul_one]]
    abel
  rw [ident]
  exact (qh.smul (Complex.zero_le_real.mpr hb.le)).add (ph.smul (Complex.zero_le_real.mpr hc))

abbrev Reg (d n : ℕ) := Fin n → Fin d

lemma outPSD (hd : 2 ≤ d) (hp : 0 < p) (hm : p ≤ pMax d)
    (X : Mat (Reg d n)) (hX : X.PosSemidef) : (depolarizingN d n p X).PosSemidef := by
  have hd' : 0 < d := by omega
  let L := Reg d n × Reg d n
  let J (s : Finset (Fin n)) : Mat L := Matrix.of fun a b => X a.1 b.1 *
    ∏ i ∈ s, choi hd' p (a.1 i,a.2 i) (b.1 i,b.2 i)
  have hj (s : Finset (Fin n)) : (J s).PosSemidef := by
    induction s using Finset.induction_on with
    | empty =>
      have ez : J ∅ = X.submatrix Prod.fst Prod.fst := by ext; simp [J]
      rw [ez]; exact hX.submatrix _
    | @insert i s hi ih =>
      have he : J (insert i s) = J s ⊙ (choi hd' p).submatrix
          (fun a : L => (a.1 i,a.2 i)) (fun a : L => (a.1 i,a.2 i)) := by
        ext a b
        rw [hadamard_apply,submatrix_apply]
        simp only [J,of_apply,Finset.prod_insert hi]
        ring
      rw [he]
      exact ih.hadamard ((cp hd hp hm).submatrix _)
  let B : Matrix L (Reg d n) ℂ := Matrix.of fun a b => if a.2 = b then 1 else 0
  have eq : depolarizingN d n p X = Bᴴ * J Finset.univ * B := by
    ext i j
    simp only [Matrix.mul_apply,conjTranspose_apply]
    simp [depolarizingN,hd',piSuperop,B,J,L,
      Fintype.sum_prod_type,choi]
    exact Finset.sum_comm
  rw [eq]
  exact (hj _).conjTranspose_mul_mul_same B

lemma outTrace (hd : 0 < d) (X : Mat (Reg d n)) (hX : X.trace = 1) :
    (depolarizingN d n p X).trace = 1 := by
  have e (i j : Fin d) : ∑ y, choi hd p (i,y) (j,y) = if i = j then 1 else 0 := by
    change (QuditFidelity.depolarizingMap d hd p (single i j 1)).trace = _
    rw [QuditFidelity.depolarizingMap,trace_add,trace_smul,trace_smul,trace_one,tr,Fintype.card_fin]
    have hd' : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    split <;> push_cast <;> simp [smul_eq_mul,hd']
  have g (x y : Reg d n) : ∑ z : Reg d n, ∏ i, choi hd p (x i,z i) (y i,z i) =
      if x = y then 1 else 0 := by
    rw [← Fintype.prod_sum (fun i j => choi hd p (x i,j) (y i,j))]
    simp_rw [e]
    split_ifs with h
    · simp [h]
    · obtain ⟨i,hi⟩ := Function.ne_iff.mp h
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
  rw [depolarizingN,dif_pos hd]
  change (∑ z : Reg d n, ∑ x, ∑ y, X x y * ∏ i, choi hd p (x i,z i) (y i,z i)) = 1
  rw [Finset.sum_comm,← hX]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum,g]
  simp

def wt (d : ℕ) (p : ℝ) (j : Fin d) := if j.val = 0 then alpha d p else beta d p
def base (d : ℕ) (p : ℝ) : Mat (Fin d) := diagonal fun j => (wt d p j : ℂ)

lemma baseState (hd : 2 ≤ d) (hp : 0 < p) (hm : p ≤ pMax d) :
    IsDensityMatrix (base d p) := by
  obtain ⟨hb,_,ha⟩ := params hd hp hm
  have hd' : 0 < d := by omega
  haveI : NeZero d := ⟨hd'.ne'⟩
  refine ⟨PosSemidef.diagonal (fun i => Complex.zero_le_real.mpr ?_),?_⟩
  · unfold wt; split <;> positivity
  have e (j : Fin d) : wt d p j = beta d p + if j = 0 then 1-p else 0 := by
    by_cases hj : j = 0
    · subst j; simp [wt,alpha,beta]; ring
    · have h : j.val ≠ 0 := fun e => hj (Fin.ext e)
      simp [wt,h,hj]
  have dn : (d:ℂ) ≠ 0 := by exact_mod_cast hd'.ne'
  simp [base,trace,e,Finset.sum_add_distrib,beta, apply_ite Complex.ofReal]
  field_simp
  ring

end Depol
namespace ProductScore
variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}
def weight (p : I → ℝ) (w : Fin n → I) := ∏ i, p (w i)
def total (v : I → ℝ) (w : Fin n → I) := ∑ i, v (w i)
def score (p : I → ℝ) (a b i : I) : ℝ :=
  (if i = a then (p a)⁻¹ else 0) - (if i = b then (p b)⁻¹ else 0)

variable {p : I → ℝ} {a b : I}

lemma mass (hp : ∑ i, p i = 1) (n : ℕ) : ∑ w : Fin n → I, weight p w = 1 := by
  unfold weight
  rw [← Fintype.prod_sum (fun (_ : Fin n) i => p i)]
  simp [hp]

end ProductScore
open Matrix Real Finset ProductScore
namespace Copies
set_option maxHeartbeats 1200000
variable {I : Type} [Fintype I] [DecidableEq I] {Y : Mat I}

lemma tensorMul (n : ℕ) (A B : Mat I) :
    tensorPower n (A * B) = tensorPower n A * tensorPower n B := by
  ext i j
  simp only [tensorPower, Matrix.mul_apply]
  rw [Fintype.prod_sum (fun l k => A (i l) k * B k (j l))]
  simp [prod_mul_distrib]

lemma tensorDiag (n : ℕ) (p : I → ℝ) :
    tensorPower n (diagonal fun i => (p i:ℂ)) =
      diagonal (fun w : Fin n → I => (weight p w:ℂ)) := by
  ext i j
  simp only [tensorPower,diagonal_apply,prod_ite_zero, mem_univ,forall_true_left,
    weight,Complex.ofReal_prod,funext_iff]

lemma tensorOne (n : ℕ) :
    tensorPower n (1 : Mat I) = 1 := by
  ext i j
  simp only [tensorPower,Matrix.one_apply,prod_ite_zero, mem_univ,forall_true_left,prod_const_one,funext_iff]

lemma tensorStar (n : ℕ) (A : Mat I) :
    tensorPower n Aᴴ = (tensorPower n A)ᴴ := by
  ext i j
  simp [tensorPower,conjTranspose_apply]

lemma spectrumSum (h : Y.IsHermitian) (g : ℝ → ℝ) :
    ∑ i, g (eigen Y i) = ∑ i, g (h.eigenvalues i) := by
  let e := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card I)) :
      Fin (Fintype.card I) ≃ I).symm
  rw [← e.sum_comp (fun i => g (eigen Y i))]
  simp [e,eigen,ascEigenvalues,h,IsHermitian.eigenvalues]

lemma trOne (hY : IsDensityMatrix Y) : ∑ i, hY.1.isHermitian.eigenvalues i = 1 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_one]
  have e := hY.2
  rw [hY.1.isHermitian.trace_eq_sum_eigenvalues] at e
  exact e

lemma tensorState (hY : IsDensityMatrix Y) (n : ℕ) :
    IsDensityMatrix (tensorPower n Y) ∧ ∀ g : ℝ → ℝ,
      ∑ i, g (eigen (tensorPower n Y) i) = ∑ w : Fin n → I, g (weight hY.1.isHermitian.eigenvalues w) := by
  let p := hY.1.isHermitian.eigenvalues
  let V : Mat I := hY.1.isHermitian.eigenvectorUnitary
  let U := tensorPower n V
  let D := diagonal (fun w : Fin n → I => (weight p w:ℂ))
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
  have ht : IsDensityMatrix (tensorPower n Y) := by
    rw [eq]
    refine ⟨hd.mul_mul_conjTranspose_same _,?_⟩
    rw [trace_mul_cycle,hu,Matrix.one_mul,show D = _ from rfl]
    unfold D
    rw [trace_diagonal,← Complex.ofReal_sum,mass (trOne hY),Complex.ofReal_one]
  refine ⟨ht,?_⟩
  intro g
  rw [spectrumSum ht.1.isHermitian]
  have hc : (tensorPower n Y).charpoly = D.charpoly := by
    rw [eq,charpoly_mul_comm,← Matrix.mul_assoc,hu,Matrix.one_mul]
  have hr := ht.1.isHermitian.roots_charpoly_eq_eigenvalues
  rw [hc] at hr
  have hd' : D.charpoly.roots = Multiset.map
      (fun w : Fin n → I => (weight p w:ℂ)) Finset.univ.val := by
    unfold D
    rw [charpoly_diagonal, Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have e := congrArg (fun m : Multiset ℂ => (m.map fun c => g c.re).sum) (hr.symm.trans hd')
  simp only [Multiset.map_map,Function.comp_def,RCLike.ofReal_eq_complex_ofReal,Complex.ofReal_re] at e
  exact e
lemma mean (hY : IsDensityMatrix Y) :
    vnEntropy Y = ∑ i, hY.1.isHermitian.eigenvalues i * (-logTwo (hY.1.isHermitian.eigenvalues i)) := by
  let V : Mat I := hY.1.isHermitian.eigenvectorUnitary
  have hv : Vᴴ * V = 1 := hY.1.isHermitian.eigenvectorUnitary.property.1
  have hh (g : ℝ → ℝ) : cfc g Y =
      V * diagonal (fun i => (g (hY.1.isHermitian.eigenvalues i):ℂ)) * Vᴴ := by
    rw [hY.1.isHermitian.cfc_eq,Matrix.IsHermitian.cfc,Unitary.conjStarAlgAut_apply]
    rfl
  rw [vnEntropy,hh,trace_mul_cycle,hv,Matrix.one_mul,trace_diagonal,Complex.re_sum]
  simp only [Complex.ofReal_re,logTwo,Real.logb,mul_neg,sum_neg_distrib]

end Copies
namespace Transport
open Finset Real Matrix
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable (e : I ≃ J) {X : Mat I}

lemma state (hX : IsDensityMatrix X) : IsDensityMatrix (reindex e e X) := by
  refine ⟨hX.1.submatrix e.symm,?_⟩
  exact (e.symm.sum_comp fun i => X i i).trans hX.2

lemma ld (X : Mat I) (t : ℝ) : logDet t (reindex e e X) = logDet t X := by
  have a : (t:ℂ) • (1 : Mat J) + reindex e e X =
      reindex e e ((t:ℂ) • (1 : Mat I) + X) := by
    ext i j
    simp [reindex_apply,one_apply]
  rw [logDet,logDet,a,det_reindex_self]

lemma preserve (hX : IsDensityMatrix X) (g : ℝ → ℝ) :
    ∑ i, g ((state e hX).1.isHermitian.eigenvalues i) =
      ∑ i, g (hX.1.isHermitian.eigenvalues i) := by
  have a := (state e hX).1.isHermitian.roots_charpoly_eq_eigenvalues
  rw [charpoly_reindex,hX.1.isHermitian.roots_charpoly_eq_eigenvalues] at a
  have b := congrArg (fun m : Multiset ℂ => (m.map fun c => g c.re).sum) a.symm
  simp only [Multiset.map_map,Function.comp_def,RCLike.ofReal_eq_complex_ofReal,Complex.ofReal_re] at b
  exact b

lemma sch (hX : IsDensityMatrix X) (q : ℝ) : schatten q (reindex e e X) = schatten q X := by
  unfold schatten
  have a := Copies.spectrumSum (state e hX).1.isHermitian (fun x => x ^ q)
  have b := Copies.spectrumSum hX.1.isHermitian (fun x => x ^ q)
  rw [a,b,preserve e hX (fun x => x ^ q)]

lemma ent (hX : IsDensityMatrix X) : vnEntropy (reindex e e X) = vnEntropy X := by
  rw [Copies.mean (state e hX),Copies.mean hX]
  exact preserve e hX (fun x => x * (-logTwo x))
end Transport


theorem solution (d n : ℕ) (hd : 2 ≤ d) (hn : 1 ≤ n)
    (p : ℝ) (hp : 0 < p) (hpmax : p ≤ pMax d)
    (X : Mat (Fin n → Fin d)) (hX : IsDensityMatrix X) :
    (∀ q : ℝ, 1 < q → q ≤ 2 →
      schatten q (depolarizingN d n p X) ≤ schatten q (reference d n p)) ∧
    vnEntropy (reference d n p) ≤ vnEntropy (depolarizingN d n p X) := by
  have hd' : 0 < d := by omega
  haveI : NeZero d := ⟨hd'.ne'⟩
  have ho : IsDensityMatrix (depolarizingN d n p X) :=
    ⟨Depol.outPSD hd hp hpmax X hX.1,Depol.outTrace hd' X hX.2⟩
  have hr : IsDensityMatrix (reference d n p) :=
    (Copies.tensorState (Depol.baseState hd hp hpmax) n).1
  let E := Fintype.equivFin (Fin n → Fin d)
  obtain ⟨a,b⟩ := logDetNormEntropy _ Fintype.card_pos _ _
    (Transport.state E ho) (Transport.state E hr) (fun t ht => by
      rw [Transport.ld,Transport.ld]
      exact logDeterminantOrdering d n hd hn p t hp hpmax ht X hX)
  rw [Transport.ent E hr,Transport.ent E ho] at b
  refine ⟨fun q hq hq' => ?_,b⟩
  have a' := a q hq hq'
  rwa [Transport.sch E ho,Transport.sch E hr] at a'

end
