-- Prove2me | solution 1 for ZigZagStrong.ZigZag.effective_spectral_convergence
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T03:28:32.888484+00:00
-- url     : https://prove2.me/submissions/b7fef871-0864-4990-8d38-8d6c2d0d22ba

import Definitions.hex_51.hex_bc.Def_StrongConv
import Definitions.hex_ce.hex_80.Def_ZigZagStrong_ZigZag_Models
import Theorems.hex_8a.hex_a7.Thm_ZigZagStrong_ZigZag_polynomial_tail

section
set_option autoImplicit false
noncomputable section
namespace ZigZagStrong.Dev.PT
open StrongConv Matrix
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem tensorOp_apply_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (T : H →L[ℂ] H)
    (x : PiLp 2 (fun _ : Fin n => H)) (a : Fin m) :
    (tensorOp A T x) a = ∑ b, A a b • T (x b) := by
  simp [tensorOp, Pi.single_apply]

theorem tensorOp_one {n : ℕ} : tensorOp (1 : Matrix (Fin n) (Fin n) ℂ) (1 : H →L[ℂ] H) = 1 := by
  ext x : 1
  ext a : 1
  rw [tensorOp_apply_apply]
  simp [Matrix.one_apply]

theorem tensorOp_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    tensorOp (A * B) (1 : H →L[ℂ] H) = tensorOp A 1 * tensorOp B 1 := by
  ext x : 1
  ext a : 1
  rw [ContinuousLinearMap.mul_apply, tensorOp_apply_apply, tensorOp_apply_apply]
  simp only [ContinuousLinearMap.one_apply, Matrix.mul_apply, add_smul, Finset.sum_smul, tensorOp_apply_apply, Finset.smul_sum, mul_smul]
  rw [Finset.sum_comm]

theorem tensorOp_add {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    tensorOp (A + B) (1 : H →L[ℂ] H) = tensorOp A 1 + tensorOp B 1 := by
  ext x : 1
  ext a : 1
  simp [tensorOp_apply_apply, add_smul, Finset.sum_add_distrib]

theorem tensorOp_star {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    star (tensorOp A (1 : H →L[ℂ] H)) = tensorOp Aᴴ 1 := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  simp only [PiLp.inner_apply, tensorOp_apply_apply, ContinuousLinearMap.one_apply, sum_inner, inner_sum,
    inner_smul_left, inner_smul_right, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp [mul_comm]

def tensorStarHom {n : ℕ} : Matrix (Fin n) (Fin n) ℂ →⋆ₐ[ℂ]
    (PiLp 2 (fun _ : Fin n => H) →L[ℂ] PiLp 2 (fun _ : Fin n => H)) where
  toFun A := tensorOp A (1 : H →L[ℂ] H)
  map_one' := tensorOp_one
  map_mul' := tensorOp_mul
  map_zero' := by ext x : 1; ext a : 1; simp [tensorOp_apply_apply]
  map_add' := tensorOp_add
  commutes' c := by
    ext x : 1; ext a : 1
    simp [tensorOp_apply_apply, Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.one_apply]
  map_star' A := (tensorOp_star A).symm

theorem norm_tensorOp_one_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    ‖tensorOp A (1 : H →L[ℂ] H)‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ := by
  have := NonUnitalStarAlgHom.norm_apply_le
    ((tensorStarHom (H := H)).comp (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)).symm.toStarAlgHom)
    (Matrix.toEuclideanCLM (𝕜 := ℂ) A)
  simpa [tensorStarHom] using this

end ZigZagStrong.Dev.PT
end
end

section
set_option autoImplicit false
noncomputable section
namespace ZigZagStrong.Dev.PT
open StrongConv Matrix
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem permOpPerp_coe {N : ℕ} (σ : Equiv.Perm (Fin N)) (x : OnesPerp N) (j : Fin N) :
    ((permOpPerp σ x : OnesPerp N) : EuclideanSpace ℂ (Fin N)) j = (x : EuclideanSpace ℂ (Fin N)) (σ.symm j) := by
  simp [permOpPerp, permOp, LinearIsometryEquiv.piLpCongrLeft_apply]

theorem inner_permOpPerp {N : ℕ} (σ : Equiv.Perm (Fin N)) (x y : OnesPerp N) :
    inner ℂ (permOpPerp σ x) y = inner ℂ x (permOpPerp σ⁻¹ y) := by
  rw [Submodule.coe_inner, Submodule.coe_inner]
  simp only [PiLp.inner_apply, permOpPerp_coe]
  rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Equiv.Perm.inv_def, mul_comm]

theorem star_permOpPerp {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    star (permOpPerp σ) = permOpPerp σ⁻¹ := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  simpa using inner_permOpPerp σ⁻¹ x y

theorem permOpPerp_mul {N : ℕ} (σ τ : Equiv.Perm (Fin N)) :
    permOpPerp σ * permOpPerp τ = permOpPerp (σ * τ) := by
  ext x : 1
  apply Subtype.ext
  ext j
  simp [permOpPerp_coe, Equiv.Perm.mul_def]

theorem permOpPerp_one {N : ℕ} : permOpPerp (1 : Equiv.Perm (Fin N)) = 1 := by
  ext x : 1
  apply Subtype.ext
  ext j
  simp [permOpPerp_coe, Equiv.Perm.one_def]

theorem sModel_unitary {d N : ℕ} (σ : Fin d → Equiv.Perm (Fin N)) (i : Fin d) :
    sModel σ i ∈ unitary (OnesPerp N →L[ℂ] OnesPerp N) := by
  constructor
  · show star (permOpPerp (σ i)) * permOpPerp (σ i) = 1
    rw [star_permOpPerp, permOpPerp_mul, inv_mul_cancel, permOpPerp_one]
  · show permOpPerp (σ i) * star (permOpPerp (σ i)) = 1
    rw [star_permOpPerp, permOpPerp_mul, mul_inv_cancel, permOpPerp_one]

theorem norm_tensorOp_le {D : ℕ} (A : Matrix (Fin D) (Fin D) ℂ) (T : H →L[ℂ] H) :
    ‖tensorOp A T‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ * ‖T‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun x => ?_
  have h1 : tensorOp A T x = tensorOp A (1 : H →L[ℂ] H) (WithLp.toLp 2 fun b => T (x b)) := by
    ext a : 1
    rw [tensorOp_apply_apply, tensorOp_apply_apply]
    simp
  have h2 : ‖(WithLp.toLp 2 fun b => T (x b) : PiLp 2 (fun _ : Fin D => H))‖ ≤ ‖T‖ * ‖x‖ := by
    have : ‖(WithLp.toLp 2 fun b => T (x b) : PiLp 2 (fun _ : Fin D => H))‖ ^ 2 ≤ (‖T‖ * ‖x‖) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
      refine Finset.sum_le_sum fun b _ => ?_
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm _) 2
    exact le_of_sq_le_sq this (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  rw [h1]
  have h3 := (tensorOp A (1 : H →L[ℂ] H)).le_opNorm (WithLp.toLp 2 fun b => T (x b) : PiLp 2 (fun _ : Fin D => H))
  have h4 := mul_le_mul (norm_tensorOp_one_le (H := H) A) h2 (norm_nonneg _) (norm_nonneg _)
  rw [← mul_assoc] at h4
  exact h3.trans h4
end ZigZagStrong.Dev.PT
end
end

section
set_option autoImplicit false
noncomputable section
namespace ZigZagStrong.Dev.PT
open StrongConv Matrix
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem norm_unitary_le_one (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H)) : ‖U‖ ≤ 1 := by
  have h1 : ‖star U * U‖ = ‖U‖ * ‖U‖ := CStarRing.norm_star_mul_self
  rw [(Unitary.mem_iff.mp hU).1] at h1
  have h2 : ‖(1 : H →L[ℂ] H)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  nlinarith [norm_nonneg U]

theorem norm_wordOp_le_one {d : ℕ} (U : Fin d → H →L[ℂ] H) (hU : ∀ i, U i ∈ unitary (H →L[ℂ] H))
    (w : FreeMonoid (Fin d ⊕ Fin d)) : ‖wordOp U w‖ ≤ 1 := by
  unfold wordOp
  have : ∀ l : List (Fin d ⊕ Fin d), ‖(l.map (letterOp U)).prod‖ ≤ 1 := by
    intro l
    induction l with
    | nil =>
      simp only [List.map_nil, List.prod_nil]
      exact ContinuousLinearMap.norm_id_le
    | cons a l ih =>
      rw [List.map_cons, List.prod_cons]
      have ha : ‖letterOp U a‖ ≤ 1 := by
        rcases a with i | i
        · exact norm_unitary_le_one _ (hU i)
        · exact norm_unitary_le_one _ (Unitary.star_mem (hU i))
      calc _ ≤ ‖letterOp U a‖ * ‖(l.map (letterOp U)).prod‖ := norm_mul_le _ _
        _ ≤ 1 * 1 := mul_le_mul ha ih (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
  exact this _

theorem norm_eval_le_coeff {D d : ℕ} (P : NCPoly D d) (U : Fin d → H →L[ℂ] H)
    (hU : ∀ i, U i ∈ unitary (H →L[ℂ] H)) :
    ‖P.eval U‖ ≤ ∑ w ∈ P.support, ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (P w)‖ := by
  unfold NCPoly.eval
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ => ?_)
  calc _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (P w)‖ * ‖wordOp U w‖ := norm_tensorOp_le _ _
    _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (P w)‖ * 1 :=
        mul_le_mul_of_nonneg_left (norm_wordOp_le_one U hU w) (norm_nonneg _)
    _ = _ := mul_one _

end ZigZagStrong.Dev.PT
end
end

section
set_option autoImplicit false
noncomputable section

namespace ZigZagStrong.Dev.Eff
open StrongConv ZigZagStrong.ZigZag
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem tensorOp_add_left {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℂ) (T : E →L[ℂ] E) :
    tensorOp (A + B) T = tensorOp A T + tensorOp B T := by
  ext x : 1
  ext a : 1
  simp [ZigZagStrong.Dev.PT.tensorOp_apply_apply, add_smul, Finset.sum_add_distrib]

theorem tensorOp_zero_left {m n : ℕ} (T : E →L[ℂ] E) :
    tensorOp (0 : Matrix (Fin m) (Fin n) ℂ) T = 0 := by
  ext x : 1
  ext a : 1
  simp [ZigZagStrong.Dev.PT.tensorOp_apply_apply]

theorem rotation_apply {d : ℕ} (bar : Equiv.Perm (Fin d)) (U : Fin d → E →L[ℂ] E) (x : Clouds d E) (b : Fin d) :
    (rotation bar U x) b = U (bar.symm b) (x (bar.symm b)) := rfl

theorem mul_elementary_mul {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) (i j a b : Fin d) :
    (A * elementary i j * B) a b = A a j * B i b := by
  simp only [Matrix.mul_apply, elementary]
  simp [ite_and, mul_ite, ite_mul]

theorem zigzag_eq_sum {d c : ℕ} (H : Gadget d c) (bar : Equiv.Perm (Fin d)) (U : Fin d → E →L[ℂ] E) :
    zigzag H bar U = ∑ i, tensorOp (H.mat * elementary i (bar i) * H.mat) (U i) := by
  ext x : 1
  ext a : 1
  have hR : (∑ i, tensorOp (H.mat * elementary i (bar i) * H.mat) (U i)) x a =
      ∑ i, (tensorOp (H.mat * elementary i (bar i) * H.mat) (U i) x) a := by
    simp [ContinuousLinearMap.sum_apply]
  rw [hR]
  simp only [ZigZagStrong.Dev.PT.tensorOp_apply_apply]
  show (tensorOp H.mat (ContinuousLinearMap.id ℂ E) (rotation bar U (tensorOp H.mat (ContinuousLinearMap.id ℂ E) x))) a = _
  rw [ZigZagStrong.Dev.PT.tensorOp_apply_apply]
  simp only [rotation_apply, ZigZagStrong.Dev.PT.tensorOp_apply_apply, ContinuousLinearMap.id_apply, map_sum, map_smul, Finset.smul_sum, smul_smul]
  rw [← Equiv.sum_comp bar]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ => ?_
  rw [mul_elementary_mul]
  simp

theorem emb_apply {d n : ℕ} (x : Clouds d (OnesPerp n)) (i : Fin d) :
    (newEmbedding d n x) i = ((x i : OnesPerp n) : EuclideanSpace ℂ (Fin n)) := rfl

theorem adjoint_emb_comp {d n : ℕ} (y : Clouds d (OnesPerp n)) :
    ContinuousLinearMap.adjoint (newEmbedding d n) (newEmbedding d n y) = y := by
  apply ext_inner_left ℂ
  intro u
  rw [ContinuousLinearMap.adjoint_inner_right]
  simp only [PiLp.inner_apply, emb_apply, Submodule.coe_inner]

theorem emb_tensorOp {d n : ℕ} (A : Matrix (Fin d) (Fin d) ℂ)
    (T' : OnesPerp n →L[ℂ] OnesPerp n) (T : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))
    (hT : ∀ x : OnesPerp n, ((T' x : OnesPerp n) : EuclideanSpace ℂ (Fin n)) = T (x : EuclideanSpace ℂ (Fin n)))
    (x : Clouds d (OnesPerp n)) :
    newEmbedding d n (tensorOp A T' x) = tensorOp A T (newEmbedding d n x) := by
  ext a : 1
  rw [emb_apply, ZigZagStrong.Dev.PT.tensorOp_apply_apply, ZigZagStrong.Dev.PT.tensorOp_apply_apply]
  simp [emb_apply, hT]

theorem newAdj_eq {d c n : ℕ} (H : Gadget d c) (bar : Equiv.Perm (Fin d))
    (σ : Fin d → Equiv.Perm (Fin n)) :
    newAdj H bar σ = zigzag H bar (fun i => permOpPerp (σ i)) := by
  ext1 y
  have h1 : newEmbedding d n (zigzag H bar (fun i => permOpPerp (σ i)) y) =
      zigzag H bar (fun i => StrongConv.permOp (σ i)) (newEmbedding d n y) := by
    rw [zigzag_eq_sum, zigzag_eq_sum]
    simp only [ContinuousLinearMap.sum_apply]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact emb_tensorOp _ _ _ (fun x => rfl) y
  show ContinuousLinearMap.adjoint (newEmbedding d n)
      (zigzag H bar (fun i => StrongConv.permOp (σ i)) (newEmbedding d n y)) = _
  rw [← h1, adjoint_emb_comp]
end ZigZagStrong.Dev.Eff
end
end

section
set_option autoImplicit false
noncomputable section

namespace ZigZagStrong.Dev.Eff
open StrongConv ZigZagStrong.ZigZag

def letterIdx (r : ℕ) (i : Fin (2*r)) : Fin r ⊕ Fin r :=
  if h : i.val < r then Sum.inl ⟨i.val, h⟩ else Sum.inr ⟨2*r-1-i.val, by omega⟩

theorem letterIdx_injective (r : ℕ) : Function.Injective (letterIdx r) := by
  intro i j h
  have hi := i.isLt
  have hj := j.isLt
  unfold letterIdx at h
  apply Fin.ext
  split_ifs at h <;> simp at h <;> omega

def wordIdx (r : ℕ) (i : Fin (2*r)) : FreeMonoid (Fin r ⊕ Fin r) := FreeMonoid.of (letterIdx r i)

def coefIdx {r c : ℕ} (H : Gadget (2*r) c) (i : Fin (2*r)) : Matrix (Fin (2*r)) (Fin (2*r)) ℂ :=
  H.mat * elementary i (Fin.revPerm i) * H.mat

def Pz {r c : ℕ} (H : Gadget (2*r) c) : NCPoly (2*r) r :=
  ∑ i, Finsupp.single (wordIdx r i) (coefIdx H i)

theorem eval_Pz {r c : ℕ} (H : Gadget (2*r) c) {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (U : Fin r → E →L[ℂ] E) :
    (Pz H).eval U = ∑ i, tensorOp (coefIdx H i) (letterOp U (letterIdx r i)) := by
  unfold NCPoly.eval
  change (Pz H).sum (fun w A => tensorOp A (wordOp U w)) = _
  unfold Pz
  rw [← Finsupp.sum_finsetSum_index (h := fun (w : FreeMonoid (Fin r ⊕ Fin r)) (A : Matrix (Fin (2*r)) (Fin (2*r)) ℂ) =>
    tensorOp A (wordOp U w)) (fun _ => tensorOp_zero_left _) (fun _ _ _ => tensorOp_add_left _ _ _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finsupp.sum_single_index (tensorOp_zero_left _)]
  simp [wordIdx, wordOp]
end ZigZagStrong.Dev.Eff
end
end

section
set_option autoImplicit false
noncomputable section

namespace ZigZagStrong.Dev.Eff
open StrongConv ZigZagStrong.ZigZag

theorem leftReg_apply' {d : ℕ} (g : FreeGroup (Fin d)) (f : L2Free d) (x : FreeGroup (Fin d)) :
    (leftReg g f) x = f (g⁻¹ * x) := rfl

theorem star_leftReg {d : ℕ} (g : FreeGroup (Fin d)) : star (leftReg g) = leftReg g⁻¹ := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro f h
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  simp only [leftReg_apply']
  conv_rhs => rw [← (Equiv.mulLeft g).tsum_eq]
  refine tsum_congr fun x => ?_
  simp

theorem permOpPerp_ports {r n : ℕ} (σ : Fin r → Equiv.Perm (Fin n)) (i : Fin (2*r)) :
    permOpPerp (permutationPorts σ i) = letterOp (sModel σ) (letterIdx r i) := by
  unfold permutationPorts letterIdx
  split_ifs with h
  · rfl
  · show _ = star (permOpPerp _)
    rw [ZigZagStrong.Dev.PT.star_permOpPerp]

theorem leftReg_gen {r : ℕ} (i : Fin (2*r)) :
    leftReg (permutationGenerator i) = letterOp (sLimit r) (letterIdx r i) := by
  unfold permutationGenerator letterIdx
  split_ifs with h
  · rfl
  · show _ = star (leftReg _)
    rw [star_leftReg]

theorem permutationNew_eq {r c n : ℕ} (H : Gadget (2*r) c) (σ : Fin r → Equiv.Perm (Fin n)) :
    permutationNew H σ = (Pz H).eval (sModel σ) := by
  unfold permutationNew
  rw [newAdj_eq, zigzag_eq_sum, eval_Pz]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [permOpPerp_ports]
  rfl

theorem permutationLimit_eq {r c : ℕ} (H : Gadget (2*r) c) :
    permutationLimit H = (Pz H).eval (sLimit r) := by
  unfold permutationLimit
  rw [zigzag_eq_sum, eval_Pz]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [leftReg_gen]
  rfl
end ZigZagStrong.Dev.Eff
end
end

section
set_option autoImplicit false
noncomputable section

namespace ZigZagStrong.Dev.Eff
open StrongConv ZigZagStrong.ZigZag Matrix

theorem wordStar_of {d : ℕ} (a : Fin d ⊕ Fin d) :
    NCPoly.wordStar (FreeMonoid.of a) = FreeMonoid.of a.swap := by
  simp [NCPoly.wordStar, FreeMonoid.of, FreeMonoid.ofList]
  rfl

theorem wordStar_wordStar {d : ℕ} (w : FreeMonoid (Fin d ⊕ Fin d)) : NCPoly.wordStar (NCPoly.wordStar w) = w := by
  unfold NCPoly.wordStar
  simp [List.map_reverse, List.reverse_reverse, List.map_map, Function.comp_def]

theorem wordStar_wordIdx (r : ℕ) (i : Fin (2*r)) :
    NCPoly.wordStar (wordIdx r i) = wordIdx r (Fin.revPerm i) := by
  unfold wordIdx
  rw [wordStar_of]
  congr 1
  unfold letterIdx
  have hi := i.isLt
  by_cases h : i.val < r
  · have h' : ¬ (Fin.revPerm i).val < r := by simp [Fin.revPerm]; omega
    simp [h, h']
    rw [dif_neg (by omega)]
    apply congrArg Sum.inr
    apply Fin.ext
    simp
    omega
  · have h' : (Fin.revPerm i).val < r := by simp [Fin.revPerm]; omega
    simp [h, h']
    rw [dif_pos (by omega)]
    apply congrArg Sum.inl
    apply Fin.ext
    simp
    omega

theorem hmat_symm {d c : ℕ} (H : Gadget d c) (a b : Fin d) : H.mat a b = H.mat b a := by
  simp only [Gadget.mat]
  have := congrArg (fun A : Matrix (Fin d) (Fin d) ℕ => A b a) H.symmetric.eq
  simp only [Matrix.transpose_apply] at this
  rw [← this]

theorem coefIdx_star {r c : ℕ} (H : Gadget (2*r) c) (i : Fin (2*r)) :
    (coefIdx H i)ᴴ = coefIdx H (Fin.revPerm i) := by
  ext a b
  simp only [Matrix.conjTranspose_apply, coefIdx, mul_elementary_mul]
  have h1 : (Fin.revPerm (Fin.revPerm i)) = i := by ext; simp [Fin.revPerm]
  rw [h1]
  have hr : ∀ a b, star (H.mat a b) = H.mat a b := by
    intro a b; simp [Gadget.mat]
  rw [star_mul', hr, hr, hmat_symm H b, hmat_symm H i a]
  ring

open Classical in
theorem Pz_apply {r c : ℕ} (H : Gadget (2*r) c) (w : FreeMonoid (Fin r ⊕ Fin r)) :
    Pz H w = ∑ i, if wordIdx r i = w then coefIdx H i else 0 := by
  unfold Pz
  rw [Finsupp.finset_sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Finsupp.single_apply]

open Classical in
theorem isSelfAdjoint_Pz {r c : ℕ} (H : Gadget (2*r) c) : (Pz H).IsSelfAdjoint := by
  intro w
  rw [Pz_apply, Pz_apply, ← Equiv.sum_comp Fin.revPerm, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : wordIdx r (Fin.revPerm j) = NCPoly.wordStar (wordIdx r j) := (wordStar_wordIdx r j).symm
  have h2 : (wordIdx r (Fin.revPerm j) = NCPoly.wordStar w) ↔ (wordIdx r j = w) := by
    rw [h1]
    constructor
    · intro h
      have := congrArg NCPoly.wordStar h
      rwa [wordStar_wordStar, wordStar_wordStar] at this
    · intro h; rw [h]
  by_cases h : wordIdx r j = w
  · rw [if_pos (h2.mpr h), if_pos h, ← coefIdx_star]
  · rw [if_neg (fun h' => h (h2.mp h')), if_neg h]; simp

open Classical in
theorem support_Pz {r c : ℕ} (H : Gadget (2*r) c) (w : FreeMonoid (Fin r ⊕ Fin r))
    (hw : w ∈ (Pz H).support) : ∃ i, wordIdx r i = w := by
  rw [Finsupp.mem_support_iff, Pz_apply] at hw
  by_contra hne
  push Not at hne
  apply hw
  exact Finset.sum_eq_zero fun i _ => if_neg (hne i)

theorem degree_Pz_le {r c : ℕ} (H : Gadget (2*r) c) : (Pz H).degree ≤ 1 := by
  unfold NCPoly.degree
  refine Finset.sup_le fun w hw => ?_
  obtain ⟨i, rfl⟩ := support_Pz H w hw
  simp [wordIdx]

open Classical in
theorem Pz_wordIdx {r c : ℕ} (H : Gadget (2*r) c) (i : Fin (2*r)) : Pz H (wordIdx r i) = coefIdx H i := by
  rw [Pz_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    rw [if_neg]
    intro h
    exact hj (letterIdx_injective r (FreeMonoid.of_injective h))
  · simp
end ZigZagStrong.Dev.Eff
end
end

section
set_option autoImplicit false
noncomputable section

namespace ZigZagStrong.Dev.Eff
open StrongConv ZigZagStrong.ZigZag Matrix

theorem norm_elementary_le {d : ℕ} (i j : Fin d) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (elementary i j)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  have h : Matrix.toEuclideanCLM (𝕜 := ℂ) (elementary i j) x = WithLp.toLp 2 (Pi.single j (x i)) := by
    ext a
    simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, elementary]
    by_cases ha : a = j
    · subst ha; simp
    · simp [ha]
  have h2 : ‖(WithLp.toLp 2 (Pi.single j (x i)) : EuclideanSpace ℂ (Fin d))‖ = ‖x i‖ :=
    EuclideanSpace.norm_single j (x i)
  rw [h, one_mul, h2]
  exact PiLp.norm_apply_le x i

theorem norm_hmat_le {d c : ℕ} (H : Gadget d c) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) H.mat‖ ≤ c := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Nat.cast_nonneg _) fun x => ?_
  set h : Fin d → Fin d → ℝ := fun a b => (H.edges a b : ℝ) with hh
  have hrow : ∀ a, ∑ b, h a b = c := fun a => by
    simp only [hh]; exact_mod_cast H.regular a
  have hcol : ∀ b, ∑ a, h a b = c := fun b => by
    simp only [hh]
    rw [← Nat.cast_sum]
    have : ∀ a, H.edges a b = H.edges b a := fun a => by
      have := congrArg (fun A : Matrix (Fin d) (Fin d) ℕ => A b a) H.symmetric.eq
      simpa using this
    simp only [this]; exact_mod_cast H.regular b
  have hnn : ∀ a b, 0 ≤ h a b := fun a b => Nat.cast_nonneg _
  have hy : ∀ a, ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) H.mat x) a‖ ≤ ∑ b, h a b * ‖x b‖ := by
    intro a
    simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
    rw [norm_mul]
    simp [hh, Gadget.mat]
  have hcs : ∀ a, (∑ b, h a b * ‖x b‖) ^ 2 ≤ c * ∑ b, h a b * ‖x b‖ ^ 2 := by
    intro a
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun b => Real.sqrt (h a b)) (fun b => Real.sqrt (h a b) * ‖x b‖)
    simp only [mul_pow, Real.sq_sqrt (hnn a _)] at this
    have e1 : ∑ b, Real.sqrt (h a b) * (Real.sqrt (h a b) * ‖x b‖) = ∑ b, h a b * ‖x b‖ := by
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← mul_assoc, Real.mul_self_sqrt (hnn a b)]
    have e2 : ∑ b, h a b = c := hrow a
    rw [e1] at this
    simp only [Real.sq_sqrt (hnn a _)] at this
    rw [e2] at this
    exact this
  have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) H.mat x‖ ^ 2 ≤ (c * ‖x‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    calc ∑ a, ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) H.mat x) a‖ ^ 2
        ≤ ∑ a, (∑ b, h a b * ‖x b‖) ^ 2 :=
          Finset.sum_le_sum fun a _ => pow_le_pow_left₀ (norm_nonneg _) (hy a) 2
      _ ≤ ∑ a, c * ∑ b, h a b * ‖x b‖ ^ 2 := Finset.sum_le_sum fun a _ => hcs a
      _ = ∑ b, (c : ℝ) ^ 2 * ‖x b‖ ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          simp only [← Finset.sum_mul, hcol]
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun b _ => by ring
  exact le_of_sq_le_sq hsq (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))

open Classical in
theorem coefficientNorm_Pz_le {r c : ℕ} (H : Gadget (2*r) c) :
    coefficientNorm (Pz H) ≤ (2 * r : ℝ) * (c : ℝ) ^ 2 := by
  unfold coefficientNorm
  have hsub : (Pz H).support ⊆ Finset.univ.image (wordIdx r) := by
    intro w hw
    obtain ⟨i, hi⟩ := support_Pz H w hw
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩
  have hinj : Function.Injective (wordIdx r) := fun a b h =>
    letterIdx_injective r (FreeMonoid.of_injective h)
  calc ∑ w ∈ (Pz H).support, ‖Matrix.toEuclideanCLM (𝕜 := ℂ) ((Pz H) w)‖
      ≤ ∑ w ∈ Finset.univ.image (wordIdx r), ‖Matrix.toEuclideanCLM (𝕜 := ℂ) ((Pz H) w)‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => norm_nonneg _)
    _ = ∑ i, ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (coefIdx H i)‖ := by
        rw [Finset.sum_image (fun a _ b _ h => hinj h)]
        simp only [Pz_wordIdx]
    _ ≤ ∑ _i : Fin (2*r), (c : ℝ) ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        unfold coefIdx
        rw [map_mul, map_mul]
        calc _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) H.mat * Matrix.toEuclideanCLM (𝕜 := ℂ) (elementary i (Fin.revPerm i))‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) H.mat‖ := norm_mul_le _ _
          _ ≤ (‖Matrix.toEuclideanCLM (𝕜 := ℂ) H.mat‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (elementary i (Fin.revPerm i))‖) * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) H.mat‖ :=
              mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
          _ ≤ ((c : ℝ) * 1) * (c : ℝ) := by
              have h1 := norm_hmat_le H
              have h2 := norm_elementary_le i (Fin.revPerm i)
              gcongr
          _ = _ := by ring
    _ = _ := by simp
end ZigZagStrong.Dev.Eff
end
end

section
set_option autoImplicit false
noncomputable section

namespace ZigZagStrong.Dev.Eff
open StrongConv

theorem uprob_mono {X : Type*} [Fintype X] {E E' : X → Prop} (h : ∀ x, E x → E' x) :
    uniformProb E ≤ uniformProb E' := by
  classical
  unfold uniformProb
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card (fun x hx => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact h x hx)

theorem uprob_eq_zero {X : Type*} [Fintype X] {E : X → Prop} (h : ∀ x, ¬ E x) :
    uniformProb E = 0 := by
  classical
  unfold uniformProb
  simp [h]

end ZigZagStrong.Dev.Eff

namespace ZigZagStrong.ZigZag
open Filter MeasureTheory
open scoped BigOperators Topology

theorem chk_effective_spectral_convergence  : ∃ C : ℝ, 0 < C ∧
  ∀ r c : ℕ, 2 ≤ r → ∀ H : Gadget (2*r) c,
    (∀ n : ℕ, ∀ ε : ℝ, 0 < ε →
      StrongConv.uniformProb (fun σ : Fin r → Equiv.Perm (Fin n) =>
        ‖permutationLimit H‖ + ε ≤ ‖permutationNew H σ‖) ≤
        C * ((2*r : ℝ) / n) * ((2*r : ℝ) * (c : ℝ)^2 * Real.log r / ε)^8 *
          max 0 (Real.log (Real.exp 1 * (2*r : ℝ) * (c : ℝ)^2 / ε))) ∧
    (∃ C_H : ℝ, 0 < C_H ∧ ∀ n : ℕ, ∀ ε : ℝ, 0 < ε →
      StrongConv.uniformProb (fun σ : Fin r → Equiv.Perm (Fin n) =>
        ‖permutationLimit H‖ + ε ≤ ‖permutationNew H σ‖) ≤ C_H / ((n : ℝ) * ε^9)) := by
  obtain ⟨C₁, hC₁pos, hC₁⟩ := ZigZagStrong.ZigZag.polynomial_tail
  refine ⟨1024 * C₁, by positivity, ?_⟩
  intro r c hr H
  set P := ZigZagStrong.Dev.Eff.Pz H with hP
  set K : ℝ := (2 * r : ℝ) * (c : ℝ) ^ 2 with hK
  set cn := coefficientNorm P with hcn
  have hcnK : cn ≤ K := ZigZagStrong.Dev.Eff.coefficientNorm_Pz_le H
  have hrlog : 0 ≤ Real.log r := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ r))
  have hK0 : 0 ≤ K := by positivity
  have hdeg : (P.degree : ℝ) ≤ 1 := by exact_mod_cast ZigZagStrong.Dev.Eff.degree_Pz_le H
  have hdeg0 : (0 : ℝ) ≤ P.degree := Nat.cast_nonneg _
  have hA : ∀ n : ℕ, ∀ ε : ℝ, 0 < ε →
      StrongConv.uniformProb (fun σ : Fin r → Equiv.Perm (Fin n) =>
        ‖permutationLimit H‖ + ε ≤ ‖permutationNew H σ‖) ≤
        1024 * C₁ * ((2*r : ℝ) / n) * ((2*r : ℝ) * (c : ℝ)^2 * Real.log r / ε)^8 *
          max 0 (Real.log (Real.exp 1 * (2*r : ℝ) * (c : ℝ)^2 / ε)) := by
    intro n ε hε
    have hmodel : ∀ σ : Fin r → Equiv.Perm (Fin n), ‖P.eval (StrongConv.sModel σ)‖ ≤ cn := by
      intro σ
      exact ZigZagStrong.Dev.PT.norm_eval_le_coeff P _ (fun i => ZigZagStrong.Dev.PT.sModel_unitary σ i)
    simp only [ZigZagStrong.Dev.Eff.permutationLimit_eq, ZigZagStrong.Dev.Eff.permutationNew_eq]
    have hekK : Real.exp 1 * (2*r : ℝ) * (c : ℝ)^2 = Real.exp 1 * K := by rw [hK]; ring
    rw [hekK]
    have ha : 0 ≤ (2 * r : ℝ) / n := by positivity
    have hb : 0 ≤ K * Real.log r / ε := by positivity
    have hrhs : 0 ≤ 1024 * C₁ * ((2*r : ℝ) / n) * ((2*r : ℝ) * (c : ℝ)^2 * Real.log r / ε)^8 *
          max 0 (Real.log (Real.exp 1 * K / ε)) := by positivity
    have hKK : (2*r : ℝ) * (c : ℝ)^2 * Real.log r / ε = K * Real.log r / ε := by rw [hK]
    by_cases hcase : ε / 2 < cn
    · have hε2 : 0 < ε / 2 := by positivity
      have hpt := hC₁ r (2*r) hr P (ZigZagStrong.Dev.Eff.isSelfAdjoint_Pz H) n (ε / 2) hε2 hcase
      have hmono : StrongConv.uniformProb (fun σ : Fin r → Equiv.Perm (Fin n) =>
          ‖P.eval (StrongConv.sLimit r)‖ + ε ≤ ‖P.eval (StrongConv.sModel σ)‖) ≤
          StrongConv.uniformProb (fun σ : Fin r → Equiv.Perm (Fin n) =>
          ‖P.eval (StrongConv.sLimit r)‖ + ε / 2 ≤ ‖P.eval (StrongConv.sModel σ)‖) :=
        ZigZagStrong.Dev.Eff.uprob_mono fun σ hσ => by linarith
      refine hmono.trans (hpt.trans ?_)
      rw [hKK]
      have hcast : (((2*r : ℕ) : ℝ)) = 2 * (r : ℝ) := by push_cast; ring
      rw [hcast]
      have hcn0 : 0 < cn := hε2.trans hcase
      have hK0' : 0 < K := lt_of_lt_of_le hcn0 hcnK
      have hB : cn * (P.degree : ℝ) * Real.log r / (ε / 2) ≤ 2 * (K * Real.log r / ε) := by
        rw [div_div_eq_mul_div]
        have h1 : cn * (P.degree : ℝ) ≤ K := by nlinarith
        calc cn * (P.degree : ℝ) * Real.log r * 2 / ε ≤ K * Real.log r * 2 / ε := by gcongr
          _ = _ := by ring
      have hB0 : 0 ≤ cn * (P.degree : ℝ) * Real.log r / (ε / 2) := by positivity
      have ht : (3 : ℝ) / 10 ≤ Real.log (Real.exp 1 * K / ε) := by
        have h1 : Real.exp 1 / 2 ≤ Real.exp 1 * K / ε := by
          rw [div_le_div_iff₀ (by norm_num) hε]
          nlinarith [Real.exp_pos 1]
        have h2 : Real.log (Real.exp 1 / 2) ≤ Real.log (Real.exp 1 * K / ε) :=
          Real.log_le_log (by positivity) h1
        rw [Real.log_div (Real.exp_pos 1).ne' (by norm_num), Real.log_exp] at h2
        have := Real.log_two_lt_d9
        linarith
      have hΛ : Real.log (Real.exp 1 * cn / (ε / 2)) ≤ 4 * Real.log (Real.exp 1 * K / ε) := by
        have h1 : Real.exp 1 * cn / (ε / 2) ≤ 2 * (Real.exp 1 * K / ε) := by
          rw [div_div_eq_mul_div]
          calc _ ≤ Real.exp 1 * K * 2 / ε := by gcongr
            _ = _ := by ring
        have hpos : 0 < Real.exp 1 * cn / (ε / 2) := by positivity
        calc _ ≤ Real.log (2 * (Real.exp 1 * K / ε)) := Real.log_le_log hpos h1
          _ = Real.log 2 + Real.log (Real.exp 1 * K / ε) := by
              rw [Real.log_mul (by norm_num) (by positivity)]
          _ ≤ _ := by
              have := Real.log_two_lt_d9
              linarith
      rw [max_eq_right (by linarith)]
      have hpow : (cn * (P.degree : ℝ) * Real.log r / (ε / 2)) ^ 8 ≤ (2 * (K * Real.log r / ε)) ^ 8 :=
        pow_le_pow_left₀ hB0 hB 8
      have ht0 : 0 ≤ Real.log (Real.exp 1 * K / ε) := by linarith
      calc C₁ * (2 * (r:ℝ) / n) * (cn * (P.degree : ℝ) * Real.log r / (ε / 2)) ^ 8 * Real.log (Real.exp 1 * cn / (ε / 2))
          ≤ C₁ * (2 * (r:ℝ) / n) * (cn * (P.degree : ℝ) * Real.log r / (ε / 2)) ^ 8 * (4 * Real.log (Real.exp 1 * K / ε)) := by
            gcongr
        _ ≤ C₁ * (2 * (r:ℝ) / n) * (2 * (K * Real.log r / ε)) ^ 8 * (4 * Real.log (Real.exp 1 * K / ε)) := by
            gcongr
        _ = _ := by ring
    · rw [ZigZagStrong.Dev.Eff.uprob_eq_zero]
      · exact hrhs
      · intro σ hσ
        have := hmodel σ
        have hL : 0 ≤ ‖P.eval (StrongConv.sLimit r)‖ := norm_nonneg _
        rw [not_lt] at hcase
        linarith
  refine ⟨hA, ?_⟩
  set M : ℝ := 1024 * C₁ * (2 * r) * (K * Real.log r) ^ 8 * (Real.exp 1 * K) with hM
  have hM0 : 0 ≤ M := by positivity
  refine ⟨M + 1, by positivity, ?_⟩
  intro n ε hε
  refine (hA n ε hε).trans ?_
  have hekK : Real.exp 1 * (2*r : ℝ) * (c : ℝ)^2 = Real.exp 1 * K := by rw [hK]; ring
  rw [hekK]
  have hKK : (2*r : ℝ) * (c : ℝ)^2 * Real.log r / ε = K * Real.log r / ε := by rw [hK]
  rw [hKK]
  have hmax : max 0 (Real.log (Real.exp 1 * K / ε)) ≤ Real.exp 1 * K / ε := by
    refine max_le (by positivity) (Real.log_le_self (by positivity))
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h1 : 1024 * C₁ * ((2 * r : ℝ) / n) * (K * Real.log r / ε) ^ 8 *
        max 0 (Real.log (Real.exp 1 * K / ε)) ≤
        1024 * C₁ * ((2 * r : ℝ) / n) * (K * Real.log r / ε) ^ 8 * (Real.exp 1 * K / ε) := by
      gcongr
    refine h1.trans ?_
    have h2 : 1024 * C₁ * ((2 * r : ℝ) / n) * (K * Real.log r / ε) ^ 8 * (Real.exp 1 * K / ε) =
        M / ((n : ℝ) * ε ^ 9) := by
      rw [hM]; field_simp
    rw [h2]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
end ZigZagStrong.ZigZag
end
end

theorem solution : type_of% @ZigZagStrong.ZigZag.chk_effective_spectral_convergence := @ZigZagStrong.ZigZag.chk_effective_spectral_convergence
