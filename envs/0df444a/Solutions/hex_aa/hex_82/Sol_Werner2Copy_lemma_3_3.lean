-- Prove2me | solution 1 for Werner2Copy.lemma_3_3
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-16T16:54:45.203114+00:00
-- url     : https://prove2.me/submissions/360e0873-3281-4e4e-9606-59b76df9858a

import Mathlib
import Definitions.hex_d3.hex_40.Def_WernerTwoCopy_Inner
import Definitions.hex_f3.hex_ed.Def_Werner2Copy_FourFactor
import Definitions.hex_58.hex_48.Def_Werner2Copy_QV

open Matrix WernerTwoCopy Werner2Copy
open scoped ComplexOrder
noncomputable section
namespace WProject

variable {d : ℕ}
abbrev Idx (d : ℕ) := Fin d × Fin d
abbrev Grid (d : ℕ) := Idx d × Idx d

private def rFlip : Grid d ≃ Grid d where
  toFun p := ((p.2.1, p.1.2), (p.1.1, p.2.2))
  invFun p := ((p.2.1, p.1.2), (p.1.1, p.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

private def cFlip : Grid d ≃ Grid d where
  toFun p := ((p.1.1, p.2.2), (p.2.1, p.1.2))
  invFun p := ((p.1.1, p.2.2), (p.2.1, p.1.2))
  left_inv _ := rfl
  right_inv _ := rfl

lemma projected (v ψ : V4 d) :
    star (Qproj v) ⬝ᵥ Qproj ψ = star v ⬝ᵥ Qproj ψ := by
  let g (p : Grid d) := star (v p) * Qproj ψ p
  calc
    _ = ∑ p, (g p + g ((Equiv.prodComm _ _) p) + g (rFlip p) + g (cFlip p)) / 4 := by
      refine Finset.sum_congr rfl ?_
      rintro ⟨⟨a,b⟩,c,e⟩ -
      simp only [g, Pi.star_apply, Qproj, projA13, projA24, flip13, flip24, Pi.smul_apply,
        Pi.sub_apply, smul_eq_mul, Equiv.prodComm_apply, Prod.swap_prod_mk, rFlip, cFlip,
        Equiv.coe_fn_mk, Complex.star_def, map_mul, map_div₀, map_one, map_ofNat, map_sub]
      ring
    _ = _ := by
      rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_add_distrib, Equiv.sum_comp, Equiv.sum_comp, Equiv.sum_comp]
      change _ = ∑ p, g p
      ring

end WProject
end

open Matrix Werner2Copy
open scoped Matrix ComplexOrder

noncomputable section
namespace WKernel
variable {d : ℕ}

theorem uv (V W : KSp d) (i j : Fin 2) :
    ((UV V)ᴴ * UV W) i j = trace ((V i)ᴴ * W j) := by
  simp only [UV, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type]
  exact Finset.sum_comm

theorem orth (V : KSp d) (h : IsHSOrthonormal V) : (UV V)ᴴ * UV V = 1 := by
  apply Matrix.ext
  intro i j
  rw [uv, h, Matrix.one_apply]

theorem uv_trace (V W : KSp d) : trace ((UV V)ᴴ * UV W) = innerK V W := by
  unfold Matrix.trace
  simp only [Matrix.diag_apply, uv, innerK]

theorem adj (V W Z : KSp d) : innerK (SOp V W) Z = innerK W (SOpAdj V Z) := by
  unfold innerK
  rw [Fin.sum_univ_two]
  change trace ((∑ i, (V i)ᴴ * W i)ᴴ * Z 0) + trace ((∑ i, W i * (V i)ᴴ)ᴴ * Z 1) = _
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.sum_mul, Matrix.trace_sum, SOpAdj, Matrix.mul_add, Matrix.trace_add, Finset.sum_add_distrib]
  congr 1
  · simp only [Matrix.mul_assoc]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle (W i)ᴴ (Z 1) (V i)]

def G (R S V W : KSp d) : ℂ :=
  (1 / 4 : ℂ) * (trace ((UV R)ᴴ * UV V) * trace ((UV S)ᴴ * UV W) +
    trace ((UV R)ᴴ * UV W * ((UV S)ᴴ * UV V)) - innerK (SOp V R) (SOp S W))

private lemma s_expand (R S V W : KSp d) :
    innerK (SOp V R) (SOp S W) = ∑ i, ∑ j,
      (trace ((R i)ᴴ * W j * (S j)ᴴ * V i) + trace ((R i)ᴴ * V i * (S j)ᴴ * W j)) := by
  unfold innerK
  rw [Fin.sum_univ_two]
  change trace ((∑ i, (V i)ᴴ * R i)ᴴ * (∑ j, (S j)ᴴ * W j)) +
    trace ((∑ i, R i * (V i)ᴴ)ᴴ * (∑ j, W j * (S j)ᴴ)) = _
  rw [add_comm]
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.sum_mul, Matrix.mul_sum, Matrix.trace_sum, ← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.trace_mul_cycle ((R i)ᴴ * W j) (S j)ᴴ (V i)]
  simp only [Matrix.mul_assoc]

def asVec (M : Matrix (Fin d) (Fin d) ℂ) : Fin d × Fin d → ℂ :=
  fun p => M p.1 p.2

lemma contract24 (X1 X2 Y1 Y2 : Matrix (Fin d) (Fin d) ℂ) :
    star (tensor (asVec X1) (asVec X2)) ⬝ᵥ flip24 (tensor (asVec Y1) (asVec Y2)) =
      trace (X1ᴴ * Y1 * X2ᴴ * Y2) := by
  rw [Matrix.mul_assoc (X1ᴴ * Y1) X2ᴴ Y2]
  simp only [dotProduct, Pi.star_apply, tensor, flip24, asVec, Fintype.sum_prod_type,
    star_mul, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Finset.sum_mul_sum]
  conv_rhs =>
    enter [2, b]
    rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun c _ => ?_
  ring

lemma contract (X1 X2 Y1 Y2 : Matrix (Fin d) (Fin d) ℂ) :
    star (tensor (asVec X1) (asVec X2)) ⬝ᵥ tensor (asVec Y1) (asVec Y2) =
      trace (X1ᴴ * Y1) * trace (X2ᴴ * Y2) := by
  have e (X Y : Matrix (Fin d) (Fin d) ℂ) :
      trace (Xᴴ * Y) = star (asVec X) ⬝ᵥ asVec Y := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      dotProduct, Pi.star_apply, asVec, Fintype.sum_prod_type]
    exact Finset.sum_comm
  rw [e, e]
  unfold dotProduct
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.star_apply, tensor, star_mul]
  ring

def block (R S : KSp d) (i j : Fin 2) : V4 d :=
  Qproj (tensor (asVec (R i)) (asVec (S j)))

lemma block_symm (R S : KSp d) (i j : Fin 2) : block R S i j = block S R j i := by
  funext p
  rcases p with ⟨⟨a,b⟩,c,e⟩
  simp only [block, Qproj, projA13, projA24, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, flip13,
    flip24, tensor]
  ring

lemma block_inner (R S V W : KSp d) (i j : Fin 2) :
    star (block R S i j) ⬝ᵥ block V W i j =
    (1 / 4 : ℂ) * (trace ((R i)ᴴ * V i) * trace ((S j)ᴴ * W j) +
      trace ((R i)ᴴ * W j) * trace ((S j)ᴴ * V i) -
      (trace ((R i)ᴴ * W j * (S j)ᴴ * V i) + trace ((R i)ᴴ * V i * (S j)ᴴ * W j))) := by
  have h (x y : Fin d × Fin d → ℂ) : Qproj (tensor x y) =
      (1 / 4 : ℂ) • ((tensor x y + tensor y x) -
        (flip24 (tensor y x) + flip24 (tensor x y))) := by
    funext p
    rcases p with ⟨⟨a,b⟩,c,e⟩
    simp only [Qproj, projA13, projA24, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, flip13,
      flip24, Pi.add_apply, tensor]
    ring
  unfold block
  rw [WProject.projected, h, dotProduct_smul, smul_eq_mul, dotProduct_sub, dotProduct_add,
    dotProduct_add, contract, contract, contract24, contract24]

lemma blocks (R S V W : KSp d) :
    (∑ i, ∑ j, star (block R S i j) ⬝ᵥ block V W i j) = G R S V W := by
  have hp : trace ((UV R)ᴴ * UV W * ((UV S)ᴴ * UV V)) =
      ∑ i, ∑ j, trace ((R i)ᴴ * W j) * trace ((S j)ᴴ * V i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    simp only [uv]
  rw [G, hp, s_expand, uv_trace, uv_trace, innerK, innerK, Finset.sum_mul_sum]
  simp only [block_inner, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]

lemma Gswap (R S V W : KSp d) : G R S V W = G S R W V := by
  rw [← blocks, ← blocks, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [block_symm R S, block_symm V W]

private def pack (f : Fin 2 → Fin 2 → V4 d) (ξ : Fin 2 × Fin 2 → ℂ) : V4 d :=
  ∑ i, ∑ j, ξ (i,j) • f i j

private lemma qpack (V W : KSp d) (ξ : Fin 2 × Fin 2 → ℂ) :
    Qproj (Matrix.kronecker (UV V) (UV W) *ᵥ ξ) = pack (block V W) ξ := by
  funext p
  rcases p with ⟨⟨a,b⟩,c,e⟩
  simp only [pack, block, Qproj, projA13, projA24, Pi.smul_apply, smul_eq_mul, Pi.sub_apply,
    flip13, flip24, tensor, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker, Matrix.kroneckerMap_apply,
    UV, asVec, Finset.sum_apply, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma qv_pack (V : KSp d) : QV V = pack (block V V) := by
  funext ξ
  exact qpack V V ξ

private lemma dq_pack (V W : KSp d) :
    DQ V W = pack (fun i j => block V W i j + block W V i j) := by
  have h (u v : V4 d) : Qproj (u + v) = Qproj u + Qproj v := by
    funext p
    simp only [Qproj, projA13, projA24, flip13, flip24, Pi.smul_apply, smul_eq_mul, Pi.sub_apply,
      Pi.add_apply]
    ring
  funext ξ
  unfold DQ
  rw [Matrix.add_mulVec, h, qpack, qpack, add_comm]
  simp only [pack, smul_add, Finset.sum_add_distrib]

private lemma pack0 (f : Fin 2 → Fin 2 → V4 d) : pack f (symBasis 0) = f 0 0 := by
  simp [pack, symBasis, Fin.sum_univ_two]

private lemma pack2 (f : Fin 2 → Fin 2 → V4 d) : pack f (symBasis 2) = f 1 1 := by
  simp [pack, symBasis, Fin.sum_univ_two]

private lemma pack1 (f : Fin 2 → Fin 2 → V4 d) (hf : f 1 0 = f 0 1) :
    pack f (symBasis 1) = (Real.sqrt 2 : ℂ) • f 0 1 := by
  have h : (Real.sqrt 2 : ℂ)⁻¹ + (Real.sqrt 2 : ℂ)⁻¹ = (Real.sqrt 2 : ℂ) := by
    have hp : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by norm_cast; norm_num
    have hn : (Real.sqrt 2 : ℂ) ≠ 0 := by positivity
    field_simp
    linear_combination -hp
  simp [pack, symBasis, Fin.sum_univ_two, hf, ← add_smul, h]

private lemma pack_inner (f g : Fin 2 → Fin 2 → V4 d)
    (hf : f 1 0 = f 0 1) (hg : g 1 0 = g 0 1) :
    hsInnerSym (pack f) (pack g) = ∑ i, ∑ j, star (f i j) ⬝ᵥ g i j := by
  have hp : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by norm_cast; norm_num
  rw [hsInnerSym, Fin.sum_univ_three, pack0, pack0, pack2, pack2, pack1 f hf, pack1 g hg,
    star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    Complex.star_def, Complex.conj_ofReal, ← mul_assoc, ← sq, hp]
  simp only [Fin.sum_univ_two, hf, hg]
  ring

private lemma mixed_symm (V W : KSp d) :
    block V W 1 0 + block W V 1 0 = block V W 0 1 + block W V 0 1 := by
  rw [block_symm V W 1 0, block_symm W V 1 0, add_comm]

theorem dd (V W : KSp d) :
    hsInnerSym (DQ V W) (DQ V W) = 2 * (G V W V W + G W V V W) := by
  rw [dq_pack, pack_inner _ _ (mixed_symm V W) (mixed_symm V W)]
  simp only [star_add, add_dotProduct, dotProduct_add, Finset.sum_add_distrib, blocks]
  rw [Gswap V W W V, Gswap W V W V]
  ring

theorem kernel (V V' : KSp d) : hsInnerSym (QV V) (QV V') =
    (1 / 4 : ℂ) * ((trace ((UV V)ᴴ * UV V')) ^ 2 + trace (((UV V)ᴴ * UV V') ^ 2) -
      innerK (SOp V' V) (SOp V V')) := by
  rw [qv_pack, qv_pack, pack_inner _ _ (block_symm V V 1 0) (block_symm V' V' 1 0), blocks,
    G, sq, sq]

theorem first (V V' W : KSp d) : hsInnerSym (QV V) (DQ V' W) =
    (1 / 2 : ℂ) * (trace ((UV V)ᴴ * UV V') * trace ((UV V)ᴴ * UV W) +
      trace ((UV V)ᴴ * UV V' * ((UV V)ᴴ * UV W)) - innerK (SOp V' V) (SOp V W)) := by
  rw [qv_pack, dq_pack, pack_inner _ _ (block_symm V V 1 0) (mixed_symm V' W)]
  simp only [dotProduct_add, Finset.sum_add_distrib, blocks]
  rw [Gswap V V W V', G, Matrix.trace_mul_comm ((UV V)ᴴ * UV W) ((UV V)ᴴ * UV V')]
  ring

end WKernel
end

open Matrix Werner2Copy WKernel
open scoped Matrix ComplexOrder


namespace FirstVariation
variable {d : ℕ}

lemma star_inner (V W : KSp d) : star (innerK V W) = innerK W V := by
  simp only [innerK, star_sum, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]

lemma inner_smul (c : ℂ) (V W : KSp d) :
    innerK (c • V) W = star c * innerK V W := by
  simp only [innerK, Pi.smul_apply, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.trace_smul,
    smul_eq_mul, Finset.mul_sum]

lemma inner_sub (V U W : KSp d) : innerK (V - U) W = innerK V W - innerK U W := by
  simp only [innerK, Pi.sub_apply, Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.trace_sub,
    Finset.sum_sub_distrib]

lemma g_pair (V W : KSp d) (h : innerK V W = 0) :
    innerK (gV V) W = (Real.sqrt 2 : ℂ)⁻¹ * innerK (SOp V V) (SOp V W) := by
  have e : innerK (SOpAdj V (SOp V V)) W = innerK (SOp V V) (SOp V W) := by
    rw [← star_inner, ← adj, star_inner]
  rw [gV, inner_smul, projPerp, inner_sub, projV, inner_smul, h, mul_zero, sub_zero, e]
  simp

end FirstVariation

theorem solution (d : ℕ) :
    (∀ V V' W : KSp d, hsInnerSym (QV V) (DQ V' W) =
      (1 / 2 : ℂ) * (trace ((UV V)ᴴ * UV V') * trace ((UV V)ᴴ * UV W) +
        trace ((UV V)ᴴ * UV V' * ((UV V)ᴴ * UV W)) - innerK (SOp V' V) (SOp V W))) ∧
    (∀ V W : KSp d, IsHSOrthonormal V → innerK V W = 0 →
      hsInnerSym (QV V) (DQ V W) = -((Real.sqrt 2 : ℂ))⁻¹ * innerK (gV V) W) := by
  refine ⟨WKernel.first, ?_⟩
  intro V W hV hw
  have hp : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by norm_cast; norm_num
  rw [WKernel.first, orth V hV, Matrix.one_mul, uv_trace, hw, mul_zero, add_zero, zero_sub,
    FirstVariation.g_pair V W hw, ← mul_assoc, neg_mul, ← sq, inv_pow, hp]
  ring
