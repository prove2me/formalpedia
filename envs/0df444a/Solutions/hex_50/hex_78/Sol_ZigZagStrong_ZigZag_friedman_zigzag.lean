-- Prove2me | solution 1 for ZigZagStrong.ZigZag.friedman_zigzag
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T03:55:33.892996+00:00
-- url     : https://prove2.me/submissions/e1288984-015d-451b-a1b1-e2fce747f414
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_51.hex_bc.Def_StrongConv
import Definitions.hex_ce.hex_80.Def_ZigZagStrong_ZigZag_Models
import Definitions.hex_00.hex_c5.Def_ZigZagStrong_ZigZag_Covers
import Theorems.hex_30.hex_7e.Thm_ZigZagStrong_ZigZag_spectral_convergence
import Theorems.hex_36.hex_82.Thm_ZigZagStrong_ZigZag_random_model_strong_convergence
import Theorems.hex_21.hex_ec.Thm_ZigZagStrong_ZigZag_sharp_edge_norm
import Theorems.hex_74.hex_9b.Thm_ZigZagStrong_ZigZag_trivial_and_tail_bounds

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

end ZigZagStrong.Dev.PT
end
end

section
set_option autoImplicit false
noncomputable section
namespace ZigZagStrong.Dev.PT
open StrongConv Matrix
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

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

end ZigZagStrong.Dev.Eff
end
end

section
set_option autoImplicit false
noncomputable section

namespace ZigZagStrong.Dev.Eff
open StrongConv ZigZagStrong.ZigZag Matrix

end ZigZagStrong.Dev.Eff
end
end

section
set_option autoImplicit false
noncomputable section

namespace ZigZagStrong.Dev.Eff
open StrongConv ZigZagStrong.ZigZag Matrix

end ZigZagStrong.Dev.Eff
end
end

section
set_option autoImplicit false
noncomputable section

namespace ZigZagStrong.Dev.Eff
open StrongConv

end ZigZagStrong.Dev.Eff

namespace ZigZagStrong.ZigZag
open Filter MeasureTheory
open scoped BigOperators Topology

end ZigZagStrong.ZigZag
end
end

section
set_option autoImplicit false
noncomputable section

namespace ZigZagStrong.Dev.G
open StrongConv ZigZagStrong.ZigZag

/-! ### Free group on r letters with 2r generators -/

theorem permutationGenerator_inv {r : ℕ} (i : Fin (2*r)) :
    permutationGenerator (Fin.revPerm i) = (permutationGenerator i)⁻¹ := by
  have hi := i.isLt
  unfold permutationGenerator
  by_cases h : i.val < r
  · have h' : ¬ (Fin.revPerm i).val < r := by simp [Fin.revPerm]; omega
    rw [dif_pos h, dif_neg h']
    simp [Fin.revPerm]
    congr 2
    omega
  · have h' : (Fin.revPerm i).val < r := by simp [Fin.revPerm]; omega
    rw [dif_neg h, dif_pos h']
    simp [Fin.revPerm]
    congr 1
    exact Fin.ext (by simp; omega)

theorem permutationGenerator_injective {r : ℕ} : Function.Injective (permutationGenerator (r := r)) := by
  intro i j hij
  let φ : FreeGroup (Fin r) →* Multiplicative (Fin r → ℤ) :=
    FreeGroup.lift (fun k => Multiplicative.ofAdd (Pi.single k 1))
  have h := congrArg φ hij
  have hi := i.isLt
  have hj := j.isLt
  unfold permutationGenerator at h
  apply Fin.ext
  split_ifs at h with h1 h2 h2
  · simp only [φ, map_inv, FreeGroup.lift_apply_of] at h
    have := congrFun (congrArg Multiplicative.toAdd h) ⟨i.val, h1⟩
    simp [Pi.single_apply] at this
    exact this
  · simp only [φ, map_inv, FreeGroup.lift_apply_of] at h
    have := congrFun (congrArg Multiplicative.toAdd h) ⟨i.val, h1⟩
    simp [Pi.single_apply] at this
    split_ifs at this <;> simp_all
  · simp only [φ, map_inv, FreeGroup.lift_apply_of] at h
    have := congrFun (congrArg Multiplicative.toAdd h) ⟨j.val, h2⟩
    simp [Pi.single_apply] at this
    split_ifs at this <;> simp_all
  · simp only [φ, map_inv, FreeGroup.lift_apply_of] at h
    have := congrFun (congrArg Multiplicative.toAdd (inv_inj.mp h)) ⟨2 * r - 1 - i.val, by omega⟩
    simp [Pi.single_apply] at this
    omega

theorem permutationGenerator_generates {r : ℕ} :
    Subgroup.closure (Set.range (permutationGenerator (r := r))) = ⊤ := by
  rw [eq_top_iff, ← FreeGroup.closure_range_of (Fin r)]
  apply Subgroup.closure_mono
  rintro _ ⟨k, rfl⟩
  refine ⟨⟨k.val, by omega⟩, ?_⟩
  simp [permutationGenerator, k.isLt]

def gensFree (r : ℕ) : Generators (FreeGroup (Fin r)) (2*r) where
  gen := permutationGenerator
  injective := permutationGenerator_injective
  generates := permutationGenerator_generates
  flip := Fin.revPerm
  flip_inv := permutationGenerator_inv
  flip_sq := fun i => by simp [Fin.revPerm]

theorem gensFree_pi {r n : ℕ} (σ : Fin r → Equiv.Perm (Fin n)) (i : Fin (2*r)) :
    (FreeGroup.lift σ) ((gensFree r).gen i) = permutationPorts σ i := by
  simp only [gensFree, permutationGenerator, permutationPorts]
  split_ifs <;> simp

/-! ### Free product of d copies of Z/2 -/

def invHom {n : ℕ} (σ : Equiv.Perm (Fin n)) (h : ∀ x, σ (σ x) = x) :
    Multiplicative (ZMod 2) →* Equiv.Perm (Fin n) where
  toFun x := if Multiplicative.toAdd x = 0 then 1 else σ
  map_one' := by simp
  map_mul' := by
    have hσ : σ * σ = 1 := Equiv.ext fun x => h x
    intro x y
    induction x using Multiplicative.rec with | ofAdd a => ?_
    induction y using Multiplicative.rec with | ofAdd b => ?_
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    have hz : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    rcases hz a with rfl | rfl <;> rcases hz b with rfl | rfl <;> simp [hσ, h11]

def piInv {d n : ℕ} (τ : Fin d → Equiv.Perm (Fin n)) (h : ∀ i x, τ i (τ i x) = x) :
    FreeInvolutions d →* Equiv.Perm (Fin n) :=
  Monoid.CoprodI.lift (fun i => invHom (τ i) (h i))

theorem piInv_gen {d n : ℕ} (τ : Fin d → Equiv.Perm (Fin n)) (h : ∀ i x, τ i (τ i x) = x) (i : Fin d) :
    piInv τ h (involutionGenerator i) = τ i := by
  simp [piInv, involutionGenerator, invHom]

theorem involutionGenerator_inv {d : ℕ} (i : Fin d) :
    (involutionGenerator i)⁻¹ = involutionGenerator i := by
  unfold involutionGenerator
  rw [← map_inv]
  congr 1

theorem involutionGenerator_injective {d : ℕ} : Function.Injective (involutionGenerator (d := d)) := by
  intro i j hij
  let φ : FreeInvolutions d →* Multiplicative (Fin d → ZMod 2) :=
    Monoid.CoprodI.lift (fun k => (AddMonoidHom.toMultiplicative
      (AddMonoidHom.single (fun _ : Fin d => ZMod 2) k)))
  have h := congrArg φ hij
  simp only [φ, involutionGenerator, Monoid.CoprodI.lift_of] at h
  have := congrFun (congrArg Multiplicative.toAdd h) i
  simp [Pi.single_apply] at this
  by_contra hne
  simp [hne] at this


theorem involutionGenerator_generates {d : ℕ} :
    Subgroup.closure (Set.range (involutionGenerator (d := d))) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  refine Monoid.CoprodI.induction_on x (Subgroup.one_mem _) ?_ (fun a b ha hb => Subgroup.mul_mem _ ha hb)
  intro i m
  have hz : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  induction m using Multiplicative.rec with | ofAdd a => ?_
  rcases hz a with rfl | rfl
  · simp [Subgroup.one_mem]
  · exact Subgroup.subset_closure ⟨i, rfl⟩

def gensInv (d : ℕ) : Generators (FreeInvolutions d) d where
  gen := involutionGenerator
  injective := involutionGenerator_injective
  generates := involutionGenerator_generates
  flip := Equiv.refl _
  flip_inv := fun i => (involutionGenerator_inv i).symm
  flip_sq := fun i => rfl

end ZigZagStrong.Dev.G
end
end

section
set_option autoImplicit false
noncomputable section

namespace ZigZagStrong.Dev.S
open StrongConv ZigZagStrong.ZigZag Matrix
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem tensorOp_star_general {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (T : E →L[ℂ] E) :
    star (tensorOp A T) = tensorOp Aᴴ (star T) := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  simp only [PiLp.inner_apply, ZigZagStrong.Dev.PT.tensorOp_apply_apply, sum_inner, inner_sum,
    inner_smul_left, inner_smul_right, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
  simp [mul_comm]

theorem elem_star {d : ℕ} (i j : Fin d) : (elementary i j)ᴴ = elementary j i := by
  ext a b
  simp [elementary, Matrix.conjTranspose_apply, and_comm]

theorem coef_star {d c : ℕ} (H : Gadget d c) (i j : Fin d) :
    (H.mat * elementary i j * H.mat)ᴴ = H.mat * elementary j i * H.mat := by
  have hH : H.matᴴ = H.mat := by
    ext a b
    simp [Matrix.conjTranspose_apply, Gadget.mat]
    have := congrArg (fun A : Matrix (Fin d) (Fin d) ℕ => A a b) H.symmetric.eq
    simpa using this
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hH, elem_star]
  rw [Matrix.mul_assoc]

theorem star_zigzag {d c : ℕ} (H : Gadget d c) (bar : Equiv.Perm (Fin d)) (hb : Function.Involutive bar)
    (U : Fin d → E →L[ℂ] E) :
    star (zigzag H bar U) = zigzag H bar (fun j => star (U (bar j))) := by
  rw [ZigZagStrong.Dev.Eff.zigzag_eq_sum, ZigZagStrong.Dev.Eff.zigzag_eq_sum]
  refine (map_sum (starAddEquiv : (Clouds d E →L[ℂ] Clouds d E) ≃+ (Clouds d E →L[ℂ] Clouds d E)) _ Finset.univ).trans ?_
  simp only [starAddEquiv_apply, tensorOp_star_general, coef_star]
  rw [← Equiv.sum_comp bar]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hb j]
end ZigZagStrong.Dev.S
end
end

section
set_option autoImplicit false
noncomputable section

namespace ZigZagStrong.Dev.S
open StrongConv ZigZagStrong.ZigZag Matrix

theorem permL2_apply {V : Type*} (e : Equiv.Perm V) (f : L2 V) (x : V) :
    (permL2 e f) x = f (e.symm x) := rfl

theorem star_permL2 {V : Type*} (e : Equiv.Perm V) : star (permL2 e) = permL2 e.symm := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro f h
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  simp only [permL2_apply]
  conv_rhs => rw [← e.tsum_eq]
  refine tsum_congr fun x => ?_
  simp

theorem star_regularL2 {Γ : Type*} [Group Γ] (g : Γ) : star (regularL2 g) = regularL2 g⁻¹ := by
  unfold regularL2
  rw [star_permL2]
  congr 1
  exact Equiv.mulLeft_symm g

theorem leftReg_eq_regularL2 {d : ℕ} (g : FreeGroup (Fin d)) : StrongConv.leftReg g = regularL2 g := by
  ext1 f
  apply Subtype.ext
  funext x
  rfl
end ZigZagStrong.Dev.S
end
end

section
set_option autoImplicit false
noncomputable section

namespace ZigZagStrong.Dev.S
open StrongConv ZigZagStrong.ZigZag Matrix MeasureTheory Filter
open scoped Topology

theorem norm_eq_max_edges {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (T : E →L[ℂ] E) (hT : IsSelfAdjoint T) :
    ‖T‖ = max (topEdge T) (-(bottomEdge T)) := by
  by_cases hE : Nontrivial E
  · have hne : (spectrum ℂ T).Nonempty := spectrum.nonempty T
    have hS : (Complex.re '' spectrum ℂ T).Nonempty := hne.image _
    have hcpt : IsCompact (Complex.re '' spectrum ℂ T) :=
      (spectrum.isCompact T).image Complex.continuous_re
    have hbdd := hcpt.isBounded
    have hup : BddAbove (Complex.re '' spectrum ℂ T) := hbdd.bddAbove
    have hlo : BddBelow (Complex.re '' spectrum ℂ T) := hbdd.bddBelow
    have hle : ∀ k ∈ spectrum ℂ T, ‖k‖ ≤ max (topEdge T) (-(bottomEdge T)) := by
      intro k hk
      have hkre := hT.mem_spectrum_eq_re hk
      have h2 : ‖k‖ = |k.re| := by
        conv_lhs => rw [hkre]
        simp
      have h3 : k.re ≤ topEdge T := le_csSup hup ⟨k, hk, rfl⟩
      have h4 : bottomEdge T ≤ k.re := csInf_le hlo ⟨k, hk, rfl⟩
      rw [h2, abs_le]
      constructor
      · have := le_max_right (topEdge T) (-(bottomEdge T)); linarith
      · have := le_max_left (topEdge T) (-(bottomEdge T)); linarith
    obtain ⟨k0, hk0⟩ := hne
    have hM0 : 0 ≤ max (topEdge T) (-(bottomEdge T)) := (norm_nonneg k0).trans (hle k0 hk0)
    apply le_antisymm
    · have hsr := hT.spectralRadius_eq_nnnorm
      have h1 : (‖T‖₊ : ENNReal) ≤ ENNReal.ofReal (max (topEdge T) (-(bottomEdge T))) := by
        rw [← hsr]
        unfold spectralRadius
        refine iSup₂_le fun k hk => ?_
        rw [show ((‖k‖₊ : NNReal) : ENNReal) = ENNReal.ofReal ‖k‖ by
          rw [ENNReal.ofReal_eq_coe_nnreal (norm_nonneg k)]; rfl]
        exact ENNReal.ofReal_le_ofReal (hle k hk)
      rw [show ((‖T‖₊ : NNReal) : ENNReal) = ENNReal.ofReal ‖T‖ by
        rw [ENNReal.ofReal_eq_coe_nnreal (norm_nonneg T)]; rfl] at h1
      exact (ENNReal.ofReal_le_ofReal_iff hM0).mp h1
    · refine max_le ?_ ?_
      · refine csSup_le hS ?_
        rintro _ ⟨k, hk, rfl⟩
        exact (Complex.re_le_norm k).trans (spectrum.norm_le_norm_of_mem hk)
      · rw [neg_le]
        refine le_csInf hS ?_
        rintro _ ⟨k, hk, rfl⟩
        have h1 := spectrum.norm_le_norm_of_mem hk
        have h2 := Complex.abs_re_le_norm k
        have h3 := neg_abs_le k.re
        linarith
  · rw [not_nontrivial_iff_subsingleton] at hE
    have h0 : spectrum ℂ T = ∅ := spectrum.of_subsingleton T
    have h1 : T = 0 := Subsingleton.elim _ _
    simp [topEdge, bottomEdge, h0, h1]

theorem probConverges_norm {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (μ n)]
    {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℂ (E n)] [∀ n, CompleteSpace (E n)]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (T : ∀ n, Ω n → (E n →L[ℂ] E n)) (hT : ∀ n ω, IsSelfAdjoint (T n ω))
    (U : F →L[ℂ] F) (hU : IsSelfAdjoint U)
    (htop : ProbConverges (fun n A => (μ n).real A) (fun n ω => topEdge (T n ω)) (topEdge U))
    (hbot : ProbConverges (fun n A => (μ n).real A) (fun n ω => bottomEdge (T n ω)) (bottomEdge U)) :
    ProbConverges (fun n A => (μ n).real A) (fun n ω => ‖T n ω‖) ‖U‖ := by
  intro ε hε
  have h1 := htop (ε / 2) (by positivity)
  have h2 := hbot (ε / 2) (by positivity)
  have hsum := h1.add h2
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun n => measureReal_nonneg) (fun n => ?_)
  refine (measureReal_mono (μ := μ n) ?_).trans (measureReal_union_le _ _)
  intro ω hω
  simp only [Set.mem_setOf_eq] at hω
  rw [norm_eq_max_edges _ (hT n ω), norm_eq_max_edges U hU] at hω
  have := abs_max_sub_max_le_max (topEdge (T n ω)) (-(bottomEdge (T n ω))) (topEdge U) (-(bottomEdge U))
  have h3 : ε < max |topEdge (T n ω) - topEdge U| |-(bottomEdge (T n ω)) - -(bottomEdge U)| := lt_of_lt_of_le hω this
  rcases lt_max_iff.mp h3 with h | h
  · left; simp only [Set.mem_setOf_eq]; linarith
  · right; simp only [Set.mem_setOf_eq]
    have : |-(bottomEdge (T n ω)) - -(bottomEdge U)| = |bottomEdge (T n ω) - bottomEdge U| := by
      rw [← abs_neg]; congr 1; ring
    linarith
end ZigZagStrong.Dev.S
end
end

section
set_option autoImplicit false
noncomputable section

namespace ZigZagStrong.Dev.S4
open StrongConv ZigZagStrong.ZigZag ZigZagStrong.Dev.Eff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem wordOp_mul {d : ℕ} (U : Fin d → E →L[ℂ] E) (x y : FreeMonoid (Fin d ⊕ Fin d)) :
    wordOp U (x * y) = wordOp U x * wordOp U y := by
  simp [wordOp, FreeMonoid.toList_mul, List.map_append, List.prod_append]

theorem wordOp_of {d : ℕ} (U : Fin d → E →L[ℂ] E) (a : Fin d ⊕ Fin d) :
    wordOp U (FreeMonoid.of a) = letterOp U a := by
  simp [wordOp]

theorem wordOp_one {d : ℕ} (U : Fin d → E →L[ℂ] E) : wordOp U 1 = 1 := by
  simp [wordOp]

def sub (r : ℕ) : Fin (2*r) ⊕ Fin (2*r) → Fin r ⊕ Fin r
  | Sum.inl i => letterIdx r i
  | Sum.inr i => (letterIdx r i).swap

def phi (r : ℕ) : FreeMonoid (Fin (2*r) ⊕ Fin (2*r)) →* FreeMonoid (Fin r ⊕ Fin r) :=
  FreeMonoid.lift (fun a => FreeMonoid.of (sub r a))

theorem letterOp_swap {d : ℕ} (U : Fin d → E →L[ℂ] E) (a : Fin d ⊕ Fin d) :
    letterOp U a.swap = star (letterOp U a) := by
  rcases a with i | i <;> simp [letterOp]

theorem wordOp_phi {r : ℕ} (U : Fin r → E →L[ℂ] E) (V : Fin (2*r) → E →L[ℂ] E)
    (hV : ∀ i, V i = letterOp U (letterIdx r i)) (w : FreeMonoid (Fin (2*r) ⊕ Fin (2*r))) :
    wordOp V w = wordOp U (phi r w) := by
  induction w using FreeMonoid.recOn with
  | one => simp [wordOp_one]
  | of_mul a w ih =>
    rw [wordOp_mul, map_mul, wordOp_mul, ih]
    congr 1
    simp only [phi, FreeMonoid.lift_eval_of]
    rw [wordOp_of, wordOp_of]
    rcases a with i | i
    · show V i = letterOp U (letterIdx r i)
      exact hV i
    · show star (V i) = letterOp U ((letterIdx r i).swap)
      rw [letterOp_swap, hV]

theorem eval_phi {r : ℕ} (U : Fin r → E →L[ℂ] E) (V : Fin (2*r) → E →L[ℂ] E)
    (hV : ∀ i, V i = letterOp U (letterIdx r i)) {D : ℕ} (P : NCPoly D (2*r)) :
    P.eval V = NCPoly.eval (Finsupp.mapDomain (phi r) P : NCPoly D r) U := by
  unfold NCPoly.eval
  change P.sum (fun w A => tensorOp A (wordOp V w)) = (Finsupp.mapDomain (phi r) P : NCPoly D r).sum (fun w A => tensorOp A (wordOp U w))
  rw [Finsupp.sum_mapDomain_index (h := fun (w : FreeMonoid (Fin r ⊕ Fin r)) (A : Matrix (Fin D) (Fin D) ℂ) =>
    tensorOp A (wordOp U w)) (fun _ => tensorOp_zero_left _) (fun _ _ _ => tensorOp_add_left _ _ _)]
  refine Finsupp.sum_congr fun w _ => ?_
  rw [wordOp_phi U V hV]

theorem strongConv_sub {Ω : ℕ → Type*} (p : ∀ n, Set (Ω n) → ℝ) {r : ℕ}
    {E' : ℕ → Type*} [∀ n, NormedAddCommGroup (E' n)] [∀ n, InnerProductSpace ℂ (E' n)] [∀ n, CompleteSpace (E' n)]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (U : ∀ n, Ω n → Fin r → E' n →L[ℂ] E' n) (u : Fin r → F →L[ℂ] F)
    (hs : StrongConvergence p U u)
    (V : ∀ n, Ω n → Fin (2*r) → E' n →L[ℂ] E' n) (v : Fin (2*r) → F →L[ℂ] F)
    (hV : ∀ n ω i, V n ω i = letterOp (U n ω) (letterIdx r i))
    (hv : ∀ i, v i = letterOp u (letterIdx r i)) :
    StrongConvergence p V v := by
  intro P
  have h := hs (Finsupp.mapDomain (phi r) P)
  simp only [eval_phi (U _ _) (V _ _) (hV _ _) P, eval_phi u v hv P]
  exact h
end ZigZagStrong.Dev.S4
end
end

section
set_option autoImplicit false
noncomputable section

namespace ZigZagStrong.Dev.M
open StrongConv ZigZagStrong.ZigZag MeasureTheory

def unifMeasure (Ω : Type*) [Fintype Ω] : @Measure Ω ⊤ :=
  letI : MeasurableSpace Ω := ⊤
  (Fintype.card Ω : ENNReal)⁻¹ • Measure.count

theorem unif_real {Ω : Type*} [Fintype Ω] (A : Set Ω) :
    @Measure.real Ω ⊤ (unifMeasure Ω) A = finiteLaw A := by
  classical
  letI : MeasurableSpace Ω := ⊤
  unfold unifMeasure finiteLaw StrongConv.uniformProb
  rw [Measure.real, Measure.smul_apply, Measure.count_apply_finite A (Set.toFinite A)]
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  rw [inv_mul_eq_div]
  have : (Set.toFinite A).toFinset = Finset.univ.filter (fun ω => ω ∈ A) := by ext; simp
  rw [this]

theorem unif_prob {Ω : Type*} [Fintype Ω] [Nonempty Ω] :
    @IsProbabilityMeasure Ω ⊤ (unifMeasure Ω) := by
  letI : MeasurableSpace Ω := ⊤
  refine ⟨?_⟩
  unfold unifMeasure
  rw [Measure.smul_apply, Measure.count_univ]
  simp only [smul_eq_mul]
  have : (Fintype.card Ω : ENNReal) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  rw [ENat.card_eq_coe_fintype_card]
  have h2 : (((Fintype.card Ω : ℕ∞)) : ENNReal) = (Fintype.card Ω : ENNReal) := by simp
  rw [h2]
  exact ENNReal.inv_mul_cancel this (ENNReal.natCast_ne_top _)
end ZigZagStrong.Dev.M
end
end

section
set_option autoImplicit false
noncomputable section

namespace ZigZagStrong.Dev.M
open StrongConv ZigZagStrong.ZigZag MeasureTheory Filter
open scoped Topology

theorem selfAdjoint_newAdj_inv {d c n : ℕ} (H : Gadget d c) (τ : Fin d → Equiv.Perm (Fin n))
    (hτ : ∀ i x, τ i (τ i x) = x) : IsSelfAdjoint (newAdj H (Equiv.refl _) τ) := by
  rw [ZigZagStrong.Dev.Eff.newAdj_eq]
  show star _ = _
  rw [ZigZagStrong.Dev.S.star_zigzag H _ (fun _ => rfl)]
  congr 1
  funext j
  show star (permOpPerp (τ j)) = permOpPerp (τ j)
  rw [ZigZagStrong.Dev.PT.star_permOpPerp]
  congr 1
  refine Equiv.ext fun x => ?_
  rw [Equiv.Perm.inv_def]
  apply (τ j).injective
  rw [Equiv.apply_symm_apply, hτ j x]

theorem selfAdjoint_matchingLimit {d c : ℕ} (H : Gadget d c) : IsSelfAdjoint (matchingLimit H) := by
  unfold matchingLimit
  show star _ = _
  rw [ZigZagStrong.Dev.S.star_zigzag H _ (fun _ => rfl)]
  congr 1
  funext j
  show star (regularL2 (involutionGenerator j)) = regularL2 (involutionGenerator j)
  rw [ZigZagStrong.Dev.S.star_regularL2, ZigZagStrong.Dev.G.involutionGenerator_inv]

theorem inv_model_conv {d c : ℕ} (H : Gadget d c) {Ω : ℕ → Type} [∀ n, Fintype (Ω n)] [∀ n, Nonempty (Ω n)]
    (k : ℕ → ℕ) (τ : ∀ n, Ω n → Fin d → Equiv.Perm (Fin (k n)))
    (hτ : ∀ n ω i x, τ n ω i (τ n ω i x) = x)
    (hs : StrongConvergence (fun n => finiteLaw (Ω := Ω n))
      (fun n ω i => permOpPerp (τ n ω i)) (fun i => regularL2 (involutionGenerator i))) :
    ProbConverges (fun n => finiteLaw (Ω := Ω n))
      (fun n ω => spectrumDistance (newAdj H (Equiv.refl _) (τ n ω)) (matchingLimit H)) 0 ∧
    ProbConverges (fun n => finiteLaw (Ω := Ω n))
      (fun n ω => ‖newAdj H (Equiv.refl _) (τ n ω)‖) ‖matchingLimit H‖ := by
  letI : ∀ n, MeasurableSpace (Ω n) := fun _ => ⊤
  let μ : ∀ n, Measure (Ω n) := fun n => unifMeasure (Ω n)
  haveI : ∀ n, IsProbabilityMeasure (μ n) := fun n => unif_prob
  have hreal : (fun n (A : Set (Ω n)) => (μ n).real A) = fun n => finiteLaw := by
    funext n A; exact unif_real A
  let π : ∀ n, Ω n → (FreeInvolutions d →* Equiv.Perm (Fin (k n))) := fun n ω => ZigZagStrong.Dev.G.piInv (τ n ω) (hτ n ω)
  have hgen : ∀ n ω i, π n ω ((ZigZagStrong.Dev.G.gensInv d).gen i) = τ n ω i := fun n ω i => ZigZagStrong.Dev.G.piInv_gen _ _ i
  have hs' : StrongConvergence (fun n A => (μ n).real A)
      (fun n ω i => permOpPerp (π n ω ((ZigZagStrong.Dev.G.gensInv d).gen i)))
      (fun i => regularL2 ((ZigZagStrong.Dev.G.gensInv d).gen i)) := by
    rw [hreal]
    convert hs using 3
    all_goals first | rfl | (funext i; rw [hgen])
  have h := ZigZagStrong.ZigZag.spectral_convergence (ZigZagStrong.Dev.G.gensInv d) H k μ π
    (fun _ _ _ => MeasurableSpace.measurableSet_top) hs'
  have hT : ∀ n ω, newAdj H (ZigZagStrong.Dev.G.gensInv d).flip (fun i => π n ω ((ZigZagStrong.Dev.G.gensInv d).gen i))
      = newAdj H (Equiv.refl _) (τ n ω) := by
    intro n ω
    simp only [hgen]
    rfl
  have hL : zigzag H (ZigZagStrong.Dev.G.gensInv d).flip (fun i => regularL2 ((ZigZagStrong.Dev.G.gensInv d).gen i))
      = matchingLimit H := rfl
  simp only [hT, hL] at h
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_⟩
  · rw [← hreal]; exact h1
  · rw [← hreal]
    exact ZigZagStrong.Dev.S.probConverges_norm μ (fun n ω => newAdj H (Equiv.refl _) (τ n ω))
      (fun n ω => selfAdjoint_newAdj_inv H _ (hτ n ω)) _ (selfAdjoint_matchingLimit H) h2 h3
end ZigZagStrong.Dev.M
end
end

section
set_option autoImplicit false
noncomputable section

namespace ZigZagStrong.Dev.TT
open StrongConv ZigZagStrong.ZigZag MeasureTheory Filter
open scoped Topology

def pairing (m : ℕ) : Matching (2 * m) :=
  ⟨⟨fun x => ⟨if x.val % 2 = 0 then x.val + 1 else x.val - 1, by have := x.isLt; split_ifs <;> omega⟩,
    fun x => ⟨if x.val % 2 = 0 then x.val + 1 else x.val - 1, by have := x.isLt; split_ifs <;> omega⟩,
    fun x => by apply Fin.ext; have := x.isLt; simp only; split_ifs <;> omega,
    fun x => by apply Fin.ext; have := x.isLt; simp only; split_ifs <;> omega⟩,
  fun x => by apply Fin.ext; have := x.isLt; simp only [Equiv.coe_fn_mk]; split_ifs <;> omega,
  fun x h => by have := congrArg Fin.val h; have := x.isLt; simp only [Equiv.coe_fn_mk] at *; split_ifs at * <;> omega⟩

instance (d m : ℕ) : Nonempty (Fin d → Matching (2 * (m + 1))) := ⟨fun _ => by
  have := pairing (m + 1); exact this⟩

instance (d m : ℕ) : Nonempty (Fin d → Involution (m + 2)) := ⟨fun _ => ⟨1, fun _ => rfl⟩⟩


end ZigZagStrong.Dev.TT

namespace ZigZagStrong.ZigZag
open Filter MeasureTheory
open scoped BigOperators Topology

end ZigZagStrong.ZigZag
end
end

section
set_option autoImplicit false
noncomputable section

namespace ZigZagStrong.Dev.M
open StrongConv ZigZagStrong.ZigZag MeasureTheory Filter
open scoped Topology

theorem ports_rev {r n : ℕ} (σ : Fin r → Equiv.Perm (Fin n)) (i : Fin (2*r)) :
    permutationPorts σ (Fin.revPerm i) = (permutationPorts σ i)⁻¹ := by
  have hi := i.isLt
  unfold permutationPorts
  by_cases h : i.val < r
  · have h' : ¬ (Fin.revPerm i).val < r := by simp [Fin.revPerm]; omega
    rw [dif_pos h, dif_neg h']
    congr 2
    apply Fin.ext
    simp [Fin.revPerm]
    omega
  · have h' : (Fin.revPerm i).val < r := by simp [Fin.revPerm]; omega
    rw [dif_neg h, dif_pos h']
    simp only [Fin.revPerm]
    congr 1
    apply Fin.ext
    simp
    omega

theorem selfAdjoint_permutationNew {r c n : ℕ} (H : Gadget (2*r) c) (σ : Fin r → Equiv.Perm (Fin n)) :
    IsSelfAdjoint (permutationNew H σ) := by
  unfold permutationNew
  rw [ZigZagStrong.Dev.Eff.newAdj_eq]
  show star _ = _
  rw [ZigZagStrong.Dev.S.star_zigzag H _ (fun i => by simp [Fin.revPerm])]
  congr 1
  funext j
  show star (permOpPerp (permutationPorts σ (Fin.revPerm j))) = permOpPerp (permutationPorts σ j)
  rw [ports_rev, ← ZigZagStrong.Dev.PT.star_permOpPerp, star_star]

theorem selfAdjoint_permutationLimit {r c : ℕ} (H : Gadget (2*r) c) : IsSelfAdjoint (permutationLimit H) := by
  unfold permutationLimit
  show star _ = _
  rw [ZigZagStrong.Dev.S.star_zigzag H _ (fun i => by simp [Fin.revPerm])]
  congr 1
  funext j
  show star (leftReg (permutationGenerator (Fin.revPerm j))) = leftReg (permutationGenerator j)
  rw [ZigZagStrong.Dev.G.permutationGenerator_inv, ZigZagStrong.Dev.Eff.star_leftReg, inv_inv]

theorem perm_model_conv {r c : ℕ} (H : Gadget (2*r) c) :
    ProbConverges (fun n => finiteLaw (Ω := Fin r → Equiv.Perm (Fin (n+2))))
      (fun _ σ => spectrumDistance (permutationNew H σ) (permutationLimit H)) 0 ∧
    ProbConverges (fun n => finiteLaw (Ω := Fin r → Equiv.Perm (Fin (n+2))))
      (fun _ σ => ‖permutationNew H σ‖) ‖permutationLimit H‖ := by
  letI : ∀ n, MeasurableSpace (Fin r → Equiv.Perm (Fin (n+2))) := fun _ => ⊤
  let μ : ∀ n, Measure (Fin r → Equiv.Perm (Fin (n+2))) := fun n => unifMeasure _
  haveI : ∀ n, IsProbabilityMeasure (μ n) := fun n => unif_prob
  have hreal : (fun n (A : Set (Fin r → Equiv.Perm (Fin (n+2)))) => (μ n).real A) = fun n => finiteLaw := by
    funext n A; exact unif_real A
  let π : ∀ n, (Fin r → Equiv.Perm (Fin (n+2))) → (FreeGroup (Fin r) →* Equiv.Perm (Fin (n+2))) :=
    fun n σ => FreeGroup.lift σ
  have hgen : ∀ n σ i, π n σ ((ZigZagStrong.Dev.G.gensFree r).gen i) = permutationPorts σ i :=
    fun n σ i => ZigZagStrong.Dev.G.gensFree_pi σ i
  have hs0 := (random_model_strong_convergence r).1
  have hs' : StrongConvergence (fun n A => (μ n).real A)
      (fun n σ i => permOpPerp (π n σ ((ZigZagStrong.Dev.G.gensFree r).gen i)))
      (fun i => regularL2 ((ZigZagStrong.Dev.G.gensFree r).gen i)) := by
    rw [hreal]
    refine ZigZagStrong.Dev.S4.strongConv_sub _ _ _ hs0 _ _ ?_ ?_
    · intro n σ i
      rw [hgen]
      exact ZigZagStrong.Dev.Eff.permOpPerp_ports σ i
    · intro i
      show regularL2 (permutationGenerator i) = _
      rw [← ZigZagStrong.Dev.S.leftReg_eq_regularL2]
      exact ZigZagStrong.Dev.Eff.leftReg_gen i
  have h := ZigZagStrong.ZigZag.spectral_convergence (ZigZagStrong.Dev.G.gensFree r) H (fun n => n+2) μ π
    (fun _ _ _ => MeasurableSpace.measurableSet_top) hs'
  have hT : ∀ n σ, newAdj H (ZigZagStrong.Dev.G.gensFree r).flip (fun i => π n σ ((ZigZagStrong.Dev.G.gensFree r).gen i))
      = permutationNew H σ := by
    intro n σ
    simp only [hgen]
    rfl
  have hL : zigzag H (ZigZagStrong.Dev.G.gensFree r).flip (fun i => regularL2 ((ZigZagStrong.Dev.G.gensFree r).gen i))
      = permutationLimit H := by
    unfold permutationLimit
    show zigzag H Fin.revPerm (fun i => regularL2 (permutationGenerator i)) = _
    congr 1
  simp only [hT, hL] at h
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_⟩
  · rw [← hreal]; exact h1
  · rw [← hreal]
    exact ZigZagStrong.Dev.S.probConverges_norm μ (fun n σ => permutationNew H σ)
      (fun n σ => selfAdjoint_permutationNew H σ) _ (selfAdjoint_permutationLimit H) h2 h3
end ZigZagStrong.Dev.M
end
end

section
set_option autoImplicit false
noncomputable section

namespace ZigZagStrong.ZigZag
open Filter MeasureTheory
open scoped BigOperators Topology

theorem chk_friedman_zigzag {d c : ℕ} (H : Gadget d c) (hd : 3 ≤ d) (hc : 2 ≤ c) (hg : Good H) :
  ((∀ n : ℕ, 0 < n → ∀ τ : Fin d → Matching n,
      spectrum ℂ (trivialAdj H (Equiv.refl _) (fun i => (τ i).val)) =
        spectrum ℂ (Matrix.toEuclideanCLM (𝕜 := ℂ) (H.mat ^ 2))) ∧
    ProbConverges (fun n => finiteLaw (Ω := Fin d → Matching (2*(n+1))))
      (fun _ τ => spectrumDistance (matchingNew H τ) (matchingLimit H)) 0 ∧
    ProbConverges (fun n => finiteLaw (Ω := Fin d → Matching (2*(n+1))))
      (fun _ τ => ‖matchingNew H τ‖) (sharpEdge H)) ∧
  (∀ r : ℕ, ∀ h : d = 2*r, let H' := h ▸ H;
    (∀ n : ℕ, 0 < n → ∀ σ : Fin r → Equiv.Perm (Fin n),
      spectrum ℂ (trivialAdj H' Fin.revPerm (permutationPorts σ)) =
        spectrum ℂ (Matrix.toEuclideanCLM (𝕜 := ℂ)
          (H'.mat * (∑ i, elementary i (Fin.revPerm i)) * H'.mat))) ∧
    ProbConverges (fun n => finiteLaw (Ω := Fin r → Equiv.Perm (Fin (n+2))))
      (fun _ σ => spectrumDistance (permutationNew H' σ) (permutationLimit H')) 0 ∧
    ProbConverges (fun n => finiteLaw (Ω := Fin r → Equiv.Perm (Fin (n+2))))
      (fun _ σ => ‖permutationNew H' σ‖) (sharpEdge H) ∧
    (∃ C_H : ℝ, 0 < C_H ∧ ∃ n_H : ℕ, ∀ n : ℕ, n_H ≤ n → ∀ ε : ℝ, 0 < ε →
      StrongConv.uniformProb (fun σ : Fin r → Equiv.Perm (Fin n) =>
        sharpEdge H + ε ≤ ‖permutationNew H' σ‖) ≤ C_H / ((n : ℝ)*ε^9))) := by
  have hsh := sharp_edge_norm H hd hc hg
  have T := trivial_and_tail_bounds
  have hm := ZigZagStrong.Dev.M.inv_model_conv H (Ω := fun n => Fin d → Matching (2*(n+1)))
    (fun n => 2*(n+1)) (fun n ω i => (ω i).val) (fun n ω i x => (ω i).property.1 x)
    (random_model_strong_convergence d).2.1
  refine ⟨⟨?_, hm.1, ?_⟩, ?_⟩
  · intro n hn τ
    exact ((T.2 d c H hd hc hg).1 n hn (fun i => ⟨(τ i).val, fun x => (τ i).property.1 x⟩))
  · rw [hsh.1]; exact hm.2
  · intro r h
    have h3 := hsh.2.2 r h
    subst h
    intro H'
    have hp := ZigZagStrong.Dev.M.perm_model_conv H
    have Tr := T.1 r c H hd hc hg
    refine ⟨Tr.1, hp.1, ?_, Tr.2⟩
    rw [h3]; exact hp.2

end ZigZagStrong.ZigZag
end
end

theorem solution : type_of% @ZigZagStrong.ZigZag.chk_friedman_zigzag := @ZigZagStrong.ZigZag.chk_friedman_zigzag
