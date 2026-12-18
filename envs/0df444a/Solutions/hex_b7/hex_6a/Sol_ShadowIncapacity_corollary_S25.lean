-- Prove2me | solution 1 for ShadowIncapacity.corollary_S25
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T10:16:01.026486+00:00
-- url     : https://prove2.me/submissions/aa07bf5f-d502-4487-aeac-a6af138ccef1
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_01.hex_53.Def_ShadowIncapacity_Orders
import Definitions.hex_62.hex_72.Def_ShadowIncapacity_Qutrit
import Theorems.hex_e6.hex_e6.Thm_ShadowIncapacity_lemma_S2
import Theorems.hex_d1.hex_04.Thm_ShadowIncapacity_lemma_S7
import Theorems.hex_8c.hex_83.Thm_ShadowIncapacity_theorem_S5
import Theorems.hex_38.hex_4a.Thm_ShadowIncapacity_proposition_S4
import Theorems.hex_d2.hex_d7.Thm_ShadowIncapacity_lemma_S11
import Theorems.hex_02.hex_95.Thm_ShadowIncapacity_proposition_S12
import Theorems.hex_25.hex_27.Thm_ShadowIncapacity_eq_S12
import Theorems.hex_9c.hex_15.Thm_ShadowIncapacity_corollary_S1
import Theorems.hex_6a.hex_f1.Thm_ShadowIncapacity_claim_physical_reconstruction

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.longLine false

open ShadowIncapacity
open Matrix
open scoped ComplexOrder Kronecker BigOperators

namespace S25W

/-! ## Part G: Stinespring maps -/

section G

open ShadowTomography.QuantumLB (vnEntropy)
open BenyOreshkov.AQEC (stinespringMap stinespringComp)

variable {X Y K : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype K]
  [DecidableEq K]

lemma sMap_apply (W : Matrix (Y × K) X ℂ) (M : Op X) (y y' : Y) :
    stinespringMap W M y y' = ∑ k, ∑ a, ∑ a', W (y, k) a * M a a' * star (W (y', k) a') := by
  simp only [stinespringMap, WildeQIT.partialTraceRight, Matrix.of_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Finset.sum_comm]

lemma sComp_apply (W : Matrix (Y × K) X ℂ) (M : Op X) (k k' : K) :
    stinespringComp W M k k' = ∑ y, ∑ a, ∑ a', W (y, k) a * M a a' * star (W (y, k') a') := by
  simp only [stinespringComp, WildeQIT.partialTraceLeft, Matrix.of_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [Finset.sum_comm]

lemma sMap_linear (W : Matrix (Y × K) X ℂ) : IsCLinear (stinespringMap W) := by
  refine ⟨fun M N => ?_, fun c M => ?_⟩
  · ext y y'
    simp only [sMap_apply, Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
  · ext y y'
    simp only [sMap_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun a _ =>
      Finset.sum_congr rfl (fun a' _ => by ring)))

lemma sComp_linear (W : Matrix (Y × K) X ℂ) : IsCLinear (stinespringComp W) := by
  refine ⟨fun M N => ?_, fun c M => ?_⟩
  · ext y y'
    simp only [sComp_apply, Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
  · ext y y'
    simp only [sComp_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun a _ =>
      Finset.sum_congr rfl (fun a' _ => by ring)))

lemma sMap_tp (W : Matrix (Y × K) X ℂ) (hW : Wᴴ * W = 1) : IsTP (stinespringMap W) := by
  intro M
  have h1 : (stinespringMap W M).trace = (W * M * Wᴴ).trace := by
    simp only [stinespringMap, WildeQIT.partialTraceRight, Matrix.trace, Matrix.diag_apply,
      Matrix.of_apply]
    rw [Fintype.sum_prod_type]
  rw [h1, Matrix.trace_mul_cycle, hW, Matrix.one_mul]

lemma sComp_tp (W : Matrix (Y × K) X ℂ) (hW : Wᴴ * W = 1) : IsTP (stinespringComp W) := by
  intro M
  have h1 : (stinespringComp W M).trace = (W * M * Wᴴ).trace := by
    simp only [stinespringComp, WildeQIT.partialTraceLeft, Matrix.trace, Matrix.diag_apply,
      Matrix.of_apply]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  rw [h1, Matrix.trace_mul_cycle, hW, Matrix.one_mul]

lemma sMap_cp (W : Matrix (Y × K) X ℂ) : IsCP (stinespringMap W) := by
  intro r M hM
  let V : K → Matrix (Fin r × Y) (Fin r × X) ℂ := fun k =>
    Matrix.of fun p q => if p.1 = q.1 then W (p.2, k) q.2 else 0
  have h : ampR (stinespringMap W) M = ∑ k, V k * M * (V k)ᴴ := by
    ext ⟨s, y⟩ ⟨s', y'⟩
    simp only [ampR, Matrix.of_apply, sMap_apply, Matrix.sum_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, V, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    simp [ite_mul, Finset.sum_mul, Finset.sum_ite_eq, Finset.mul_sum]
    rw [Finset.sum_eq_single s' (fun t _ ht => by simp [Ne.symm ht]) (by simp)]
    simp only [if_true]
    exact Finset.sum_comm
  rw [h]
  exact Matrix.posSemidef_sum _ (fun k _ => hM.mul_mul_conjTranspose_same (V k))

lemma sComp_cp (W : Matrix (Y × K) X ℂ) : IsCP (stinespringComp W) := by
  intro r M hM
  let V : Y → Matrix (Fin r × K) (Fin r × X) ℂ := fun y =>
    Matrix.of fun p q => if p.1 = q.1 then W (y, p.2) q.2 else 0
  have h : ampR (stinespringComp W) M = ∑ y, V y * M * (V y)ᴴ := by
    ext ⟨s, k⟩ ⟨s', k'⟩
    simp only [ampR, Matrix.of_apply, sComp_apply, Matrix.sum_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, V, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    simp [ite_mul, Finset.sum_mul, Finset.sum_ite_eq, Finset.mul_sum]
    rw [Finset.sum_eq_single s' (fun t _ ht => by simp [Ne.symm ht]) (by simp)]
    simp only [if_true]
    exact Finset.sum_comm
  rw [h]
  exact Matrix.posSemidef_sum _ (fun y _ => hM.mul_mul_conjTranspose_same (V y))

lemma sMap_channel (W : Matrix (Y × K) X ℂ) (hW : Wᴴ * W = 1) : IsChannel (stinespringMap W) :=
  ⟨sMap_linear W, sMap_cp W, sMap_tp W hW⟩

lemma sComp_channel (W : Matrix (Y × K) X ℂ) (hW : Wᴴ * W = 1) :
    IsChannel (stinespringComp W) :=
  ⟨sComp_linear W, sComp_cp W, sComp_tp W hW⟩

end G
/-! ## Part J: the qutrit channel as a Stinespring map -/

section J

open BenyOreshkov.AQEC (stinespringMap stinespringComp)

lemma kraus0 (y a : Fin 3) : krausΛ 0 y a =
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (if y = a then 1 else 0) := by
  simp [krausΛ, Matrix.one_apply]

lemma krausS (μ y a : Fin 3) : krausΛ μ.succ y a = (1 / 2 : ℂ) * levi μ y a := by
  simp [krausΛ, epsOp]

lemma s_sq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  push_cast
  ring

lemma s_sq' : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ 2 = 1 / 2 := by
  rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

lemma s_two : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

lemma star_s : star (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) :=
  Complex.conj_ofReal _

lemma iso_isometry : isoΛᴴ * isoΛ = 1 := by
  ext i i'
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.conjTranspose_apply, isoΛ, Matrix.of_apply]
  simp only [Fin.sum_univ_four, Fin.sum_univ_three]
  have h1 : (1 : Fin 4) = (0 : Fin 3).succ := rfl
  have h2 : (2 : Fin 4) = (1 : Fin 3).succ := rfl
  have h3 : (3 : Fin 4) = (2 : Fin 3).succ := rfl
  rw [h1, h2, h3]
  simp only [kraus0, krausS, star_mul', star_s]
  fin_cases i <;> fin_cases i' <;> simp [levi, Matrix.one_apply] <;> ring_nf <;>
    simp [s_sq, s_sq', s_two] <;> norm_num

lemma sMap_iso : stinespringMap isoΛ = Λ := by
  funext X
  ext y y'
  rw [sMap_apply]
  simp only [isoΛ, Matrix.of_apply, Fin.sum_univ_four, Fin.sum_univ_three]
  have h1 : (1 : Fin 4) = (0 : Fin 3).succ := rfl
  have h2 : (2 : Fin 4) = (1 : Fin 3).succ := rfl
  have h3 : (3 : Fin 4) = (2 : Fin 3).succ := rfl
  rw [h1, h2, h3]
  simp only [kraus0, krausS, star_mul', star_s]
  fin_cases y <;> fin_cases y' <;>
    simp [Λ, levi, Matrix.trace, Fin.sum_univ_three, Matrix.one_apply] <;> ring_nf <;>
    simp [s_sq, s_sq', s_two] <;> ring_nf

lemma sComp_iso : stinespringComp isoΛ = Λc := by
  funext X
  ext a b
  rw [sComp_apply]
  simp only [Λc, isoΛ, Matrix.of_apply, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [Finset.sum_comm]

lemma Λ_one : Λ 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Λ, Matrix.trace, Fin.sum_univ_three, Matrix.one_apply] <;>
    norm_num

lemma Λc_one : Λc 1 = Matrix.diagonal ![3 / 2, 1 / 2, 1 / 2, 1 / 2] := by
  rw [← sComp_iso]
  ext a b
  rw [sComp_apply]
  simp only [isoΛ, Matrix.of_apply, Fin.sum_univ_three, Matrix.one_apply]
  refine Fin.cases ?_ (fun μ => ?_) a <;> refine Fin.cases ?_ (fun ν => ?_) b <;>
    simp only [kraus0, krausS, star_mul', star_s] <;>
    (try fin_cases μ) <;> (try fin_cases ν) <;>
    simp [levi, Matrix.diagonal_apply] <;>
    (try ring_nf) <;> (try simp [s_sq, s_sq', s_two]) <;> (try norm_num)

lemma Λ_channel : IsChannel Λ := by
  rw [← sMap_iso]; exact sMap_channel isoΛ iso_isometry

lemma Λc_channel : IsChannel Λc := by
  rw [← sComp_iso]; exact sComp_channel isoΛ iso_isometry

lemma Λ_one_pd : (Λ 1).PosDef := by
  rw [Λ_one]; exact Matrix.PosDef.one

lemma Λc_one_pd : (Λc 1).PosDef := by
  rw [Λc_one, Matrix.posDef_diagonal_iff]
  intro i
  fin_cases i <;> simp <;> norm_num

end J
/-! ## Part K: an isometry onto the range of a Hermitian matrix -/

section K

variable {B : Type} [Fintype B] [DecidableEq B]

lemma exists_iso_range (P : Matrix B B ℂ) (hP : P.IsHermitian) :
    ∃ (k : ℕ) (U : Matrix B (Fin k) ℂ), Uᴴ * U = 1 ∧
      LinearMap.range U.mulVecLin = LinearMap.range P.mulVecLin := by
  classical
  set Q : Matrix B B ℂ := (hP.eigenvectorUnitary : Matrix B B ℂ) with hQ
  set ev := hP.eigenvalues with hev
  let S : Finset B := Finset.univ.filter (fun i => ev i ≠ 0)
  let e : Fin S.card ≃ S := S.equivFin.symm
  let U : Matrix B (Fin S.card) ℂ := Matrix.of fun b j => Q b (e j).1
  have hQQ : star Q * Q = 1 := Unitary.star_mul_self_of_mem hP.eigenvectorUnitary.2
  have hspec : P = Q * Matrix.diagonal (fun i => ((ev i : ℝ) : ℂ)) * star Q := by
    have := hP.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  refine ⟨S.card, U, ?_, ?_⟩
  · ext j j'
    have h1 := congrFun (congrFun hQQ (e j).1) (e j').1
    rw [Matrix.mul_apply] at h1 ⊢
    simp only [Matrix.conjTranspose_apply, U, Matrix.of_apply]
    simp only [Matrix.star_apply] at h1
    rw [h1, Matrix.one_apply, Matrix.one_apply]
    by_cases hjj : j = j'
    · subst hjj; simp
    · have : (e j).1 ≠ (e j').1 := fun h => hjj (e.injective (Subtype.ext h))
      simp [hjj, this]
  · -- sums over `Fin S.card` versus sums over `S`
    have hsumS : ∀ f : B → ℂ, ∑ j, f (e j).1 = ∑ i, if ev i ≠ 0 then f i else 0 := by
      intro f
      rw [Equiv.sum_comp e (fun i : S => f i.1), Finset.sum_coe_sort S f, Finset.sum_filter]
    apply le_antisymm
    · rintro y ⟨w, rfl⟩
      let z : B → ℂ := fun i => if h : i ∈ S then w (e.symm ⟨i, h⟩) else 0
      let z' : B → ℂ := fun i => z i / ((ev i : ℝ) : ℂ)
      refine ⟨Q *ᵥ z', ?_⟩
      change P *ᵥ (Q *ᵥ z') = U *ᵥ w
      rw [hspec, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hQQ, Matrix.mul_one,
        ← Matrix.mulVec_mulVec]
      have h2 : ∀ i, ((ev i : ℝ) : ℂ) * z' i = if ev i ≠ 0 then z i else 0 := by
        intro i
        by_cases hi : ev i = 0
        · simp [hi]
        · have : ((ev i : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hi
          simp only [z', ne_eq, hi, not_false_eq_true, if_true]
          field_simp
      have hzw : ∀ j, z (e j).1 = w j := by
        intro j
        simp [z]
      funext b
      simp only [Matrix.mulVec, dotProduct, U, Matrix.of_apply, Matrix.diagonal_apply, ite_mul,
        zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      simp_rw [h2, mul_ite, mul_zero]
      rw [← hsumS (fun i => Q b i * z i)]
      simp_rw [hzw]
    · rintro y ⟨v, rfl⟩
      let z : B → ℂ := Matrix.diagonal (fun i => ((ev i : ℝ) : ℂ)) *ᵥ (star Q *ᵥ v)
      refine ⟨fun j => z (e j).1, ?_⟩
      change U *ᵥ (fun j => z (e j).1) = P *ᵥ v
      rw [hspec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      funext b
      change ∑ j, Q b (e j).1 * z (e j).1 = ∑ i, Q b i * z i
      rw [hsumS (fun i => Q b i * z i)]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      by_cases hi : ev i = 0
      · have hz : z i = 0 := by
          show (Matrix.diagonal (fun i => ((ev i : ℝ) : ℂ)) *ᵥ (star Q *ᵥ v)) i = 0
          rw [Matrix.mulVec_diagonal, hi]
          simp
        simp [hi, hz]
      · simp [hi]

end K

open BenyOreshkov.AQEC (stinespringMap stinespringComp)

lemma sMap_one_herm {A B E : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E] (V : Matrix (B × E) A ℂ) : (stinespringMap V 1).IsHermitian := by
  ext y y'
  rw [Matrix.conjTranspose_apply, sMap_apply, sMap_apply, star_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [star_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [star_sum]
  refine Finset.sum_congr rfl (fun a' _ => ?_)
  simp only [star_mul', star_star, Matrix.one_apply]
  by_cases h : a = a'
  · subst h; simp; ring
  · simp [h, Ne.symm h]

lemma sComp_one_herm {A B E : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E] (V : Matrix (B × E) A ℂ) : (stinespringComp V 1).IsHermitian := by
  ext y y'
  rw [Matrix.conjTranspose_apply, sComp_apply, sComp_apply, star_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [star_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [star_sum]
  refine Finset.sum_congr rfl (fun a' _ => ?_)
  simp only [star_mul', star_star, Matrix.one_apply]
  by_cases h : a = a'
  · subst h; simp; ring
  · simp [h, Ne.symm h]


/-! ## Part L: the Stinespring isometry of a tensor product -/

section L

open BenyOreshkov.AQEC (stinespringMap stinespringComp)

variable {A B E A2 B2 E2 : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype E] [DecidableEq E] [Fintype A2] [DecidableEq A2] [Fintype B2] [DecidableEq B2]
  [Fintype E2] [DecidableEq E2]

/-- `V ⊗ V₂` with the factors regrouped as `(B × B₂) × (E × E₂)`. -/
def tw (V : Matrix (B × E) A ℂ) (V2 : Matrix (B2 × E2) A2 ℂ) :
    Matrix ((B × B2) × (E × E2)) (A × A2) ℂ :=
  Matrix.of fun p a => V (p.1.1, p.2.1) a.1 * V2 (p.1.2, p.2.2) a.2

lemma sMap_single (V : Matrix (B × E) A ℂ) (c c' : A) (β β' : B) :
    stinespringMap V (Matrix.single c c' 1) β β' = ∑ ε, V (β, ε) c * star (V (β', ε) c') := by
  rw [sMap_apply]
  refine Finset.sum_congr rfl (fun ε _ => ?_)
  simp [Matrix.single_apply, ite_and, Finset.sum_ite_eq]

lemma sComp_single (V : Matrix (B × E) A ℂ) (c c' : A) (ε ε' : E) :
    stinespringComp V (Matrix.single c c' 1) ε ε' = ∑ β, V (β, ε) c * star (V (β, ε') c') := by
  rw [sComp_apply]
  refine Finset.sum_congr rfl (fun β _ => ?_)
  simp [Matrix.single_apply, ite_and, Finset.sum_ite_eq]

lemma tw_isometry (V : Matrix (B × E) A ℂ) (V2 : Matrix (B2 × E2) A2 ℂ) (hV : Vᴴ * V = 1)
    (hV2 : V2ᴴ * V2 = 1) : (tw V V2)ᴴ * tw V V2 = 1 := by
  ext a a'
  have h1 := congrFun (congrFun hV a.1) a'.1
  have h2 := congrFun (congrFun hV2 a.2) a'.2
  rw [Matrix.mul_apply] at h1 h2 ⊢
  simp only [Matrix.conjTranspose_apply, tw, Matrix.of_apply] at h1 h2 ⊢
  rw [Fintype.sum_equiv (Equiv.prodProdProdComm B B2 E E2) _
    (fun q => (star (V q.1 a.1) * V q.1 a'.1) * (star (V2 q.2 a.2) * V2 q.2 a'.2))
    (fun p => by simp only [Equiv.prodProdProdComm_apply, star_mul']; ring)]
  have key : ∑ q : (B × E) × (B2 × E2), (star (V q.1 a.1) * V q.1 a'.1) *
      (star (V2 q.2 a.2) * V2 q.2 a'.2) =
      (∑ q1 : B × E, star (V q1 a.1) * V q1 a'.1) *
        (∑ q2 : B2 × E2, star (V2 q2 a.2) * V2 q2 a'.2) := by
    rw [Finset.sum_mul_sum]
    exact Fintype.sum_prod_type' (fun (q1 : B × E) (q2 : B2 × E2) =>
      (star (V q1 a.1) * V q1 a'.1) * (star (V2 q2 a.2) * V2 q2 a'.2))
  rw [key, h1, h2]
  rcases a with ⟨x, x2⟩
  rcases a' with ⟨y, y2⟩
  simp only [Matrix.one_apply, Prod.mk.injEq]
  by_cases hx : x = y <;> by_cases hx2 : x2 = y2 <;> simp [hx, hx2]

lemma sMap_tw (V : Matrix (B × E) A ℂ) (V2 : Matrix (B2 × E2) A2 ℂ) :
    stinespringMap (tw V V2) = tensorMap (stinespringMap V) (stinespringMap V2) := by
  funext X
  ext ⟨b, b2⟩ ⟨b', b2'⟩
  rw [sMap_apply]
  simp only [tensorMap, Matrix.of_apply, sMap_single, tw]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a' _ => ?_)
  rw [Finset.sum_mul_sum, Finset.mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun e2 _ => ?_)
  simp only [star_mul']
  ring

lemma sComp_tw (V : Matrix (B × E) A ℂ) (V2 : Matrix (B2 × E2) A2 ℂ) :
    stinespringComp (tw V V2) = tensorMap (stinespringComp V) (stinespringComp V2) := by
  funext X
  ext ⟨e, e2⟩ ⟨e', e2'⟩
  rw [sComp_apply]
  simp only [tensorMap, Matrix.of_apply, sComp_single, tw]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a' _ => ?_)
  rw [Finset.sum_mul_sum, Finset.mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun b2 _ => ?_)
  simp only [star_mul']
  ring

end L

end S25W

open BenyOreshkov.AQEC (stinespringMap stinespringComp)

theorem solution :
    (∀ {A B E : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype E]
      [DecidableEq E] [Nonempty A] (V : Matrix (B × E) A ℂ),
      Vᴴ * V = 1 → CRE (stinespringComp V) (stinespringMap V) →
      Pcap (tensorMap (stinespringMap V) Λ) = 0 ∧ Qcap (tensorMap (stinespringMap V) Λ) = 0) ∧
    (∀ {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Nonempty A]
      (N : SOp A B), IsAntidegradable N →
      Pcap (tensorMap N Λ) = 0 ∧ Qcap (tensorMap N Λ) = 0) := by
  have hΛ := S25W.Λ_channel
  have hΛc := S25W.Λc_channel
  have hJ := lemma_S11
  have hsh : CompleteShadowing Λc Λ :=
    ⟨Jsh, ((proposition_S4 Λ Λc hΛ hΛc Jsh hJ.1 hJ.2.1 hJ.2.2.2.2.1).out 0 2).mpr
      proposition_S12.2⟩
  have hcreΛ : CRE Λc Λ := lemma_S2 Λc Λ hΛc hΛ S25W.Λc_one_pd S25W.Λ_one_pd
    (theorem_S5 Λ Λc hΛ hΛc S25W.Λ_one_pd S25W.Λc_one_pd hsh)
  have part1 : ∀ {A B E : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
      [Fintype E] [DecidableEq E] [Nonempty A] (V : Matrix (B × E) A ℂ),
      Vᴴ * V = 1 → CRE (stinespringComp V) (stinespringMap V) →
      Pcap (tensorMap (stinespringMap V) Λ) = 0 ∧ Qcap (tensorMap (stinespringMap V) Λ) = 0 := by
    intro A B E _ _ _ _ _ _ _ V hV hcre
    have hN := S25W.sMap_channel V hV
    have hNc := S25W.sComp_channel V hV
    have hcre2 : CRE (tensorMap (stinespringComp V) Λc) (tensorMap (stinespringMap V) Λ) :=
      eq_S12.1 (stinespringComp V) (stinespringMap V) Λc Λ hNc hN hΛc hΛ hcre hcreΛ
    have hW := S25W.tw_isometry V isoΛ hV S25W.iso_isometry
    have hcor := corollary_S1 (S25W.tw V isoΛ) hW
      (by rw [S25W.sMap_tw, S25W.sComp_tw, S25W.sMap_iso, S25W.sComp_iso]; exact hcre2)
    rw [S25W.sMap_tw, S25W.sMap_iso] at hcor
    exact hcor.2
  refine ⟨part1, ?_⟩
  intro A B _ _ _ _ _ N hN
  obtain ⟨k, V, hV, hVN, D, hD, hDN⟩ := hN
  have hNeq : N = stinespringMap V := funext (fun X => (hVN X).symm)
  subst hNeq
  have hanti : IsAntidegradable (stinespringMap V) := ⟨k, V, hV, fun X => rfl, D, hD, hDN⟩
  have hsh' := claim_physical_reconstruction.2 V hV hanti
  obtain ⟨kB, UB, hUB, hUBr⟩ := S25W.exists_iso_range (stinespringMap V 1) (S25W.sMap_one_herm V)
  obtain ⟨kE, UE, hUE, hUEr⟩ :=
    S25W.exists_iso_range (stinespringComp V 1) (S25W.sComp_one_herm V)
  have h7 := lemma_S7 (stinespringMap V) (stinespringComp V) (S25W.sMap_channel V hV)
    (S25W.sComp_channel V hV) hsh' UB UE hUB hUE hUBr hUEr
  exact part1 V hV h7.2.2.2.2.2
