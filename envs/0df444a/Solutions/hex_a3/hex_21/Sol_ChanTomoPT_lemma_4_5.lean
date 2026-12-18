-- Prove2me | solution 1 for ChanTomoPT.lemma_4_5
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:19:11.894861+00:00
-- url     : https://prove2.me/submissions/e8f517eb-11f7-4dbd-9299-470a52e70312

import Mathlib
import Definitions.hex_e7.hex_43.Def_ChanTomoPT_TypeII

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open Matrix MeasureTheory
open scoped ComplexOrder
open ChanTomoPT

namespace CT42

open scoped MatrixOrder in
lemma psd_gram {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (hA : A.PosSemidef) :
    ∃ B : Matrix ι ι ℂ, A = Bᴴ * B := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  exact ⟨B, by rw [hB, star_eq_conjTranspose]⟩

/-- The `n`-fold tensor product of matrices, indexed by tuples. -/
def tprod {ι : Type} {n : ℕ} (A : Fin n → Matrix ι ι ℂ) : Matrix (Fin n → ι) (Fin n → ι) ℂ :=
  Matrix.of fun x y => ∏ i, A i (x i) (y i)

lemma tprod_psd {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} (A : Fin n → Matrix ι ι ℂ)
    (hA : ∀ i, (A i).PosSemidef) : (tprod A).PosSemidef := by
  choose B hB using fun i => psd_gram (A i) (hA i)
  set C : Matrix (Fin n → ι) (Fin n → ι) ℂ := Matrix.of fun z x => ∏ i, B i (z i) (x i) with hC
  have : tprod A = Cᴴ * C := by
    ext x y
    have e1 : ∏ i, A i (x i) (y i) = ∏ i, ∑ z, star (B i z (x i)) * B i z (y i) := by
      apply Finset.prod_congr rfl
      intro i _
      rw [hB i, mul_apply]
      simp only [conjTranspose_apply]
    have e2 : ∏ i, ∑ z, star (B i z (x i)) * B i z (y i) =
        ∑ j : Fin n → ι, ∏ i, star (B i (j i) (x i)) * B i (j i) (y i) :=
      Fintype.prod_sum (fun i z => star (B i z (x i)) * B i z (y i))
    simp only [tprod, of_apply, mul_apply, conjTranspose_apply, hC, star_prod]
    rw [e1, e2]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.prod_mul_distrib]
  rw [this]
  exact posSemidef_conjTranspose_mul_self C

lemma psd_sum {ι : Type} [Fintype ι] {α : Type} (s : Finset α) (A : α → Matrix ι ι ℂ)
    (h : ∀ a ∈ s, (A a).PosSemidef) : (∑ a ∈ s, A a).PosSemidef :=
  posSemidef_sum s h

/-- `tprod (A + B) = Σ_T tprod (A on T, B off T)`. -/
lemma tprod_add {ι : Type} {n : ℕ} (A B : Fin n → Matrix ι ι ℂ) :
    tprod (fun i => A i + B i) =
      ∑ T ∈ (Finset.univ : Finset (Fin n)).powerset, tprod (fun i => if i ∈ T then A i else B i) := by
  ext x y
  simp only [tprod, of_apply, Matrix.add_apply, Matrix.sum_apply]
  rw [Finset.prod_add]
  apply Finset.sum_congr rfl
  intro T hT
  rw [← Finset.prod_mul_prod_compl T]
  congr 1
  · apply Finset.prod_congr rfl
    intro i hi
    rw [if_pos hi]
  · rw [Finset.compl_eq_univ_sdiff]
    apply Finset.prod_congr rfl
    intro i hi
    rw [Finset.mem_sdiff] at hi
    rw [if_neg hi.2]

lemma tprod_sub_psd {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} (P K : Fin n → Matrix ι ι ℂ)
    (hP : ∀ i, (P i).PosSemidef) (hK : ∀ i, (K i).PosSemidef) :
    (tprod (fun i => P i + K i) - tprod P).PosSemidef := by
  rw [show (fun i => P i + K i) = (fun i => K i + P i) from by funext i; rw [add_comm], tprod_add]
  rw [← Finset.sum_erase_add _ _ (Finset.empty_mem_powerset _)]
  have h0 : tprod (fun i => if i ∈ (∅ : Finset (Fin n)) then K i else P i) = tprod P := by
    simp only [Finset.notMem_empty, if_false]
  rw [h0, add_sub_cancel_right]
  apply psd_sum
  intro T _
  apply tprod_psd
  intro i
  split_ifs
  · exact hK i
  · exact hP i

end CT42

namespace CT42

open scoped Kronecker

variable {d D : ℕ}

def E0 (hD : 0 < D) : Matrix (Fin D) (Fin D) ℂ :=
  Matrix.diagonal fun j => if j = ⟨0, hD⟩ then 1 else 0

lemma E0_psd (hD : 0 < D) : (E0 hD).PosSemidef := by
  unfold E0
  apply PosSemidef.diagonal
  intro j
  simp only [Pi.zero_apply]
  split_ifs <;> norm_num

def vecM (M : Matrix (Fin D) (Fin d) ℂ) : Fin d × Fin D → ℂ := fun z => M z.2 z.1

def Pm (M : Matrix (Fin D) (Fin d) ℂ) : Matrix (Fin d × Fin D) (Fin d × Fin D) ℂ :=
  outerVec (vecM M)

def Km (hD : 0 < D) (M : Matrix (Fin D) (Fin d) ℂ) : Matrix (Fin d × Fin D) (Fin d × Fin D) ℂ :=
  (1 - Mᴴ * M)ᵀ ⊗ₖ E0 hD

def Cm (hD : 0 < D) (M : Matrix (Fin D) (Fin d) ℂ) : Matrix (Fin d × Fin D) (Fin d × Fin D) ℂ :=
  Pm M + Km hD M

lemma Pm_psd (M : Matrix (Fin D) (Fin d) ℂ) : (Pm M).PosSemidef := by
  have : Pm M = vecMulVec (vecM M) (star (vecM M)) := by
    ext z z'
    simp [Pm, outerVec, vecMulVec_apply]
  rw [this]
  exact posSemidef_vecMulVec_self_star _

lemma Km_psd (hD : 0 < D) (M : Matrix (Fin D) (Fin d) ℂ) (hM : (1 - Mᴴ * M).PosSemidef) :
    (Km hD M).PosSemidef :=
  hM.transpose.kronecker (E0_psd hD)

lemma Cm_psd (hD : 0 < D) (M : Matrix (Fin D) (Fin d) ℂ) (hM : (1 - Mᴴ * M).PosSemidef) :
    (Cm hD M).PosSemidef :=
  (Pm_psd M).add (Km_psd hD M hM)

lemma Cm_trace (hD : 0 < D) (M : Matrix (Fin D) (Fin d) ℂ) (u u' : Fin d) :
    ∑ v : Fin D, Cm hD M (u, v) (u', v) = if u = u' then 1 else 0 := by
  have hP : ∀ v : Fin D, Pm M (u, v) (u', v) = M v u * star (M v u') := fun v => rfl
  have hK : ∀ v : Fin D, Km hD M (u, v) (u', v) =
      (1 - Mᴴ * M : Matrix (Fin d) (Fin d) ℂ) u' u * (if v = ⟨0, hD⟩ then 1 else 0) := by
    intro v
    simp only [Km, kronecker_apply, transpose_apply, E0, diagonal_apply_eq]
  have h1 : ∑ v : Fin D, M v u * star (M v u') = (Mᴴ * M) u' u := by
    rw [mul_apply]
    apply Finset.sum_congr rfl
    intro v _
    rw [conjTranspose_apply, mul_comm]
  have h2 : ∑ v : Fin D, (1 - Mᴴ * M : Matrix (Fin d) (Fin d) ℂ) u' u *
      (if v = ⟨0, hD⟩ then (1 : ℂ) else 0) = (1 - Mᴴ * M : Matrix (Fin d) (Fin d) ℂ) u' u := by
    rw [Finset.sum_eq_single ⟨0, hD⟩]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  have : ∑ v : Fin D, Cm hD M (u, v) (u', v) =
      ∑ v : Fin D, M v u * star (M v u') + ∑ v : Fin D, (1 - Mᴴ * M : Matrix (Fin d) (Fin d) ℂ) u' u *
        (if v = ⟨0, hD⟩ then (1 : ℂ) else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v _
    simp only [Cm, Matrix.add_apply, hP, hK]
  rw [this, h1, h2, Matrix.sub_apply, Matrix.one_apply]
  by_cases h : u = u'
  · subst h; simp
  · rw [if_neg (Ne.symm h), if_neg h]; ring

/-- A product of slot matrices with partial trace `I` is a deterministic comb. -/
lemma tprod_detComb (hD : 0 < D) (n : ℕ) (C : ℕ → Matrix (Fin d × Fin D) (Fin d × Fin D) ℂ)
    (hC : ∀ j, (C j).PosSemidef) (htr : ∀ j u u', ∑ v : Fin D, C j (u, v) (u', v) = if u = u' then 1 else 0) :
    IsDetComb (fun _ => d) (fun _ => D) n (tprod (fun j : Fin n => C j.val)) := by
  refine ⟨tprod_psd _ (fun j => hC j.val), fun k => tprod (fun j : Fin k => C j.val), rfl, ?_, ?_⟩
  · ext x y
    simp only [tprod, of_apply, Finset.univ_eq_empty, Finset.prod_empty, one_apply]
    rw [if_pos (Subsingleton.elim x y)]
  · intro k hk p p' u u'
    simp only [tprod, of_apply]
    have e : ∀ v : Fin D, (∏ j : Fin (k + 1), C j.val
        (Fin.snoc (α := fun j : Fin (k + 1) => Fin ((fun _ => d) j) × Fin ((fun _ => D) j)) p (u, v) j)
        (Fin.snoc (α := fun j : Fin (k + 1) => Fin ((fun _ => d) j) × Fin ((fun _ => D) j)) p' (u', v) j)) =
        (∏ j : Fin k, C j.val (p j) (p' j)) * C k (u, v) (u', v) := by
      intro v
      rw [Fin.prod_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
    simp only [e]
    rw [← Finset.mul_sum, htr k u u', mul_comm]

lemma outer_prod {n : ℕ} (M : Fin n → Matrix (Fin D) (Fin d) ℂ) :
    outerVec (fun x : Fin n → Fin d × Fin D => ∏ i, M i (x i).2 (x i).1) = tprod (fun i => Pm (M i)) := by
  ext x y
  simp only [outerVec, tprod, Pm, vecM, of_apply, star_prod, ← Finset.prod_mul_distrib]

/-- Part 1: a product of contractions is a probabilistic comb. -/
lemma probComb_prod (hD : 0 < D) {n : ℕ} (M : Fin n → Matrix (Fin D) (Fin d) ℂ)
    (hM : ∀ i, (1 - (M i)ᴴ * M i).PosSemidef) :
    IsProbComb (fun _ => d) (fun _ => D) n
      (outerVec (fun x : Fin n → Fin d × Fin D => ∏ i, M i (x i).2 (x i).1)) := by
  rw [outer_prod]
  set Mf : ℕ → Matrix (Fin D) (Fin d) ℂ := fun j => if h : j < n then M ⟨j, h⟩ else 0 with hMf
  have hMf_c : ∀ j, (1 - (Mf j)ᴴ * Mf j).PosSemidef := by
    intro j
    simp only [hMf]
    split_ifs with h
    · exact hM _
    · simp only [conjTranspose_zero, Matrix.mul_zero, sub_zero]; exact PosSemidef.one
  have hY : tprod (fun j : Fin n => Cm hD (Mf j.val)) = tprod (fun i => Pm (M i) + Km hD (M i)) := by
    congr 1
    funext j
    simp only [hMf, dif_pos j.isLt, Fin.eta, Cm]
  refine ⟨tprod_psd _ (fun i => Pm_psd _), tprod (fun j : Fin n => Cm hD (Mf j.val)),
    tprod_detComb hD n (fun j => Cm hD (Mf j)) (fun j => Cm_psd hD _ (hMf_c j))
      (fun j u u' => Cm_trace hD _ u u'), ?_⟩
  rw [hY]
  exact tprod_sub_psd _ _ (fun i => Pm_psd _) (fun i => Km_psd hD _ (hM i))

end CT42

namespace CT42

open scoped Kronecker

variable {d D : ℕ}

lemma integrable_of_cont {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (f : Ω → ℂ) (hf : Continuous f) :
    Integrable f μ := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact Integrable.of_bound hf.aestronglyMeasurable C
    (Filter.Eventually.of_forall (fun x => hC x (Set.mem_univ x)))

lemma integral_psd {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) {ι : Type} [Fintype ι]
    [DecidableEq ι] (Q : Ω → Matrix ι ι ℂ) (hQ : ∀ ω, (Q ω).PosSemidef)
    (hint : ∀ i j, Integrable (fun ω => Q ω i j) μ) :
    (Matrix.of fun i j => ∫ ω, Q ω i j ∂μ).PosSemidef := by
  apply PosSemidef.of_dotProduct_mulVec_nonneg
  · ext i j
    simp only [conjTranspose_apply, of_apply]
    rw [show star (∫ ω, Q ω j i ∂μ) = (starRingEnd ℂ) (∫ ω, Q ω j i ∂μ) from rfl, ← integral_conj]
    congr 1
    ext ω
    have := congrFun (congrFun (hQ ω).isHermitian i) j
    rw [conjTranspose_apply] at this
    exact this
  · intro v
    have hint2 : ∀ i j, Integrable (fun ω => star (v i) * (Q ω i j * v j)) μ :=
      fun i j => ((hint i j).mul_const _).const_mul _
    have e : star v ⬝ᵥ ((Matrix.of fun i j => ∫ ω, Q ω i j ∂μ) *ᵥ v) =
        ∫ ω, star v ⬝ᵥ (Q ω *ᵥ v) ∂μ := by
      simp only [dotProduct, mulVec, of_apply, Pi.star_apply]
      have h1 : (fun ω => ∑ i, star (v i) * ∑ j, Q ω i j * v j) =
          fun ω => ∑ i, ∑ j, star (v i) * (Q ω i j * v j) := by
        funext ω; simp only [Finset.mul_sum]
      rw [h1, integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => hint2 i j))]
      apply Finset.sum_congr rfl
      intro i _
      rw [integral_finset_sum _ (fun j _ => hint2 i j), Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [integral_const_mul, integral_mul_const]
    rw [e]
    have hnn : ∀ ω, 0 ≤ star v ⬝ᵥ (Q ω *ᵥ v) := fun ω => (hQ ω).dotProduct_mulVec_nonneg v
    have hre : ∀ ω, star v ⬝ᵥ (Q ω *ᵥ v) = ((star v ⬝ᵥ (Q ω *ᵥ v)).re : ℂ) := by
      intro ω
      have := hnn ω
      rw [Complex.nonneg_iff] at this
      apply Complex.ext
      · simp
      · simp [← this.2]
    have hfun : (fun ω => star v ⬝ᵥ (Q ω *ᵥ v)) = fun ω => ((star v ⬝ᵥ (Q ω *ᵥ v)).re : ℂ) :=
      funext hre
    rw [hfun, integral_complex_ofReal]
    exact Complex.zero_le_real.mpr (integral_nonneg (fun ω => (Complex.nonneg_iff.mp (hnn ω)).1))

lemma tprod_zero {ι : Type} (C : ℕ → Matrix ι ι ℂ) :
    tprod (fun j : Fin 0 => C j.val) = 1 := by
  ext x y
  simp only [tprod, of_apply, Finset.univ_eq_empty, Finset.prod_empty, one_apply]
  rw [if_pos (Subsingleton.elim x y)]

lemma tprod_step (k : ℕ) (C : ℕ → Matrix (Fin d × Fin D) (Fin d × Fin D) ℂ)
    (htr : ∀ u u', ∑ v : Fin D, C k (u, v) (u', v) = if u = u' then 1 else 0)
    (p p' : CombIdx (fun _ => d) (fun _ => D) k) (u u' : Fin d) :
    ∑ v : Fin D, tprod (fun j : Fin (k + 1) => C j.val)
        (Fin.snoc (α := fun j : Fin (k + 1) => Fin ((fun _ => d) j) × Fin ((fun _ => D) j)) p (u, v))
        (Fin.snoc (α := fun j : Fin (k + 1) => Fin ((fun _ => d) j) × Fin ((fun _ => D) j)) p' (u', v)) =
      (if u = u' then 1 else 0) * tprod (fun j : Fin k => C j.val) p p' := by
  simp only [tprod, of_apply]
  have e : ∀ v : Fin D, (∏ j : Fin (k + 1), C j.val
      (Fin.snoc (α := fun j : Fin (k + 1) => Fin ((fun _ => d) j) × Fin ((fun _ => D) j)) p (u, v) j)
      (Fin.snoc (α := fun j : Fin (k + 1) => Fin ((fun _ => d) j) × Fin ((fun _ => D) j)) p' (u', v) j)) =
      (∏ j : Fin k, C j.val (p j) (p' j)) * C k (u, v) (u', v) := by
    intro v
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
  simp only [e]
  rw [← Finset.mul_sum, htr u u', mul_comm]

lemma Pm_cont {Ω : Type} [TopologicalSpace Ω] (M : Ω → Matrix (Fin D) (Fin d) ℂ)
    (hM : ∀ b a, Continuous fun ω => M ω b a) (z z' : Fin d × Fin D) :
    Continuous fun ω => Pm (M ω) z z' := by
  simp only [Pm, outerVec, vecM, of_apply]
  exact (hM _ _).mul ((hM _ _).star)

lemma Km_cont {Ω : Type} [TopologicalSpace Ω] (hD : 0 < D) (M : Ω → Matrix (Fin D) (Fin d) ℂ)
    (hM : ∀ b a, Continuous fun ω => M ω b a) (z z' : Fin d × Fin D) :
    Continuous fun ω => Km hD (M ω) z z' := by
  have e : ∀ ω, Km hD (M ω) z z' = ((1 : Matrix (Fin d) (Fin d) ℂ) z'.1 z.1 -
      ∑ b, star (M ω b z'.1) * M ω b z.1) * E0 hD z.2 z'.2 := by
    intro ω
    simp only [Km, kroneckerMap_apply, transpose_apply, Matrix.sub_apply, mul_apply,
      conjTranspose_apply]
  simp only [e]
  exact (continuous_const.sub (continuous_finset_sum _
    (fun b _ => ((hM _ _).star).mul (hM _ _)))).mul continuous_const

lemma Cm_cont {Ω : Type} [TopologicalSpace Ω] (hD : 0 < D) (M : Ω → Matrix (Fin D) (Fin d) ℂ)
    (hM : ∀ b a, Continuous fun ω => M ω b a) (z z' : Fin d × Fin D) :
    Continuous fun ω => Cm hD (M ω) z z' := by
  simp only [Cm, Matrix.add_apply]
  exact (Pm_cont M hM z z').add (Km_cont hD M hM z z')

lemma tprod_cont {Ω : Type} [TopologicalSpace Ω] {ι : Type} {k : ℕ} (A : Ω → Fin k → Matrix ι ι ℂ)
    (hA : ∀ j z z', Continuous fun ω => A ω j z z') (x y : Fin k → ι) :
    Continuous fun ω => tprod (A ω) x y := by
  simp only [tprod, of_apply]
  exact continuous_finset_prod _ (fun j _ => hA j _ _)

theorem probComb_avg {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
    [BorelSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (hD : 0 < D) {n : ℕ}
    (M : Ω → Fin n → Matrix (Fin D) (Fin d) ℂ) (hMc : ∀ i b a, Continuous fun ω => M ω i b a)
    (hM : ∀ ω i, (1 - (M ω i)ᴴ * M ω i).PosSemidef) :
    IsProbComb (fun _ => d) (fun _ => D) n (Matrix.of fun x y => ∫ ω,
      outerVec (fun x : Fin n → Fin d × Fin D => ∏ i, M ω i (x i).2 (x i).1) x y ∂μ) := by
  set Mf : Ω → ℕ → Matrix (Fin D) (Fin d) ℂ := fun ω j => if h : j < n then M ω ⟨j, h⟩ else 0
    with hMf
  have hMfc : ∀ j b a, Continuous fun ω => Mf ω j b a := by
    intro j b a
    simp only [hMf]
    split_ifs with h
    · exact hMc _ b a
    · exact continuous_const
  have hMfp : ∀ ω j, (1 - (Mf ω j)ᴴ * Mf ω j).PosSemidef := by
    intro ω j
    simp only [hMf]
    split_ifs with h
    · exact hM ω _
    · simp only [conjTranspose_zero, Matrix.mul_zero, sub_zero]; exact PosSemidef.one
  set Ξ : Ω → (k : ℕ) → Matrix (Fin k → Fin d × Fin D) (Fin k → Fin d × Fin D) ℂ :=
    fun ω k => tprod (fun j : Fin k => Cm hD (Mf ω j.val)) with hΞ
  have hΞc : ∀ k x y, Continuous fun ω => Ξ ω k x y := by
    intro k x y
    exact tprod_cont (fun ω (j : Fin k) => Cm hD (Mf ω j.val))
      (fun j z z' => Cm_cont hD (fun ω => Mf ω j.val) (hMfc j.val) z z') x y
  have hΞi : ∀ k x y, Integrable (fun ω => Ξ ω k x y) μ :=
    fun k x y => integrable_of_cont μ _ (hΞc k x y)
  set X : Ω → Matrix (Fin n → Fin d × Fin D) (Fin n → Fin d × Fin D) ℂ :=
    fun ω => tprod (fun i => Pm (M ω i)) with hX
  have hXc : ∀ x y, Continuous fun ω => X ω x y := by
    intro x y
    exact tprod_cont (fun ω i => Pm (M ω i)) (fun i z z' => Pm_cont (fun ω => M ω i) (hMc i) z z') x y
  have hXi : ∀ x y, Integrable (fun ω => X ω x y) μ := fun x y => integrable_of_cont μ _ (hXc x y)
  have htarget : (Matrix.of fun x y => ∫ ω,
      outerVec (fun x : Fin n → Fin d × Fin D => ∏ i, M ω i (x i).2 (x i).1) x y ∂μ) =
      Matrix.of fun x y => ∫ ω, X ω x y ∂μ := by
    ext x y
    simp only [of_apply, hX, outer_prod]
  have hYX : ∀ ω, Ξ ω n = tprod (fun i => Pm (M ω i) + Km hD (M ω i)) := by
    intro ω
    simp only [hΞ]
    congr 1
    funext j
    simp only [hMf, dif_pos j.isLt, Fin.eta, Cm]
  rw [htarget]
  refine ⟨integral_psd μ X (fun ω => tprod_psd _ (fun i => Pm_psd _)) hXi,
    Matrix.of fun x y => ∫ ω, Ξ ω n x y ∂μ,
    ⟨integral_psd μ (fun ω => Ξ ω n)
      (fun ω => tprod_psd _ (fun j => Cm_psd hD _ (hMfp ω j.val))) (hΞi n),
     fun k => Matrix.of fun x y => ∫ ω, Ξ ω k x y ∂μ, rfl, ?_, ?_⟩, ?_⟩
  · ext x y
    have h0 : ∀ ω, Ξ ω 0 = 1 := fun ω => tprod_zero (fun j => Cm hD (Mf ω j))
    have hr : μ.real Set.univ = 1 := by simp [Measure.real, measure_univ]
    simp only [of_apply, h0, integral_const, hr, one_smul]
  · intro k hk p p' u u'
    simp only [of_apply]
    rw [← integral_finset_sum _ (fun v _ => hΞi (k + 1) _ _)]
    have e : (fun ω => ∑ v : Fin D, Ξ ω (k + 1)
        (Fin.snoc (α := fun j : Fin (k + 1) => Fin ((fun _ => d) j) × Fin ((fun _ => D) j)) p (u, v))
        (Fin.snoc (α := fun j : Fin (k + 1) => Fin ((fun _ => d) j) × Fin ((fun _ => D) j)) p' (u', v))) =
        fun ω => (if u = u' then 1 else 0) * Ξ ω k p p' := by
      funext ω
      exact tprod_step k (fun j => Cm hD (Mf ω j)) (fun u u' => Cm_trace hD _ u u') p p' u u'
    rw [e, integral_const_mul]
  · have : (Matrix.of fun x y => ∫ ω, Ξ ω n x y ∂μ) - (Matrix.of fun x y => ∫ ω, X ω x y ∂μ) =
        Matrix.of fun x y => ∫ ω, (Ξ ω n - X ω) x y ∂μ := by
      ext x y
      simp only [Matrix.sub_apply, of_apply]
      rw [integral_sub (hΞi n x y) (hXi x y)]
    rw [this]
    apply integral_psd μ (fun ω => Ξ ω n - X ω)
    · intro ω
      rw [hYX ω]
      exact tprod_sub_psd _ _ (fun i => Pm_psd _) (fun i => Km_psd hD _ (hM ω i))
    · intro x y
      simp only [Matrix.sub_apply]
      exact (hΞi n x y).sub (hXi x y)

end CT42

namespace CT45

open scoped Kronecker
open CT42

variable {d D : ℕ}

def hb (d : ℕ) {D : ℕ} (b : Fin D) : ℕ := if d ≤ (b : ℕ) then 1 else 0

def cnt (d : ℕ) {D k : ℕ} (x : Fin k → Fin d × Fin D) : ℕ := ∑ j, hb d (x j).2

lemma cnt_snoc {k : ℕ} (x : Fin (k + 1) → Fin d × Fin D) :
    cnt d x = cnt d (Fin.init x) + hb d (x (Fin.last k)).2 := by
  unfold cnt
  rw [Fin.sum_univ_castSucc]
  rfl

lemma cnt_snoc' {k : ℕ} (p : Fin k → Fin d × Fin D) (z : Fin d × Fin D) :
    cnt d (Fin.snoc (α := fun _ => Fin d × Fin D) p z) = cnt d p + hb d z.2 := by
  rw [cnt_snoc, Fin.init_snoc, Fin.snoc_last]

variable (hD : 0 < D) (M₀ M₁ : Matrix (Fin D) (Fin d) ℂ) (al be : ℕ → ℕ → ℝ)

noncomputable def Amp (j c : ℕ) (z : Fin d × Fin D) : ℂ :=
  (al j c : ℂ) * M₀ z.2 z.1 + (be j c : ℂ) * M₁ z.2 z.1

noncomputable def Dfc (j c : ℕ) : Matrix (Fin d) (Fin d) ℂ :=
  1 - ((al j c ^ 2 : ℝ) : ℂ) • (M₀ᴴ * M₀) - ((be j c ^ 2 : ℝ) : ℂ) • (M₁ᴴ * M₁)

lemma Dfc_psd (j c : ℕ) (h0 : (1 - M₀ᴴ * M₀).PosSemidef) (h1 : (1 - M₁ᴴ * M₁).PosSemidef)
    (hab : al j c ^ 2 + be j c ^ 2 ≤ 1) : (Dfc M₀ M₁ al be j c).PosSemidef := by
  have e : Dfc M₀ M₁ al be j c = ((al j c ^ 2 : ℝ) : ℂ) • (1 - M₀ᴴ * M₀) +
      ((be j c ^ 2 : ℝ) : ℂ) • (1 - M₁ᴴ * M₁) + ((1 - al j c ^ 2 - be j c ^ 2 : ℝ) : ℂ) • 1 := by
    unfold Dfc
    simp only [smul_sub, Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
    abel
  rw [e]
  refine ((h0.smul ?_).add (h1.smul ?_)).add (PosSemidef.one.smul ?_)
  · exact Complex.zero_le_real.mpr (by positivity)
  · exact Complex.zero_le_real.mpr (by positivity)
  · exact Complex.zero_le_real.mpr (by linarith)

variable (Bm : ℕ → ℕ → Matrix (Fin d) (Fin d) ℂ)

noncomputable def wv (j r : ℕ) {k : ℕ} (rr : Fin d) (x : Fin (k + 1) → Fin d × Fin D) : ℂ :=
  (if (x (Fin.last k)).2 = ⟨0, hD⟩ then 1 else 0) *
    star (Bm j (cnt d (Fin.init x)) rr (x (Fin.last k)).1)

noncomputable def coh (k : ℕ) (Z : Matrix (Fin k → Fin d × Fin D) (Fin k → Fin d × Fin D) ℂ) :
    Matrix (Fin (k + 1) → Fin d × Fin D) (Fin (k + 1) → Fin d × Fin D) ℂ :=
  Matrix.of fun x y => Z (Fin.init x) (Fin.init y) *
    Amp M₀ M₁ al be k (cnt d (Fin.init x)) (x (Fin.last k)) *
    star (Amp M₀ M₁ al be k (cnt d (Fin.init y)) (y (Fin.last k)))

noncomputable def leak (k : ℕ) (Z : Matrix (Fin k → Fin d × Fin D) (Fin k → Fin d × Fin D) ℂ) :
    Matrix (Fin (k + 1) → Fin d × Fin D) (Fin (k + 1) → Fin d × Fin D) ℂ :=
  Matrix.of fun x y => ∑ rr : Fin d, Z (Fin.init x) (Fin.init y) *
    wv hD Bm k 0 rr x * star (wv hD Bm k 0 rr y)

noncomputable def Gm : (k : ℕ) → Matrix (Fin k → Fin d × Fin D) (Fin k → Fin d × Fin D) ℂ
  | 0 => 1
  | k + 1 => coh M₀ M₁ al be k (Gm k) + leak hD Bm k (Gm k)

noncomputable def Xi (k : ℕ) : Matrix (Fin k → Fin d × Fin D) (Fin k → Fin d × Fin D) ℂ :=
  Matrix.of fun x y => (if cnt d x = cnt d y then 1 else 0) * Gm hD M₀ M₁ al be Bm k x y

noncomputable def phi : (k : ℕ) → (Fin k → Fin d × Fin D) → ℂ
  | 0 => fun _ => 1
  | k + 1 => fun x => phi k (Fin.init x) * Amp M₀ M₁ al be k (cnt d (Fin.init x)) (x (Fin.last k))

lemma indic_sum {k : ℕ} (x y : Fin k → Fin d × Fin D) :
    (if cnt d x = cnt d y then (1 : ℂ) else 0) =
      ∑ c ∈ Finset.range (k + 1), (if cnt d x = c then 1 else 0) * (if cnt d y = c then 1 else 0) := by
  have hx : cnt d x ≤ k := by
    unfold cnt
    calc ∑ j, hb d (x j).2 ≤ ∑ _j : Fin k, 1 := Finset.sum_le_sum (fun j _ => by
          unfold hb; split_ifs <;> omega)
      _ = k := by simp
  rw [Finset.sum_eq_single (cnt d x)]
  · by_cases h : cnt d x = cnt d y
    · rw [if_pos h, if_pos rfl, if_pos h.symm, one_mul]
    · rw [if_neg h, if_pos rfl, if_neg (Ne.symm h), mul_zero]
  · intro c _ hc
    rw [if_neg (Ne.symm hc), zero_mul]
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

lemma coh_psd (k : ℕ) (Z : Matrix (Fin k → Fin d × Fin D) (Fin k → Fin d × Fin D) ℂ)
    (hZ : Z.PosSemidef) : (coh M₀ M₁ al be k Z).PosSemidef := by
  have e : coh M₀ M₁ al be k Z =
      Matrix.diagonal (fun x : Fin (k + 1) → Fin d × Fin D =>
        Amp M₀ M₁ al be k (cnt d (Fin.init x)) (x (Fin.last k))) *
      Z.submatrix Fin.init Fin.init *
      (Matrix.diagonal (fun x : Fin (k + 1) → Fin d × Fin D =>
        Amp M₀ M₁ al be k (cnt d (Fin.init x)) (x (Fin.last k))))ᴴ := by
    ext x y
    simp only [coh, of_apply, diagonal_mul, mul_diagonal, diagonal_conjTranspose, submatrix_apply,
      Pi.star_apply]
    ring
  rw [e]
  exact (hZ.submatrix _).mul_mul_conjTranspose_same _

lemma leak_psd (k : ℕ) (Z : Matrix (Fin k → Fin d × Fin D) (Fin k → Fin d × Fin D) ℂ)
    (hZ : Z.PosSemidef) : (leak hD Bm k Z).PosSemidef := by
  have e : leak hD Bm k Z = ∑ rr : Fin d,
      Matrix.diagonal (fun x : Fin (k + 1) → Fin d × Fin D => wv hD Bm k 0 rr x) *
      Z.submatrix Fin.init Fin.init *
      (Matrix.diagonal (fun x : Fin (k + 1) → Fin d × Fin D => wv hD Bm k 0 rr x))ᴴ := by
    ext x y
    simp only [leak, of_apply, Matrix.sum_apply, diagonal_mul, mul_diagonal, diagonal_conjTranspose,
      submatrix_apply, Pi.star_apply]
    apply Finset.sum_congr rfl
    intro rr _
    ring
  rw [e]
  exact posSemidef_sum _ (fun rr _ => (hZ.submatrix _).mul_mul_conjTranspose_same _)

lemma Gm_psd (k : ℕ) : (Gm hD M₀ M₁ al be Bm k).PosSemidef := by
  induction k with
  | zero => exact PosSemidef.one
  | succ k ih => exact (coh_psd M₀ M₁ al be k _ ih).add (leak_psd hD Bm k _ ih)

lemma proj_psd {k : ℕ} (Z : Matrix (Fin k → Fin d × Fin D) (Fin k → Fin d × Fin D) ℂ)
    (hZ : Z.PosSemidef) :
    (Matrix.of fun x y => (if cnt d x = cnt d y then (1 : ℂ) else 0) * Z x y).PosSemidef := by
  have e : (Matrix.of fun x y => (if cnt d x = cnt d y then (1 : ℂ) else 0) * Z x y) =
      ∑ c ∈ Finset.range (k + 1),
        Matrix.diagonal (fun x : Fin k → Fin d × Fin D => if cnt d x = c then (1 : ℂ) else 0) * Z *
        (Matrix.diagonal (fun x : Fin k → Fin d × Fin D => if cnt d x = c then (1 : ℂ) else 0))ᴴ := by
    ext x y
    simp only [of_apply, Matrix.sum_apply, diagonal_mul, mul_diagonal, diagonal_conjTranspose,
      Pi.star_apply]
    rw [indic_sum x y, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro c _
    have hs : star (if cnt d y = c then (1 : ℂ) else 0) = if cnt d y = c then 1 else 0 := by
      split_ifs <;> simp
    rw [hs]
    ring
  rw [e]
  exact posSemidef_sum _ (fun c _ => hZ.mul_mul_conjTranspose_same _)

end CT45

namespace CT45

open scoped Kronecker
open CT42

variable {d D : ℕ} (hD : 0 < D) (M₀ M₁ : Matrix (Fin D) (Fin d) ℂ) (al be : ℕ → ℕ → ℝ)
  (Bm : ℕ → ℕ → Matrix (Fin d) (Fin d) ℂ)

lemma Xi_psd (k : ℕ) : (Xi hD M₀ M₁ al be Bm k).PosSemidef :=
  proj_psd _ (Gm_psd hD M₀ M₁ al be Bm k)

lemma Xi_zero : Xi hD M₀ M₁ al be Bm 0 = 1 := by
  ext x y
  have hxy : x = y := Subsingleton.elim x y
  subst hxy
  simp [Xi, Gm]

lemma amp_trace (hlow : ∀ (b : Fin D) (a : Fin d), d ≤ (b : ℕ) → M₀ b a = 0) (hhigh : ∀ (b : Fin D) (a : Fin d), (b : ℕ) < d → M₁ b a = 0)
    (j c : ℕ) (u u' : Fin d) :
    ∑ v : Fin D, Amp M₀ M₁ al be j c (u, v) * star (Amp M₀ M₁ al be j c (u', v)) =
      ((al j c ^ 2 : ℝ) : ℂ) * (M₀ᴴ * M₀) u' u + ((be j c ^ 2 : ℝ) : ℂ) * (M₁ᴴ * M₁) u' u := by
  simp only [mul_apply, conjTranspose_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  simp only [Amp]
  by_cases hv : d ≤ (v : ℕ)
  · rw [hlow v u hv, hlow v u' hv]
    simp only [mul_zero, zero_add, star_add, star_mul', Complex.star_def, Complex.conj_ofReal]
    push_cast
    ring
  · rw [hhigh v u (by omega), hhigh v u' (by omega)]
    simp only [mul_zero, add_zero, star_mul', Complex.star_def, Complex.conj_ofReal]
    push_cast
    ring

lemma leak_trace (h0d : 0 < d) (j c : ℕ) (hc : (Bm j c)ᴴ * Bm j c = (Dfc M₀ M₁ al be j c)ᵀ) (u u' : Fin d) :
    ∑ v : Fin D, ∑ rr : Fin d,
      ((if (v : Fin D) = ⟨0, hD⟩ then 1 else 0) * star (Bm j c rr u)) *
      star ((if (v : Fin D) = ⟨0, hD⟩ then 1 else 0) * star (Bm j c rr u')) =
      Dfc M₀ M₁ al be j c u' u := by
  rw [Finset.sum_eq_single ⟨0, hD⟩]
  · simp only [if_true, one_mul, star_star]
    have := congrFun (congrFun hc u) u'
    rw [mul_apply, transpose_apply] at this
    rw [← this]
    apply Finset.sum_congr rfl
    intro rr _
    rw [conjTranspose_apply]
  · intro v _ hv
    apply Finset.sum_eq_zero
    intro rr _
    rw [if_neg hv]
    simp
  · intro h; exact absurd (Finset.mem_univ _) h

lemma Xi_trace (h0d : 0 < d) (hlow : ∀ (b : Fin D) (a : Fin d), d ≤ (b : ℕ) → M₀ b a = 0)
    (hhigh : ∀ (b : Fin D) (a : Fin d), (b : ℕ) < d → M₁ b a = 0)
    (hc : ∀ j c, (Bm j c)ᴴ * Bm j c = (Dfc M₀ M₁ al be j c)ᵀ)
    (k : ℕ) (p p' : Fin k → Fin d × Fin D) (u u' : Fin d) :
    ∑ v : Fin D, Xi hD M₀ M₁ al be Bm (k + 1) (Fin.snoc (α := fun _ => Fin d × Fin D) p (u, v))
        (Fin.snoc (α := fun _ => Fin d × Fin D) p' (u', v)) =
      (if u = u' then 1 else 0) * Xi hD M₀ M₁ al be Bm k p p' := by
  simp only [Xi, Gm, of_apply, Matrix.add_apply, coh, leak, wv, cnt_snoc', Fin.init_snoc,
    Fin.snoc_last]
  by_cases hcc : cnt d p = cnt d p'
  · simp only [hcc, if_true, one_mul]
    have e : ∀ v : Fin D, (Gm hD M₀ M₁ al be Bm k p p' * Amp M₀ M₁ al be k (cnt d p') (u, v) *
        star (Amp M₀ M₁ al be k (cnt d p') (u', v)) +
        ∑ rr : Fin d, Gm hD M₀ M₁ al be Bm k p p' *
          ((if (v : Fin D) = ⟨0, hD⟩ then 1 else 0) * star (Bm k (cnt d p') rr u)) *
          star ((if (v : Fin D) = ⟨0, hD⟩ then 1 else 0) * star (Bm k (cnt d p') rr u'))) =
        Gm hD M₀ M₁ al be Bm k p p' * (Amp M₀ M₁ al be k (cnt d p') (u, v) *
          star (Amp M₀ M₁ al be k (cnt d p') (u', v)) +
          ∑ rr : Fin d, ((if (v : Fin D) = ⟨0, hD⟩ then 1 else 0) *
            star (Bm k (cnt d p') rr u)) *
            star ((if (v : Fin D) = ⟨0, hD⟩ then 1 else 0) * star (Bm k (cnt d p') rr u'))) := by
      intro v
      rw [mul_add, Finset.mul_sum]
      congr 1
      · ring
      · apply Finset.sum_congr rfl; intro rr _; ring
    simp only [e]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, amp_trace M₀ M₁ al be hlow hhigh,
      leak_trace hD M₀ M₁ al be Bm h0d k _ (hc k _)]
    simp only [Dfc, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, one_apply]
    by_cases huu : u = u'
    · subst huu; simp only [if_true]; ring
    · rw [if_neg (Ne.symm huu), if_neg huu]; ring
  · have h1 : ∀ v : Fin D, ¬ (cnt d p + hb d v = cnt d p' + hb d v) := fun v h => hcc (by omega)
    simp only [h1, hcc, if_false, zero_mul, zero_add, mul_zero]
    apply Finset.sum_eq_zero
    intro v _
    rfl

lemma coh_outer (k : ℕ) :
    coh M₀ M₁ al be k (outerVec (phi M₀ M₁ al be k)) = outerVec (phi M₀ M₁ al be (k + 1)) := by
  ext x y
  simp only [coh, outerVec, phi, of_apply, star_mul']
  ring

lemma coh_sub (k : ℕ) (Z Z' : Matrix (Fin k → Fin d × Fin D) (Fin k → Fin d × Fin D) ℂ) :
    coh M₀ M₁ al be k Z - coh M₀ M₁ al be k Z' = coh M₀ M₁ al be k (Z - Z') := by
  ext x y
  simp only [coh, of_apply, Matrix.sub_apply]
  ring

lemma Gm_dom (k : ℕ) : (Gm hD M₀ M₁ al be Bm k - outerVec (phi M₀ M₁ al be k)).PosSemidef := by
  induction k with
  | zero =>
    have : Gm hD M₀ M₁ al be Bm 0 - outerVec (phi M₀ M₁ al be 0) = 0 := by
      ext x y
      have hxy : x = y := Subsingleton.elim x y
      subst hxy
      simp [Gm, phi, outerVec]
    rw [this]; exact PosSemidef.zero
  | succ k ih =>
    have e : Gm hD M₀ M₁ al be Bm (k + 1) - outerVec (phi M₀ M₁ al be (k + 1)) =
        coh M₀ M₁ al be k (Gm hD M₀ M₁ al be Bm k - outerVec (phi M₀ M₁ al be k)) +
          leak hD Bm k (Gm hD M₀ M₁ al be Bm k) := by
      rw [← coh_sub, coh_outer]
      simp only [Gm]
      abel
    rw [e]
    exact (coh_psd M₀ M₁ al be k _ ih).add (leak_psd hD Bm k _ (Gm_psd hD M₀ M₁ al be Bm k))

/-- The post-selected coherent vector. -/
noncomputable def phiI (n i : ℕ) : (Fin n → Fin d × Fin D) → ℂ :=
  fun x => (if cnt d x = i then 1 else 0) * phi M₀ M₁ al be n x

lemma Xi_dom (n i : ℕ) (hi : i ≤ n) :
    (Xi hD M₀ M₁ al be Bm n - outerVec (phiI M₀ M₁ al be n i)).PosSemidef := by
  have e : Xi hD M₀ M₁ al be Bm n - outerVec (phiI M₀ M₁ al be n i) =
      (Matrix.of fun x y => (if cnt d x = cnt d y then (1 : ℂ) else 0) *
        (Gm hD M₀ M₁ al be Bm n - outerVec (phi M₀ M₁ al be n)) x y) +
      ∑ c ∈ (Finset.range (n + 1)).erase i, outerVec (phiI M₀ M₁ al be n c) := by
    ext x y
    simp only [Xi, of_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.sum_apply, outerVec, phiI]
    have hsum := indic_sum x y
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))] at hsum
    have : ∑ c ∈ (Finset.range (n + 1)).erase i,
        (if cnt d x = c then (1 : ℂ) else 0) * phi M₀ M₁ al be n x *
          star ((if cnt d y = c then (1 : ℂ) else 0) * phi M₀ M₁ al be n y) =
        (∑ c ∈ (Finset.range (n + 1)).erase i,
          (if cnt d x = c then (1 : ℂ) else 0) * (if cnt d y = c then (1 : ℂ) else 0)) *
          (phi M₀ M₁ al be n x * star (phi M₀ M₁ al be n y)) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro c _
      have hs : star (if cnt d y = c then (1 : ℂ) else 0) = if cnt d y = c then 1 else 0 := by
        split_ifs <;> simp
      rw [star_mul', hs]
      ring
    rw [this]
    have hs : star (if cnt d y = i then (1 : ℂ) else 0) = if cnt d y = i then 1 else 0 := by
      split_ifs <;> simp
    rw [star_mul', hs]
    have key : (if cnt d x = cnt d y then (1 : ℂ) else 0) =
        (if cnt d x = i then 1 else 0) * (if cnt d y = i then 1 else 0) +
        ∑ c ∈ (Finset.range (n + 1)).erase i,
          (if cnt d x = c then (1 : ℂ) else 0) * (if cnt d y = c then (1 : ℂ) else 0) := hsum
    rw [key]
    ring
  rw [e]
  refine (proj_psd _ (Gm_dom hD M₀ M₁ al be Bm n)).add (posSemidef_sum _ (fun c _ => ?_))
  have : outerVec (phiI M₀ M₁ al be n c) = vecMulVec (phiI M₀ M₁ al be n c) (star (phiI M₀ M₁ al be n c)) := by
    ext x y; simp [outerVec, vecMulVec_apply]
  rw [this]
  exact posSemidef_vecMulVec_self_star _

include hD in
theorem probComb_counter (h0d : 0 < d) (hlow : ∀ (b : Fin D) (a : Fin d), d ≤ (b : ℕ) → M₀ b a = 0)
    (hhigh : ∀ (b : Fin D) (a : Fin d), (b : ℕ) < d → M₁ b a = 0)
    (hc : ∀ j c, (Bm j c)ᴴ * Bm j c = (Dfc M₀ M₁ al be j c)ᵀ)
    (n i : ℕ) (hi : i ≤ n) :
    IsProbComb (fun _ => d) (fun _ => D) n (outerVec (phiI M₀ M₁ al be n i)) := by
  refine ⟨?_, Xi hD M₀ M₁ al be Bm n, ⟨Xi_psd hD M₀ M₁ al be Bm n, fun k => Xi hD M₀ M₁ al be Bm k, rfl,
    Xi_zero hD M₀ M₁ al be Bm, fun k hk p p' u u' => Xi_trace hD M₀ M₁ al be Bm h0d hlow hhigh hc k p p' u u'⟩,
    Xi_dom hD M₀ M₁ al be Bm n i hi⟩
  have : outerVec (phiI M₀ M₁ al be n i) = vecMulVec (phiI M₀ M₁ al be n i) (star (phiI M₀ M₁ al be n i)) := by
    ext x y; simp [outerVec, vecMulVec_apply]
  rw [this]
  exact posSemidef_vecMulVec_self_star _

end CT45

namespace CT45

open CT42

variable {d D : ℕ}

noncomputable def pr (n i j c : ℕ) : ℝ :=
  if j < n then min (max ((i : ℝ) - c) 0) ((n : ℝ) - j) / ((n : ℝ) - j) else 0

lemma pr_nonneg (n i j c : ℕ) : 0 ≤ pr n i j c := by
  unfold pr
  split_ifs with h
  · have hj : (j : ℝ) < n := by exact_mod_cast h
    apply div_nonneg
    · exact le_min (le_max_right _ _) (by linarith)
    · linarith
  · exact le_refl 0

lemma pr_le_one (n i j c : ℕ) : pr n i j c ≤ 1 := by
  unfold pr; split_ifs with h
  · have hj : (j : ℝ) < n := by exact_mod_cast h
    rw [div_le_one (by linarith)]
    exact min_le_right _ _
  · norm_num

noncomputable def beA (n i : ℕ) (j c : ℕ) : ℝ := Real.sqrt (pr n i j c)
noncomputable def alA (n i : ℕ) (j c : ℕ) : ℝ := Real.sqrt (1 - pr n i j c)

lemma ab_sq (n i j c : ℕ) : alA n i j c ^ 2 + beA n i j c ^ 2 ≤ 1 := by
  unfold alA beA
  rw [Real.sq_sqrt (by linarith [pr_le_one n i j c]), Real.sq_sqrt (pr_nonneg n i j c)]
  linarith

def high (d : ℕ) {D : ℕ} (b : Fin D) : Prop := d ≤ (b : ℕ)

instance (b : Fin D) : Decidable (high d b) := by unfold high; infer_instance

/-- The coefficient part of `phi`. -/
noncomputable def cf (al be : ℕ → ℕ → ℝ) : (k : ℕ) → (Fin k → Fin d × Fin D) → ℝ
  | 0 => fun _ => 1
  | k + 1 => fun x => cf al be k (Fin.init x) *
      (if high d (x (Fin.last k)).2 then be k (cnt d (Fin.init x)) else al k (cnt d (Fin.init x)))

def prodM (M₀ M₁ : Matrix (Fin D) (Fin d) ℂ) {k : ℕ} (x : Fin k → Fin d × Fin D) : ℂ :=
  ∏ j, (if high d (x j).2 then M₁ else M₀) (x j).2 (x j).1

lemma prodM_snoc (M₀ M₁ : Matrix (Fin D) (Fin d) ℂ) {k : ℕ} (x : Fin (k + 1) → Fin d × Fin D) :
    prodM M₀ M₁ x = prodM M₀ M₁ (Fin.init x) *
      (if high d (x (Fin.last k)).2 then M₁ else M₀) (x (Fin.last k)).2 (x (Fin.last k)).1 := by
  unfold prodM
  rw [Fin.prod_univ_castSucc]
  rfl

lemma phi_eq (M₀ M₁ : Matrix (Fin D) (Fin d) ℂ) (al be : ℕ → ℕ → ℝ)
    (hlow : ∀ (b : Fin D) (a : Fin d), d ≤ (b : ℕ) → M₀ b a = 0)
    (hhigh : ∀ (b : Fin D) (a : Fin d), (b : ℕ) < d → M₁ b a = 0) (k : ℕ)
    (x : Fin k → Fin d × Fin D) :
    phi M₀ M₁ al be k x = (cf al be k x : ℂ) * prodM M₀ M₁ x := by
  induction k with
  | zero => simp [phi, cf, prodM]
  | succ k ih =>
    simp only [phi, cf]
    rw [ih (Fin.init x), prodM_snoc]
    simp only [Amp]
    by_cases hh : high d (x (Fin.last k)).2
    · have h1 : M₀ (x (Fin.last k)).2 (x (Fin.last k)).1 = 0 := hlow _ _ hh
      simp only [hh, if_true, h1, mul_zero, zero_add]
      push_cast
      ring
    · have h1 : M₁ (x (Fin.last k)).2 (x (Fin.last k)).1 = 0 := hhigh _ _ (by unfold high at hh; omega)
      simp only [hh, if_false, h1, mul_zero, add_zero]
      push_cast
      ring

lemma cnt_le_k {k : ℕ} (x : Fin k → Fin d × Fin D) : cnt d x ≤ k := by
  unfold cnt
  calc ∑ j, hb d (x j).2 ≤ ∑ _j : Fin k, 1 := Finset.sum_le_sum (fun j _ => by
        unfold hb; split_ifs <;> omega)
    _ = k := by simp

lemma cf_eq (n i : ℕ) (hi : i ≤ n) : ∀ k, k ≤ n → ∀ x : Fin k → Fin d × Fin D,
    cnt d x ≤ i → i - cnt d x ≤ n - k →
    cf (alA n i) (beA n i) k x =
      Real.sqrt (((n - k).choose (i - cnt d x) : ℝ) / (n.choose i : ℝ)) := by
  have hC : (0 : ℝ) < (n.choose i : ℝ) := by exact_mod_cast Nat.choose_pos hi
  intro k
  induction k with
  | zero =>
    intro _ x _ _
    have : cnt d x = 0 := by unfold cnt; simp
    simp [cf, this, div_self (ne_of_gt hC)]
  | succ k ih =>
    intro hk x h1 h2
    have hc := cnt_snoc x
    set c₀ := cnt d (Fin.init x) with hc₀
    have hih := ih (by omega) (Fin.init x) (by unfold hb at hc; split_ifs at hc <;> omega)
      (by unfold hb at hc; split_ifs at hc <;> omega)
    simp only [cf]
    rw [hih]
    have hkn : k < n := by omega
    have hm : ((n : ℝ) - k) = ((n - k : ℕ) : ℝ) := by push_cast [Nat.cast_sub hkn.le]; ring
    have hpr : pr n i k c₀ = ((i - c₀ : ℕ) : ℝ) / ((n - k : ℕ) : ℝ) := by
      unfold pr
      rw [if_pos hkn, hm]
      have hs : c₀ ≤ i := by unfold hb at hc; split_ifs at hc <;> omega
      have hsm : i - c₀ ≤ n - k := by unfold hb at hc; split_ifs at hc <;> omega
      rw [show ((i : ℝ) - c₀) = ((i - c₀ : ℕ) : ℝ) by push_cast [Nat.cast_sub hs]; ring]
      rw [max_eq_left (by positivity), min_eq_left (by exact_mod_cast hsm)]
    have hm0 : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - k)
    by_cases hh : high d (x (Fin.last k)).2
    · simp only [hh, if_true, beA]
      rw [show pr n i k (cnt d (Fin.init x)) = ((i - c₀ : ℕ) : ℝ) / ((n - k : ℕ) : ℝ) from hpr]
      have hb1 : hb d (x (Fin.last k)).2 = 1 := by unfold hb; unfold high at hh; simp [hh]
      rw [hb1] at hc
      have hs1 : 1 ≤ i - c₀ := by omega
      rw [← Real.sqrt_mul (by positivity)]
      congr 1
      obtain ⟨m, hm'⟩ : ∃ m, n - k = m + 1 := ⟨n - k - 1, by omega⟩
      obtain ⟨s, hs'⟩ : ∃ s, i - c₀ = s + 1 := ⟨i - c₀ - 1, by omega⟩
      have e1 : n - (k + 1) = m := by omega
      have e2 : i - cnt d x = s := by omega
      rw [e1, e2, hm', hs']
      have key := Nat.add_one_mul_choose_eq m s
      have key'' : (((m + 1).choose (s + 1) : ℕ) : ℝ) * ((s + 1 : ℕ) : ℝ) =
          ((m + 1 : ℕ) : ℝ) * ((m.choose s : ℕ) : ℝ) := by exact_mod_cast key.symm
      have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hCp : (0 : ℝ) < ((n.choose i : ℕ) : ℝ) := hC
      rw [div_mul_div_comm, key'', div_eq_div_iff (by positivity) (by positivity)]
      ring
    · simp only [hh, if_false, alA]
      rw [show pr n i k (cnt d (Fin.init x)) = ((i - c₀ : ℕ) : ℝ) / ((n - k : ℕ) : ℝ) from hpr]
      have hb0 : hb d (x (Fin.last k)).2 = 0 := by unfold hb; unfold high at hh; simp [hh]
      rw [hb0] at hc
      have hsm : i - c₀ + 1 ≤ n - k := by omega
      rw [← Real.sqrt_mul (by positivity)]
      congr 1
      obtain ⟨m, hm'⟩ : ∃ m, n - k = m + 1 := ⟨n - k - 1, by omega⟩
      have e1 : n - (k + 1) = m := by omega
      have e2 : i - cnt d x = i - c₀ := by omega
      rw [e1, e2, hm']
      have key := Nat.choose_mul_succ_eq m (i - c₀)
      have hsle : i - c₀ ≤ m := by omega
      have key'' : (((m + 1).choose (i - c₀) : ℕ) : ℝ) * ((m + 1 - (i - c₀) : ℕ) : ℝ) =
          ((m.choose (i - c₀) : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) := by exact_mod_cast key.symm
      have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have h1' : (1 - ((i - c₀ : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) =
          ((m + 1 - (i - c₀) : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (show i - c₀ ≤ m + 1 by omega)]
        field_simp
      have hCp : (0 : ℝ) < ((n.choose i : ℕ) : ℝ) := hC
      rw [h1', div_mul_div_comm, key'', div_eq_div_iff (by positivity) (by positivity)]
      ring

end CT45

namespace CT45

open CT42

variable {d D : ℕ}

lemma cnt_eq_card {k : ℕ} (x : Fin k → Fin d × Fin D) :
    cnt d x = (Finset.univ.filter (fun j => high d (x j).2)).card := by
  unfold cnt hb
  rw [Finset.card_filter]
  rfl

lemma sum_prodVec (M₀ M₁ : Matrix (Fin D) (Fin d) ℂ)
    (hlow : ∀ (b : Fin D) (a : Fin d), d ≤ (b : ℕ) → M₀ b a = 0)
    (hhigh : ∀ (b : Fin D) (a : Fin d), (b : ℕ) < d → M₁ b a = 0) (n i : ℕ)
    (x : Fin n → Fin d × Fin D) :
    ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = i),
      prodVec S M₀ M₁ x = if cnt d x = i then prodM M₀ M₁ x else 0 := by
  set H := Finset.univ.filter (fun j => high d (x j).2) with hH
  have hS : ∀ S : Finset (Fin n), prodVec S M₀ M₁ x = if S = H then prodM M₀ M₁ x else 0 := by
    intro S
    split_ifs with h
    · subst h
      unfold prodVec prodM
      apply Finset.prod_congr rfl
      intro j _
      simp only [hH, Finset.mem_filter, Finset.mem_univ, true_and]
    · obtain ⟨j, hj⟩ : ∃ j, ¬ (j ∈ S ↔ j ∈ H) := by
        by_contra hcon
        push Not at hcon
        exact h (Finset.ext hcon)
      unfold prodVec
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      simp only [hH, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      by_cases hjS : j ∈ S
      · have : ¬ high d (x j).2 := fun hh => hj ⟨fun _ => hh, fun _ => hjS⟩
        rw [if_pos hjS]
        exact hhigh _ _ (by unfold high at this; omega)
      · have : high d (x j).2 := by
          by_contra hh
          exact hj ⟨fun h' => absurd h' hjS, fun h' => absurd h' hh⟩
        rw [if_neg hjS]
        exact hlow _ _ this
  simp only [hS]
  rw [cnt_eq_card, ← hH]
  by_cases hc : H.card = i
  · rw [if_pos hc, Finset.sum_eq_single H]
    · simp
    · intro S _ hSH; rw [if_neg hSH]
    · intro hH'
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ H, hc⟩ :
        H ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = i)) hH'
  · rw [if_neg hc]
    apply Finset.sum_eq_zero
    intro S hS'
    rw [Finset.mem_filter] at hS'
    rw [if_neg]
    intro hSH
    exact hc (hSH ▸ hS'.2)

lemma gamma_eq (M₀ M₁ : Matrix (Fin D) (Fin d) ℂ)
    (hlow : ∀ (b : Fin D) (a : Fin d), d ≤ (b : ℕ) → M₀ b a = 0)
    (hhigh : ∀ (b : Fin D) (a : Fin d), (b : ℕ) < d → M₁ b a = 0) (n i : ℕ) (hi : i ≤ n) :
    gammaIOf (n := n) i M₀ M₁ = phiI M₀ M₁ (alA n i) (beA n i) n i := by
  funext x
  unfold gammaIOf phiI
  rw [sum_prodVec M₀ M₁ hlow hhigh n i x, phi_eq M₀ M₁ _ _ hlow hhigh n x]
  by_cases hc : cnt d x = i
  · rw [if_pos hc, if_pos hc, cf_eq n i hi n le_rfl x (by omega) (by omega), hc]
    simp only [Nat.sub_self, Nat.choose_self, Nat.cast_one, one_div, Real.sqrt_inv]
    push_cast
    ring
  · rw [if_neg hc, if_neg hc]; ring

lemma shift_contr (M : Matrix (Fin D) (Fin d) ℂ) (s : ℕ) (c : Fin d → ℂ)
    (hM : ∀ b a, M b a = if (b : ℕ) = s + a then c a else 0) (hc : ∀ a, Complex.normSq (c a) ≤ 1)
    (hcD : ∀ a, c a ≠ 0 → s + (a : ℕ) < D) :
    (1 - Mᴴ * M).PosSemidef := by
  have hMM : Mᴴ * M = Matrix.diagonal (fun a => (Complex.normSq (c a) : ℂ)) := by
    ext a a'
    rw [mul_apply, diagonal_apply]
    by_cases hca : c a = 0
    · have : ∀ b, star (M b a) = 0 := by
        intro b; rw [hM]; split_ifs <;> simp [hca]
      simp only [conjTranspose_apply, this, zero_mul, Finset.sum_const_zero]
      split_ifs with h
      · subst h; simp [hca]
      · rfl
    · have hlt := hcD a hca
      rw [Finset.sum_eq_single (⟨s + a.val, hlt⟩ : Fin D)]
      · simp only [conjTranspose_apply, hM, if_true]
        by_cases h : a = a'
        · subst h
          rw [if_pos rfl, if_pos rfl, Complex.normSq_eq_conj_mul_self]
          rfl
        · have h' : s + (a : ℕ) ≠ s + a' := fun hh => h (Fin.ext (by omega))
          rw [if_neg h', if_neg h, mul_zero]
      · intro b _ hb
        simp only [conjTranspose_apply, hM]
        have : (b : ℕ) ≠ s + a := fun hh => hb (Fin.ext hh)
        rw [if_neg this, star_zero, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
  rw [hMM, ← diagonal_one, diagonal_sub]
  apply PosSemidef.diagonal
  intro a
  simp only [Pi.zero_apply]
  rw [show (1 : ℂ) - (Complex.normSq (c a) : ℂ) = ((1 - Complex.normSq (c a) : ℝ) : ℂ) by push_cast; ring]
  exact Complex.zero_le_real.mpr (by linarith [hc a])

lemma V0II_contr (d' : ℕ) (hdD : d < D) (ε : ℝ) (hε : ε ^ 2 ≤ 1) :
    (1 - (V0II d D d' ε)ᴴ * V0II d D d' ε).PosSemidef := by
  apply shift_contr _ 0 (fun a => if (a : ℕ) < d' then (Real.sqrt (1 - ε ^ 2) : ℂ) else 1)
  · intro b a; simp only [V0II, of_apply, zero_add]
  · intro a
    split_ifs
    · rw [Complex.normSq_ofReal]
      have h1 := Real.sqrt_nonneg (1 - ε ^ 2)
      have h2 : Real.sqrt (1 - ε ^ 2) ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith)
      nlinarith
    · simp
  · intro a _; have := a.isLt; omega

lemma DeltaII_contr (d' : ℕ) (hd'2 : d' ≤ D - d) (hdD : d < D) :
    (1 - (DeltaII d D d')ᴴ * DeltaII d D d').PosSemidef := by
  apply shift_contr _ d (fun a => if (a : ℕ) < d' then 1 else 0)
  · intro b a
    simp only [DeltaII, of_apply]
    by_cases h1 : (b : ℕ) = d + a <;> by_cases h2 : (a : ℕ) < d' <;> simp [h1, h2]
  · intro a; split_ifs <;> simp
  · intro a ha
    split_ifs at ha with h
    · omega
    · exact absurd rfl ha

lemma V0II_low (d' : ℕ) (ε : ℝ) : ∀ (b : Fin D) (a : Fin d), d ≤ (b : ℕ) → V0II d D d' ε b a = 0 := by
  intro b a hb
  simp only [V0II, of_apply]
  rw [if_neg (by have := a.isLt; omega)]

lemma DeltaII_high (d' : ℕ) : ∀ (b : Fin D) (a : Fin d), (b : ℕ) < d → DeltaII d D d' b a = 0 := by
  intro b a hb
  simp only [DeltaII, of_apply]
  rw [if_neg (by omega)]

end CT45

namespace CT45

open CT42

variable {d D : ℕ}

lemma sum_fin_ge (hdD : d ≤ D) (f : Fin D → ℂ) (hf : ∀ c : Fin D, (c : ℕ) < d → f c = 0) :
    ∑ c : Fin D, f c = ∑ c : Fin (D - d), f ⟨d + c.val, by omega⟩ := by
  set F : ℕ → ℂ := fun c => if h : c < D then f ⟨c, h⟩ else 0 with hF
  have e1 : ∑ c : Fin D, f c = ∑ c : Fin D, F c.val := by
    apply Finset.sum_congr rfl; intro c _; simp only [hF, dif_pos c.isLt]
  have e2 : ∑ c : Fin (D - d), f ⟨d + c.val, by omega⟩ = ∑ c : Fin (D - d), F (d + c.val) := by
    apply Finset.sum_congr rfl; intro c _; simp only [hF, dif_pos (show d + c.val < D by omega)]
  rw [e1, e2, Fin.sum_univ_eq_sum_range F D, Fin.sum_univ_eq_sum_range (fun c => F (d + c)) (D - d)]
  have hD' : D = d + (D - d) := by omega
  conv_lhs => rw [hD']
  rw [Finset.sum_range_add]
  have : ∑ x ∈ Finset.range d, F x = 0 := by
    apply Finset.sum_eq_zero
    intro c hc
    rw [Finset.mem_range] at hc
    simp only [hF, dif_pos (show c < D by omega)]
    exact hf _ hc
  rw [this, zero_add]

lemma embLast_iso (hdD : d ≤ D) (U : Matrix (Fin (D - d)) (Fin (D - d)) ℂ) (hU : Uᴴ * U = 1) :
    (embLast d D U)ᴴ * embLast d D U = 1 := by
  ext b b'
  rw [mul_apply, one_apply]
  simp only [conjTranspose_apply]
  by_cases hb : d ≤ (b : ℕ)
  · by_cases hb' : d ≤ (b' : ℕ)
    · rw [sum_fin_ge hdD]
      · have := congrFun (congrFun hU ⟨b - d, by omega⟩) ⟨b' - d, by omega⟩
        rw [mul_apply, one_apply] at this
        have e : ∀ c : Fin (D - d), star (embLast d D U ⟨d + c.val, by omega⟩ b) *
            embLast d D U ⟨d + c.val, by omega⟩ b' =
            star (U c ⟨b - d, by omega⟩) * U c ⟨b' - d, by omega⟩ := by
          intro c
          simp only [embLast, of_apply]
          rw [dif_pos ⟨by simp, hb⟩, dif_pos ⟨by simp, hb'⟩]
          congr 3 <;> simp
        rw [Finset.sum_congr rfl (fun c _ => e c)]
        simp only [conjTranspose_apply] at this
        rw [this]
        by_cases h : b = b'
        · subst h; simp
        · rw [if_neg h, if_neg]
          intro hh
          apply h
          have := congrArg Fin.val hh
          simp at this
          exact Fin.ext (by omega)
      · intro c hc
        simp only [embLast, of_apply]
        rw [dif_neg (by omega), if_neg (by intro h; rw [← h] at hb; omega)]
        simp
    · have hne : b ≠ b' := by intro h; rw [h] at hb; omega
      rw [Finset.sum_eq_single b']
      · simp [embLast, hb', hne, Ne.symm hne]
      · intro c _ hc
        simp [embLast, hb', hc]
      · intro h; exact absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_single b]
    · simp [embLast, hb]
    · intro c _ hc
      simp [embLast, hb, hc]
    · intro h; exact absurd (Finset.mem_univ _) h

lemma embLast_V0 (d' : ℕ) (ε : ℝ) (U : Matrix (Fin (D - d)) (Fin (D - d)) ℂ) :
    embLast d D U * V0II d D d' ε = V0II d D d' ε := by
  ext b a
  rw [mul_apply]
  by_cases haD : (a : ℕ) < D
  · rw [Finset.sum_eq_single ⟨a.val, haD⟩]
    · simp only [embLast, V0II, of_apply, if_true]
      rw [dif_neg (by have := a.isLt; simp <;> omega)]
      by_cases h : b = ⟨a.val, haD⟩
      · subst h; simp
      · rw [if_neg h, zero_mul, if_neg]
        intro hh; exact h (Fin.ext hh)
    · intro c _ hc
      simp only [V0II, of_apply]
      rw [if_neg (by intro hh; exact hc (Fin.ext hh)), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · have h1 : ∀ c : Fin D, V0II d D d' ε c a = 0 := by
      intro c; simp only [V0II, of_apply]; rw [if_neg (by have := c.isLt; omega)]
    simp only [h1, mul_zero, Finset.sum_const_zero]

lemma embLast_Delta_high (d' : ℕ) (U : Matrix (Fin (D - d)) (Fin (D - d)) ℂ) :
    ∀ (b : Fin D) (a : Fin d), (b : ℕ) < d → (embLast d D U * DeltaII d D d') b a = 0 := by
  intro b a hb
  rw [mul_apply, Finset.sum_eq_single b]
  · rw [DeltaII_high d' b a hb, mul_zero]
  · intro c _ hc
    simp only [embLast, of_apply]
    rw [dif_neg (by omega), if_neg (Ne.symm hc), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma embLast_cont :
    Continuous fun U : Matrix.unitaryGroup (Fin (D - d)) ℂ =>
      embLast d D (U : Matrix (Fin (D - d)) (Fin (D - d)) ℂ) := by
  apply continuous_pi
  intro b
  apply continuous_pi
  intro c
  simp only [embLast, of_apply]
  split_ifs
  · exact (continuous_apply _).comp ((continuous_apply _).comp continuous_subtype_val)
  · exact continuous_const
  · exact continuous_const

end CT45

namespace CT45

open CT42

variable {d D : ℕ}

theorem probComb_avg_gen {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
    [BorelSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ}
    (X : Ω → Matrix (Fin n → Fin d × Fin D) (Fin n → Fin d × Fin D) ℂ)
    (Ξ : Ω → (k : ℕ) → Matrix (Fin k → Fin d × Fin D) (Fin k → Fin d × Fin D) ℂ)
    (hXc : ∀ x y, Continuous fun ω => X ω x y) (hΞc : ∀ k x y, Continuous fun ω => Ξ ω k x y)
    (hX : ∀ ω, (X ω).PosSemidef) (hΞn : ∀ ω, (Ξ ω n).PosSemidef) (hΞ0 : ∀ ω, Ξ ω 0 = 1)
    (hΞt : ∀ ω k (p p' : Fin k → Fin d × Fin D) (u u' : Fin d),
      ∑ v : Fin D, Ξ ω (k + 1) (Fin.snoc (α := fun _ => Fin d × Fin D) p (u, v))
        (Fin.snoc (α := fun _ => Fin d × Fin D) p' (u', v)) =
        (if u = u' then 1 else 0) * Ξ ω k p p')
    (hdom : ∀ ω, (Ξ ω n - X ω).PosSemidef) :
    IsProbComb (fun _ => d) (fun _ => D) n (Matrix.of fun x y => ∫ ω, X ω x y ∂μ) := by
  have hΞi : ∀ k x y, Integrable (fun ω => Ξ ω k x y) μ :=
    fun k x y => integrable_of_cont μ _ (hΞc k x y)
  have hXi : ∀ x y, Integrable (fun ω => X ω x y) μ := fun x y => integrable_of_cont μ _ (hXc x y)
  refine ⟨integral_psd μ X hX hXi, Matrix.of fun x y => ∫ ω, Ξ ω n x y ∂μ,
    ⟨integral_psd μ (fun ω => Ξ ω n) hΞn (hΞi n),
     fun k => Matrix.of fun x y => ∫ ω, Ξ ω k x y ∂μ, rfl, ?_, ?_⟩, ?_⟩
  · ext x y
    have hr : μ.real Set.univ = 1 := by simp [Measure.real, measure_univ]
    simp only [of_apply, hΞ0, integral_const, hr, one_smul]
  · intro k hk p p' u u'
    simp only [of_apply]
    rw [← integral_finset_sum _ (fun v _ => hΞi (k + 1) _ _)]
    have e : (fun ω => ∑ v : Fin D, Ξ ω (k + 1)
        (Fin.snoc (α := fun j : Fin (k + 1) => Fin ((fun _ => d) j) × Fin ((fun _ => D) j)) p (u, v))
        (Fin.snoc (α := fun j : Fin (k + 1) => Fin ((fun _ => d) j) × Fin ((fun _ => D) j)) p' (u', v))) =
        fun ω => (if u = u' then 1 else 0) * Ξ ω k p p' := by
      funext ω
      exact hΞt ω k p p' u u'
    rw [e, integral_const_mul]
  · have : (Matrix.of fun x y => ∫ ω, Ξ ω n x y ∂μ) - (Matrix.of fun x y => ∫ ω, X ω x y ∂μ) =
        Matrix.of fun x y => ∫ ω, (Ξ ω n - X ω) x y ∂μ := by
      ext x y
      simp only [Matrix.sub_apply, of_apply]
      rw [integral_sub (hΞi n x y) (hXi x y)]
    rw [this]
    apply integral_psd μ (fun ω => Ξ ω n - X ω) hdom
    intro x y
    simp only [Matrix.sub_apply]
    exact (hΞi n x y).sub (hXi x y)

lemma Gm_cont {Ω : Type} [TopologicalSpace Ω] (hD : 0 < D) (M₀ M₁ : Ω → Matrix (Fin D) (Fin d) ℂ)
    (h0 : ∀ b a, Continuous fun ω => M₀ ω b a) (h1 : ∀ b a, Continuous fun ω => M₁ ω b a)
    (al be : ℕ → ℕ → ℝ) (Bm : ℕ → ℕ → Matrix (Fin d) (Fin d) ℂ) (k : ℕ) :
    ∀ x y : Fin k → Fin d × Fin D, Continuous fun ω => Gm hD (M₀ ω) (M₁ ω) al be Bm k x y := by
  have hA : ∀ j c z, Continuous fun ω => Amp (M₀ ω) (M₁ ω) al be j c z := by
    intro j c z; simp only [Amp]
    exact (continuous_const.mul (h0 _ _)).add (continuous_const.mul (h1 _ _))
  induction k with
  | zero => intro x y; simp only [Gm]; exact continuous_const
  | succ k ih =>
    intro x y
    simp only [Gm, coh, leak, Matrix.add_apply, of_apply]
    apply Continuous.add
    · exact ((ih _ _).mul (hA _ _ _)).mul (continuous_star.comp (hA _ _ _))
    · exact continuous_finset_sum _ (fun rr _ => ((ih _ _).mul continuous_const).mul continuous_const)

end CT45

open CT42 CT45 in
theorem solution (d D d' n : ℕ) (hdD : d < D) (hd'0 : 0 < d') (hd'1 : d' ≤ d) (hd'2 : d' ≤ D - d)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (i : ℕ) (hi : i ≤ n) :
    IsProbComb (fun _ => d) (fun _ => D) n (outerVec (gammaII d D d' n ε i)) ∧
      IsProbComb (fun _ => d) (fun _ => D) n (GammaII d D d' n ε i) := by
  have hD : 0 < D := by omega
  have h0d : 0 < d := by omega
  have hε2 : ε ^ 2 ≤ 1 := by nlinarith
  have hc0 := V0II_contr (D := D) d' hdD ε hε2
  have hc1 := DeltaII_contr (d := d) (D := D) d' hd'2 hdD
  have hDp : ∀ j c, (Dfc (V0II d D d' ε) (DeltaII d D d') (alA n i) (beA n i) j c).PosSemidef :=
    fun j c => Dfc_psd _ _ _ _ j c hc0 hc1 (ab_sq n i j c)
  choose Bm hBm using fun j c => psd_gram _ (hDp j c).transpose
  constructor
  · unfold gammaII
    rw [gamma_eq _ _ (V0II_low d' ε) (DeltaII_high d') n i hi]
    exact probComb_counter hD _ _ _ _ Bm h0d (V0II_low d' ε) (DeltaII_high d')
      (fun j c => (hBm j c).symm) n i hi
  · set M₀ : Matrix.unitaryGroup (Fin (D - d)) ℂ → Matrix (Fin D) (Fin d) ℂ :=
      fun U => embLast d D (U : Matrix (Fin (D - d)) (Fin (D - d)) ℂ) * V0II d D d' ε with hM₀
    set M₁ : Matrix.unitaryGroup (Fin (D - d)) ℂ → Matrix (Fin D) (Fin d) ℂ :=
      fun U => embLast d D (U : Matrix (Fin (D - d)) (Fin (D - d)) ℂ) * DeltaII d D d' with hM₁
    have hM₀' : ∀ U, M₀ U = V0II d D d' ε := fun U => by simp only [hM₀, embLast_V0]
    have hlow : ∀ U, ∀ (b : Fin D) (a : Fin d), d ≤ (b : ℕ) → M₀ U b a = 0 := by
      intro U b a hb; rw [hM₀']; exact V0II_low d' ε b a hb
    have hhigh : ∀ U, ∀ (b : Fin D) (a : Fin d), (b : ℕ) < d → M₁ U b a = 0 :=
      fun U => embLast_Delta_high d' _
    have hiso : ∀ U : Matrix.unitaryGroup (Fin (D - d)) ℂ, (M₁ U)ᴴ * M₁ U = (DeltaII d D d')ᴴ * DeltaII d D d' := by
      intro U
      have hUU : (U : Matrix (Fin (D - d)) (Fin (D - d)) ℂ)ᴴ * U = 1 :=
        Matrix.mem_unitaryGroup_iff'.mp U.2
      simp only [hM₁]
      rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (embLast d D _)ᴴ,
        embLast_iso hdD.le _ hUU, Matrix.one_mul]
    have hDfc : ∀ U j c, Dfc (M₀ U) (M₁ U) (alA n i) (beA n i) j c =
        Dfc (V0II d D d' ε) (DeltaII d D d') (alA n i) (beA n i) j c := by
      intro U j c
      unfold Dfc
      rw [hM₀', hiso]
    have hEc := embLast_cont (d := d) (D := D)
    have h0c : ∀ b a, Continuous fun U => M₀ U b a := fun b a =>
      (continuous_apply a).comp ((continuous_apply b).comp (hEc.matrix_mul continuous_const))
    have h1c : ∀ b a, Continuous fun U => M₁ U b a := fun b a =>
      (continuous_apply a).comp ((continuous_apply b).comp (hEc.matrix_mul continuous_const))
    have key : GammaII d D d' n ε i = Matrix.of fun x y => ∫ U,
        outerVec (phiI (M₀ U) (M₁ U) (alA n i) (beA n i) n i) x y
          ∂QAdvFew.PoQOracle.Supplement.haarU (Fin (D - d)) := by
      ext x y
      simp only [GammaII, of_apply]
      congr 1
      funext U
      rw [gamma_eq _ _ (hlow U) (hhigh U) n i hi]
    rw [key]
    have hphic : ∀ x, Continuous fun U => phiI (M₀ U) (M₁ U) (alA n i) (beA n i) n i x := by
      intro x
      have : (fun U => phiI (M₀ U) (M₁ U) (alA n i) (beA n i) n i x) =
          fun U => gammaIOf (n := n) i (M₀ U) (M₁ U) x := by
        funext U; rw [gamma_eq _ _ (hlow U) (hhigh U) n i hi]
      rw [this]
      simp only [gammaIOf, prodVec]
      apply continuous_const.mul
      apply continuous_finset_sum _ (fun S _ => continuous_finset_prod _ (fun j _ => ?_))
      by_cases hj : j ∈ S
      · simp only [hj, if_true]; exact h1c _ _
      · simp only [hj, if_false]; exact h0c _ _
    apply probComb_avg_gen (QAdvFew.PoQOracle.Supplement.haarU (Fin (D - d)))
      (fun U => outerVec (phiI (M₀ U) (M₁ U) (alA n i) (beA n i) n i))
      (fun U k => Xi hD (M₀ U) (M₁ U) (alA n i) (beA n i) Bm k)
    · intro x y
      simp only [outerVec, of_apply]
      exact (hphic x).mul (continuous_star.comp (hphic y))
    · intro k x y
      simp only [Xi, of_apply]
      exact continuous_const.mul (Gm_cont hD M₀ M₁ h0c h1c _ _ Bm k x y)
    · intro U
      have : outerVec (phiI (M₀ U) (M₁ U) (alA n i) (beA n i) n i) =
          vecMulVec (phiI (M₀ U) (M₁ U) (alA n i) (beA n i) n i)
            (star (phiI (M₀ U) (M₁ U) (alA n i) (beA n i) n i)) := by
        ext x y; simp [outerVec, vecMulVec_apply]
      rw [this]
      exact posSemidef_vecMulVec_self_star _
    · intro U; exact Xi_psd hD _ _ _ _ Bm n
    · intro U; exact Xi_zero hD _ _ _ _ Bm
    · intro U k p p' u u'
      exact Xi_trace hD _ _ _ _ Bm h0d (hlow U) (hhigh U)
        (fun j c => by rw [hDfc U j c]; exact (hBm j c).symm) k p p' u u'
    · intro U
      exact Xi_dom hD _ _ _ _ Bm n i hi
