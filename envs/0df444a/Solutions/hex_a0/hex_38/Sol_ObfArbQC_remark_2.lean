-- Prove2me | solution 1 for ObfArbQC.remark_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:30:38.374298+00:00
-- url     : https://prove2.me/submissions/21f8f5e3-b570-4764-9a7c-62690c7c1f24

import Mathlib
import Definitions.hex_ee.hex_1a.Def_ObfArbQC_Ext_Defs

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open scoped Matrix ComplexOrder

noncomputable section

open ObfArbQC
open QAlgorithms.Complexity QAdvFew.PoQOracle.Supplement MeasureTheory

namespace R2Aux

/-! ### Invariance of the Haar measures -/

instance secondCountable_UGrp (ι : Type) [Fintype ι] [DecidableEq ι] :
    SecondCountableTopology (UGrp ι) := by
  haveI : SecondCountableTopology (Matrix ι ι ℂ) :=
    inferInstanceAs (SecondCountableTopology (ι → ι → ℂ))
  exact TopologicalSpace.Subtype.secondCountableTopology _

lemma haarU_map_mul_right (ι : Type) [Fintype ι] [DecidableEq ι] (g : UGrp ι) :
    (haarU ι).map (· * g) = haarU ι := by
  have hmeas : Measurable (· * g : UGrp ι → UGrp ι) := (continuous_mul_right g).measurable
  set μ' := (haarU ι).map (· * g) with hμ'
  haveI : IsFiniteMeasure μ' := Measure.isFiniteMeasure_map _ _
  have : μ'.IsMulLeftInvariant := by
    refine ⟨fun h => ?_⟩
    rw [hμ', Measure.map_map (continuous_mul_left h).measurable hmeas]
    have : ((h * ·) ∘ (· * g) : UGrp ι → UGrp ι) = (· * g) ∘ (h * ·) := by
      funext x; simp [mul_assoc]
    rw [this, ← Measure.map_map hmeas (continuous_mul_left h).measurable]
    unfold haarU
    rw [MeasureTheory.map_mul_left_eq_self]
  have h1 := Measure.haarMeasure_unique μ' ⊤
  have h2 : μ' (⊤ : TopologicalSpace.PositiveCompacts (UGrp ι)) = 1 := by
    rw [TopologicalSpace.PositiveCompacts.coe_top, hμ', Measure.map_apply hmeas MeasurableSet.univ,
      Set.preimage_univ, measure_univ]
  rw [h1, h2, one_smul]
  rfl

lemma blockMat_mul {ι : Type} [Fintype ι] [DecidableEq ι] (T : Set ι) [DecidablePred (· ∈ T)]
    (A B : Matrix T T ℂ) : blockMat T (A * B) = blockMat T A * blockMat T B := by
  simp only [blockMat, Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
  simp

lemma embedU_mul {ι : Type} [Fintype ι] [DecidableEq ι] (T : Set ι) [DecidablePred (· ∈ T)]
    (W₁ W₂ : UGrp T) : embedU T (W₁ * W₂) = embedU T W₁ * embedU T W₂ :=
  Subtype.ext (blockMat_mul T (W₁ : Matrix T T ℂ) W₂)

lemma haarOn_map_mul_left {ι : Type} [Fintype ι] [DecidableEq ι] (T : Set ι) [DecidablePred (· ∈ T)]
    (W : UGrp T) : (haarOn T).map (embedU T W * ·) = haarOn T := by
  unfold haarOn
  rw [Measure.map_map (continuous_mul_left _).measurable (embedU_continuous T).measurable]
  have : ((embedU T W * ·) ∘ embedU T : UGrp T → UGrp ι) = embedU T ∘ (W * ·) :=
    funext (fun x => (embedU_mul T W x).symm)
  rw [this, ← Measure.map_map (embedU_continuous T).measurable (continuous_mul_left W).measurable]
  unfold haarU
  rw [MeasureTheory.map_mul_left_eq_self]

lemma coord_eq_embedU {ι : Type} [Fintype ι] [DecidableEq ι] (T : Set ι) [DecidablePred (· ∈ T)]
    (U : UGrp ι) (hU : IsCoordUnitary T U) : ∃ W : UGrp T, embedU T W = U := by
  have hcol : ∀ z, z ∉ T → ∀ y, (U : Op ι) y z = if y = z then 1 else 0 := by
    intro z hz y
    have h := congrFun (hU z hz) y
    simp only [Matrix.mulVec, dotProduct, ket] at h
    rw [Finset.sum_eq_single z] at h
    · simpa using h
    · intro b _ hb; simp [hb]
    · simp
  have hU1 : star (U : Op ι) * U = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2
  have hrow : ∀ y, y ∉ T → ∀ z, (U : Op ι) y z = if y = z then 1 else 0 := by
    intro y hy z
    have h := congrFun (congrFun hU1 z) y
    rw [Matrix.mul_apply, Finset.sum_eq_single y] at h
    · rw [hcol y hy y, if_pos rfl, mul_one, Matrix.star_apply, Matrix.one_apply] at h
      have h2 := congrArg star h
      rw [star_star] at h2
      rw [h2]
      by_cases hzy : z = y
      · subst hzy; simp
      · rw [if_neg hzy, if_neg (Ne.symm hzy), star_zero]
    · intro b _ hb; rw [hcol y hy b, if_neg hb, mul_zero]
    · simp
  set Wm : Matrix T T ℂ := fun x y => (U : Op ι) x y with hWm
  have hWu : Wm ∈ Matrix.unitaryGroup T ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    ext x x'
    rw [Matrix.mul_apply, Matrix.one_apply]
    have h := congrFun (congrFun hU1 x.1) x'.1
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ T)] at h
    have h0 : ∑ k : {k // ¬ k ∈ T}, star (U : Op ι) x.1 k.1 * (U : Op ι) k.1 x'.1 = 0 := by
      apply Finset.sum_eq_zero; intro k _
      rw [hrow k.1 k.2 x'.1, if_neg (fun (h : k.1 = x'.1) => k.2 (h ▸ x'.2)), mul_zero]
    rw [h0, add_zero] at h
    have hL : ∑ j, star Wm x j * Wm j x' = ∑ k : T, star (U : Op ι) x.1 k.1 * (U : Op ι) k.1 x'.1 := rfl
    rw [hL, h]
    by_cases hxx : x = x'
    · subst hxx; simp
    · rw [if_neg hxx, if_neg (fun h => hxx (Subtype.ext h))]
  refine ⟨⟨Wm, hWu⟩, ?_⟩
  apply Subtype.ext
  show blockMat T Wm = (U : Op ι)
  ext y z
  by_cases hy : y ∈ T <;> by_cases hz : z ∈ T
  · simp [blockMat, Matrix.reindex_apply, hy, hz, hWm]
    rfl
  · simp [blockMat, Matrix.reindex_apply, hy, hz, hcol z hz y]
    intro h; exact hz (h ▸ hy)
  · simp [blockMat, Matrix.reindex_apply, hy, hz, hrow y hy z]
    intro h; exact hy (h ▸ hz)
  · simp [blockMat, Matrix.reindex_apply, hy, hz, hcol z hz y, Matrix.one_apply]

/-! ### Two factorizations of the same Gram matrix differ by a unitary -/

/-- The unitary matrix whose columns are an orthonormal basis. -/
def obMat {e : Type} [Fintype e] [DecidableEq e] (A : OrthonormalBasis e ℂ (EuclideanSpace ℂ e)) :
    Matrix e e ℂ := Matrix.of fun i j => WithLp.ofLp (A j) i

lemma obMat_star_mul {e : Type} [Fintype e] [DecidableEq e]
    (A : OrthonormalBasis e ℂ (EuclideanSpace ℂ e)) : star (obMat A) * obMat A = 1 := by
  ext z z'
  have h1 := (orthonormal_iff_ite.1 A.orthonormal) z z'
  rw [EuclideanSpace.inner_eq_star_dotProduct] at h1
  rw [Matrix.mul_apply, Matrix.one_apply, ← h1]
  simp only [obMat, Matrix.star_apply, Matrix.of_apply, dotProduct, Pi.star_apply]
  exact Finset.sum_congr rfl (fun y _ => mul_comm _ _)

lemma obMat_mul_star {e : Type} [Fintype e] [DecidableEq e]
    (A : OrthonormalBasis e ℂ (EuclideanSpace ℂ e)) : obMat A * star (obMat A) = 1 :=
  mul_eq_one_comm.1 (obMat_star_mul A)

lemma obMat_mulVec_single {e : Type} [Fintype e] [DecidableEq e]
    (A : OrthonormalBasis e ℂ (EuclideanSpace ℂ e)) (j : e) :
    obMat A *ᵥ Pi.single j 1 = WithLp.ofLp (A j) := by
  funext i
  simp [obMat, Matrix.mulVec, dotProduct, Pi.single_apply]

lemma star_obMat_mulVec {e : Type} [Fintype e] [DecidableEq e]
    (A : OrthonormalBasis e ℂ (EuclideanSpace ℂ e)) (j : e) :
    star (obMat A) *ᵥ WithLp.ofLp (A j) = Pi.single j 1 := by
  rw [← obMat_mulVec_single A j, Matrix.mulVec_mulVec, obMat_star_mul, Matrix.one_mulVec]

lemma exists_unitary_of_gram {d e : Type} [Fintype d] [DecidableEq d] [Fintype e] [DecidableEq e]
    (X Y : Matrix d e ℂ) (h : X * Xᴴ = Y * Yᴴ) :
    ∃ U : Matrix e e ℂ, U ∈ Matrix.unitaryGroup e ℂ ∧ X = Y * U := by
  have hG : (X * Xᴴ).PosSemidef := Matrix.posSemidef_self_mul_conjTranspose X
  have hH := hG.1
  set P := (hH.eigenvectorUnitary : Matrix d d ℂ) with hP
  have hP1 : star P * P = 1 := Unitary.coe_star_mul_self _
  have hP2 : P * star P = 1 := Unitary.coe_mul_star_self _
  set lam := hH.eigenvalues with hlam
  have hspec : X * Xᴴ = P * Matrix.diagonal (fun i => (lam i : ℂ)) * star P := by
    conv_lhs => rw [hH.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply]; rfl
  have hl0 : ∀ i, 0 ≤ lam i := fun i => hG.eigenvalues_nonneg i
  set D := Matrix.diagonal (fun i => (lam i : ℂ)) with hD
  set Xp := Xᴴ * P with hXp
  set Yp := Yᴴ * P with hYp
  have hgram : ∀ Z : Matrix d e ℂ, Z * Zᴴ = X * Xᴴ → (Zᴴ * P)ᴴ * (Zᴴ * P) = D := by
    intro Z hZ
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, ← Matrix.star_eq_conjTranspose]
    rw [show star P * Z * (Zᴴ * P) = star P * (Z * Zᴴ) * P by simp only [Matrix.mul_assoc]]
    rw [hZ, hspec]
    rw [show star P * (P * D * star P) * P = (star P * P) * D * (star P * P) by
      simp only [Matrix.mul_assoc]]
    rw [hP1, Matrix.one_mul, Matrix.mul_one]
  have hXX : Xpᴴ * Xp = D := hgram X rfl
  have hYY : Ypᴴ * Yp = D := hgram Y h.symm
  -- column vectors
  set colX : d → EuclideanSpace ℂ e := fun k => WithLp.toLp 2 (fun j => Xp j k) with hcolX
  set colY : d → EuclideanSpace ℂ e := fun k => WithLp.toLp 2 (fun j => Yp j k) with hcolY
  have hinX : ∀ k l, inner ℂ (colX k) (colX l) = D k l := by
    intro k l
    rw [← hXX, hcolX]
    simp only [EuclideanSpace.inner_toLp_toLp, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Pi.star_apply]
    exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)
  have hinY : ∀ k l, inner ℂ (colY k) (colY l) = D k l := by
    intro k l
    rw [← hYY, hcolY]
    simp only [EuclideanSpace.inner_toLp_toLp, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Pi.star_apply]
    exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)
  have hDe : ∀ k l, D k l = if k = l then (lam k : ℂ) else 0 := by
    intro k l; rw [hD, Matrix.diagonal_apply]
  -- normalized nonzero columns
  have horth : ∀ col : d → EuclideanSpace ℂ e, (∀ k l, inner ℂ (col k) (col l) = D k l) →
      Orthonormal ℂ (fun k : {k : d // lam k ≠ 0} =>
        (((Real.sqrt (lam k.1))⁻¹ : ℝ) : ℂ) • col k.1) := by
    intro col hcol
    rw [orthonormal_iff_ite]
    intro k l
    rw [inner_smul_left, inner_smul_right, hcol, hDe]
    by_cases hkl : k = l
    · subst hkl
      rw [if_pos rfl, if_pos rfl]
      have hpos : 0 < lam k.1 := lt_of_le_of_ne (hl0 k.1) (Ne.symm k.2)
      have hs : Real.sqrt (lam k.1) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
      rw [Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
      have hsq : Real.sqrt (lam k.1) * Real.sqrt (lam k.1) = lam k.1 := Real.mul_self_sqrt (hl0 k.1)
      have h1 : (Real.sqrt (lam k.1))⁻¹ * ((Real.sqrt (lam k.1))⁻¹ * lam k.1) =
          lam k.1 / (Real.sqrt (lam k.1) * Real.sqrt (lam k.1)) := by ring
      rw [h1, hsq, div_self (ne_of_gt hpos)]
      simp
    · rw [if_neg (fun h => hkl (Subtype.ext h)), if_neg hkl, mul_zero, mul_zero]
  set a := fun k : {k : d // lam k ≠ 0} => (((Real.sqrt (lam k.1))⁻¹ : ℝ) : ℂ) • colX k.1 with ha_def
  set b := fun k : {k : d // lam k ≠ 0} => (((Real.sqrt (lam k.1))⁻¹ : ℝ) : ℂ) • colY k.1 with hb_def
  have ha : Orthonormal ℂ a := horth colX hinX
  have hb : Orthonormal ℂ b := horth colY hinY
  have hcard : Fintype.card {k : d // lam k ≠ 0} ≤ Fintype.card e := by
    have := ha.linearIndependent.fintype_card_le_finrank
    rwa [finrank_euclideanSpace] at this
  obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le hcard
  have hι := ι.injective
  have hext : ∀ c : {k : d // lam k ≠ 0} → EuclideanSpace ℂ e, Orthonormal ℂ c →
      ∃ A : OrthonormalBasis e ℂ (EuclideanSpace ℂ e), ∀ k, A (ι k) = c k := by
    intro c hc
    have hres : (Set.range ι).domRestrict (Function.extend ι c 0) = c ∘ (Equiv.ofInjective ι hι).symm := by
      funext ⟨j, hj⟩
      obtain ⟨k, rfl⟩ := hj
      simp only [Set.domRestrict_apply, Function.comp_apply]
      rw [hι.extend_apply]
      congr 1
      exact ((Equiv.ofInjective ι hι).symm_apply_apply k).symm
    have ho : Orthonormal ℂ ((Set.range ι).domRestrict (Function.extend ι c 0)) := by
      rw [hres]; exact hc.comp _ (Equiv.injective _)
    obtain ⟨A, hA⟩ := ho.exists_orthonormalBasis_extension_of_card_eq (by rw [finrank_euclideanSpace])
    refine ⟨A, fun k => ?_⟩
    rw [hA (ι k) ⟨k, rfl⟩, hι.extend_apply]
  obtain ⟨A, hA⟩ := hext a ha
  obtain ⟨B, hB⟩ := hext b hb
  set M := obMat A * star (obMat B) with hM
  have hcols : ∀ k, (fun j => Xp j k) = M *ᵥ (fun j => Yp j k) := by
    intro k
    by_cases hk : lam k = 0
    · have hz : ∀ col : d → EuclideanSpace ℂ e, (∀ k l, inner ℂ (col k) (col l) = D k l) →
          col k = 0 := by
        intro col hcol
        rw [← inner_self_eq_zero (𝕜 := ℂ), hcol, hDe, if_pos rfl, hk]; simp
      have hx := hz colX hinX
      have hy := hz colY hinY
      have hx' : (fun j => Xp j k) = 0 := by
        have := congrArg WithLp.ofLp hx; simpa [hcolX] using this
      have hy' : (fun j => Yp j k) = 0 := by
        have := congrArg WithLp.ofLp hy; simpa [hcolY] using this
      rw [hx', hy', Matrix.mulVec_zero]
    · have hpos : 0 < lam k := lt_of_le_of_ne (hl0 k) (Ne.symm hk)
      have hs : ((Real.sqrt (lam k) : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.2 hpos).ne'
      have hcol : ∀ (Z : Matrix e d ℂ) (C : OrthonormalBasis e ℂ (EuclideanSpace ℂ e)),
          C (ι ⟨k, hk⟩) = (((Real.sqrt (lam k))⁻¹ : ℝ) : ℂ) • WithLp.toLp 2 (fun j => Z j k) →
          (fun j => Z j k) = ((Real.sqrt (lam k) : ℝ) : ℂ) • WithLp.ofLp (C (ι ⟨k, hk⟩)) := by
        intro Z C hC
        rw [hC]
        funext j
        simp only [WithLp.ofLp_smul, WithLp.ofLp_toLp, Pi.smul_apply, smul_eq_mul]
        rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (Real.sqrt_pos.2 hpos).ne']
        simp
      have hX := hcol Xp A (by rw [hA ⟨k, hk⟩])
      have hY := hcol Yp B (by rw [hB ⟨k, hk⟩])
      rw [hX, hY, Matrix.mulVec_smul, hM, ← Matrix.mulVec_mulVec, star_obMat_mulVec,
        obMat_mulVec_single]
  have hXM : Xp = M * Yp := by
    ext i k
    have := congrFun (hcols k) i
    rw [this, Matrix.mul_apply]
    rfl
  have hXh : Xᴴ = M * Yᴴ := by
    calc Xᴴ = Xᴴ * P * star P := by rw [Matrix.mul_assoc, hP2, Matrix.mul_one]
      _ = Xp * star P := rfl
      _ = M * Yp * star P := by rw [hXM]
      _ = M * Yᴴ := by
          rw [hYp, Matrix.mul_assoc M (Yᴴ * P) (star P), Matrix.mul_assoc Yᴴ P (star P), hP2,
            Matrix.mul_one]
  refine ⟨obMat B * star (obMat A), ?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff']
    rw [star_mul, star_star]
    rw [show obMat A * star (obMat B) * (obMat B * star (obMat A)) =
        obMat A * (star (obMat B) * obMat B) * star (obMat A) by simp only [Matrix.mul_assoc]]
    rw [obMat_star_mul, Matrix.mul_one, obMat_mul_star]
  · calc X = (Xᴴ)ᴴ := (Matrix.conjTranspose_conjTranspose X).symm
      _ = (M * Yᴴ)ᴴ := by rw [hXh]
      _ = Y * Mᴴ := by rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      _ = Y * (obMat B * star (obMat A)) := by
          rw [hM, Matrix.conjTranspose_mul, ← Matrix.star_eq_conjTranspose,
            ← Matrix.star_eq_conjTranspose, star_star]

/-! ### Bit-string helpers (as in Lemma 4.8) -/

lemma geom_sum_two (m : ℕ) : ∀ k, k ≤ m →
    ∑ j ∈ Finset.range k, 2 ^ (m - 1 - j) = 2 ^ m - 2 ^ (m - k) := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    rw [Finset.sum_range_succ, ih (by omega)]
    have h1 : 2 ^ (m - k) = 2 * 2 ^ (m - 1 - k) := by
      rw [← pow_succ']; congr 1; omega
    have h2 : 2 ^ (m - (k + 1)) = 2 ^ (m - 1 - k) := by congr 1; omega
    have h3 : 2 ^ (m - k) ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [h2]; omega


lemma splitBits_apply (r n' : ℕ) (y : Bits (r + n')) :
    splitBits r n' y = (fun i => y (Fin.castAdd n' i), fun j => y (Fin.natAdd r j)) := by
  rfl

lemma joinLast_eq_split (r n' : ℕ) (u : Bits (r + n' - n')) (v : Bits n') :
    joinLast n' u v = (splitBits r n').symm (fun i => u (Fin.cast (by omega) i), v) := by
  rw [Equiv.eq_symm_apply, splitBits_apply]
  apply Prod.ext
  · funext i
    simp only [joinLast]
    have h' : ((Fin.castAdd n' i : Fin (r + n')) : ℕ) < r + n' - n' := by simp
    rw [dif_pos h']
    congr 1
  · funext j
    simp only [joinLast]
    have h' : ¬ ((Fin.natAdd r j : Fin (r + n')) : ℕ) < r + n' - n' := by simp
    rw [dif_neg h']
    congr 1; ext; simp


lemma kron_entry (r n' : ℕ) (U : QOp r) (B : QOp n') (a a1 : Bits r) (b b1 : Bits n') :
    kronBits U B ((splitBits r n').symm (a, b)) ((splitBits r n').symm (a1, b1)) = U a a1 * B b b1 := by
  simp [kronBits, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]

lemma sum_split (r n' : ℕ) (f : Bits (r + n') → ℂ) :
    ∑ z, f z = ∑ a, ∑ b, f ((splitBits r n').symm (a, b)) := by
  rw [← Equiv.sum_comp (splitBits r n').symm, Fintype.sum_prod_type]

lemma ptrace_split (r n' : ℕ) (Y : QOp (r + n')) (v v' : Bits n') :
    ptraceLast n' Y v v' = ∑ a : Bits r, Y ((splitBits r n').symm (a, v)) ((splitBits r n').symm (a, v')) := by
  unfold ptraceLast
  simp only [joinLast_eq_split]
  let e : Bits (r + n' - n') ≃ Bits r :=
    { toFun := fun u i => u (Fin.cast (by omega) i)
      invFun := fun a i => a (Fin.cast (by omega) i)
      left_inv := fun u => by funext i; simp
      right_inv := fun a => by funext i; simp }
  exact Equiv.sum_comp e (fun a => Y ((splitBits r n').symm (a, v)) ((splitBits r n').symm (a, v')))


/-- The first `m − j` bits. -/
def fstBits {m : ℕ} (j : ℕ) (y : Bits m) : Bits (m - j) := fun i => y ⟨i, by omega⟩

lemma fst_joinLast {m j : ℕ} (u : Bits (m - j)) (v : Bits j) : fstBits j (joinLast j u v) = u := by
  funext i
  simp only [fstBits, joinLast]
  rw [dif_pos i.2]

lemma last_joinLast {m j : ℕ} (hj : j ≤ m) (u : Bits (m - j)) (v : Bits j) :
    lastBits j (joinLast (m := m) j u v) = v := by
  funext t
  simp only [lastBits, joinLast]
  have h1 : m - j + (t : ℕ) < m := by omega
  rw [dif_pos h1]
  rw [dif_neg (by simp)]
  congr 1; ext; simp

lemma joinLast_fst_last {m j : ℕ} (hj : j ≤ m) (y : Bits m) :
    joinLast j (fstBits j y) (lastBits j y) = y := by
  funext i
  simp only [joinLast, fstBits, lastBits]
  by_cases h : (i : ℕ) < m - j
  · rw [dif_pos h]
  · rw [dif_neg h]
    have h1 : m - j + ((i : ℕ) - (m - j)) < m := by omega
    rw [dif_pos h1]
    congr 1; ext; simp; omega

lemma sum_joinLast {m j : ℕ} (hj : j ≤ m) (f : Bits m → ℂ) :
    ∑ y, f y = ∑ u : Bits (m - j), ∑ v : Bits j, f (joinLast j u v) := by
  let e : Bits (m - j) × Bits j ≃ Bits m :=
    { toFun := fun p => joinLast j p.1 p.2
      invFun := fun y => (fstBits j y, lastBits j y)
      left_inv := fun p => by simp [fst_joinLast, last_joinLast hj]
      right_inv := fun y => joinLast_fst_last hj y }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  rfl


lemma ancCond_iff {m n : ℕ} (z : Bits m) :
    (∀ i : Fin m, (i : ℕ) < m - n → z i = true) ↔ fstBits n z = fun _ => true := by
  constructor
  · intro h; funext i; exact h ⟨i, by omega⟩ i.2
  · intro h i hi
    have := congrFun h ⟨i, hi⟩
    simpa [fstBits] using this


lemma not_mem_ancT_ones (m n : ℕ) (hnm : n ≤ m) (x : Bits m) (hx : x ∉ ancT m n) :
    ∀ i : Fin m, (i : ℕ) < m - n → x i = true := by
  intro i hi
  by_contra hxi
  have hxi' : x i = false := by simpa using hxi
  apply hx
  simp only [ancT, lowCoords, Set.mem_ofPred_eq]
  unfold bval
  have htot : ∑ j : Fin m, 2 ^ (m - 1 - (j : ℕ)) = 2 ^ m - 1 := by
    rw [Fin.sum_univ_eq_sum_range (fun j => 2 ^ (m - 1 - j)) m, geom_sum_two m m le_rfl]
    simp
  have hle : ∑ j : Fin m, (if x j then 2 ^ (m - 1 - (j : ℕ)) else 0) + 2 ^ (m - 1 - (i : ℕ)) ≤
      ∑ j : Fin m, 2 ^ (m - 1 - (j : ℕ)) := by
    have h1 : ∑ j : Fin m, (if x j then 2 ^ (m - 1 - (j : ℕ)) else 0) =
        ∑ j ∈ Finset.univ.erase i, (if x j then 2 ^ (m - 1 - (j : ℕ)) else 0) :=
      (Finset.sum_erase _ (by simp [hxi'])).symm
    have h2 : ∑ j : Fin m, 2 ^ (m - 1 - (j : ℕ)) =
        2 ^ (m - 1 - (i : ℕ)) + ∑ j ∈ Finset.univ.erase i, 2 ^ (m - 1 - (j : ℕ)) :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
    have h3 : ∑ j ∈ Finset.univ.erase i, (if x j then 2 ^ (m - 1 - (j : ℕ)) else 0) ≤
        ∑ j ∈ Finset.univ.erase i, 2 ^ (m - 1 - (j : ℕ)) :=
      Finset.sum_le_sum (fun j _ => by split_ifs <;> simp)
    omega
  have hpow : 2 ^ n ≤ 2 ^ (m - 1 - (i : ℕ)) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hm : 2 ^ n ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hnm
  omega

lemma kronIdU_mul {a : ℕ} (b : ℕ) (U₁ U₂ : UGrp (Bits a)) :
    kronIdU b (U₁ * U₂) = kronIdU b U₁ * kronIdU b U₂ := by
  apply Subtype.ext
  show kronBits ((U₁ * U₂ : UGrp (Bits a)) : QOp a) (1 : QOp b) =
    kronBits (U₁ : QOp a) (1 : QOp b) * kronBits (U₂ : QOp a) (1 : QOp b)
  simp only [kronBits, Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  rfl

lemma kronIdU_continuous {a : ℕ} (b : ℕ) : Continuous (kronIdU (a := a) b) := by
  apply Continuous.subtype_mk
  refine continuous_pi fun i => continuous_pi fun j => ?_
  simp only [kronBits, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
  exact (continuous_subtype_val.matrix_elem _ _).mul continuous_const

/-! ### Any two elements of `U(2^m)|_Φ` are related by `U ⊗ I` and a coordinate unitary -/

lemma ancOnes_unit (r n n' : ℕ) (hnm : n ≤ r + n') (b b' : Bits n) (z z' : Bits (r + n')) :
    ancOnes (r + n') (fun c c' : Bits n => if c = b ∧ c' = b' then (1 : ℂ) else 0) z z' =
      if z = joinLast n (fun _ => true) b ∧ z' = joinLast n (fun _ => true) b' then 1 else 0 := by
  have key : ∀ (w : Bits (r + n')) (c : Bits n),
      ((∀ i : Fin (r + n'), (i : ℕ) < r + n' - n → w i = true) ∧ lastBits n w = c) ↔
        w = joinLast n (fun _ => true) c := by
    intro w c
    rw [ancCond_iff]
    constructor
    · rintro ⟨h1, h2⟩
      rw [← joinLast_fst_last hnm w, h1, h2]
    · rintro rfl
      exact ⟨fst_joinLast _ _, last_joinLast hnm _ _⟩
  simp only [ancOnes]
  by_cases hz : (∀ i : Fin (r + n'), (i : ℕ) < r + n' - n → z i = true) ∧
      (∀ i : Fin (r + n'), (i : ℕ) < r + n' - n → z' i = true)
  · rw [if_pos hz]
    have e1 := key z b
    have e2 := key z' b'
    by_cases hb : lastBits n z = b ∧ lastBits n z' = b'
    · rw [if_pos hb, if_pos ⟨e1.1 ⟨hz.1, hb.1⟩, e2.1 ⟨hz.2, hb.2⟩⟩]
    · rw [if_neg hb, if_neg]
      rintro ⟨h1, h2⟩
      exact hb ⟨(e1.2 h1).2, (e2.2 h2).2⟩
  · rw [if_neg hz, if_neg]
    rintro ⟨h1, h2⟩
    exact hz ⟨((key z b).2 h1).1, ((key z' b').2 h2).1⟩

lemma gram_of_ext (r n n' : ℕ) (hnm : n ≤ r + n') (Φ : Superop (Bits n) (Bits n'))
    (W : UGrp (Bits (r + n'))) (hW : W ∈ extSet r n n' Φ) (v v' : Bits n') (b b' : Bits n) :
    ∑ a : Bits r, (W : QOp (r + n')) ((splitBits r n').symm (a, v)) (joinLast n (fun _ => true) b) *
      star ((W : QOp (r + n')) ((splitBits r n').symm (a, v')) (joinLast n (fun _ => true) b')) =
      Φ (fun c c' : Bits n => if c = b ∧ c' = b' then (1 : ℂ) else 0) v v' := by
  rw [← hW (fun c c' : Bits n => if c = b ∧ c' = b' then (1 : ℂ) else 0)]
  unfold extMap
  rw [ptrace_split]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single (joinLast n (fun _ => true) b')]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (joinLast n (fun _ => true) b)]
    · rw [ancOnes_unit r n n' hnm, if_pos ⟨rfl, rfl⟩, mul_one, Matrix.conjTranspose_apply]
    · intro z _ hz
      rw [ancOnes_unit r n n' hnm, if_neg (fun h => hz h.1), mul_zero]
    · simp
  · intro z' _ hz'
    rw [Matrix.mul_apply]
    have : ∑ z, (W : QOp (r + n')) ((splitBits r n').symm (a, v)) z *
        ancOnes (r + n') (fun c c' : Bits n => if c = b ∧ c' = b' then (1 : ℂ) else 0) z z' = 0 := by
      apply Finset.sum_eq_zero; intro z _
      rw [ancOnes_unit r n n' hnm, if_neg (fun h => hz' h.2), mul_zero]
    rw [this, zero_mul]
  · simp

lemma transitivity (r n n' : ℕ) (h : n + n' ≤ r) (Φ : Superop (Bits n) (Bits n'))
    (V V₀ : UGrp (Bits (r + n'))) (hV : V ∈ extSet r n n' Φ) (hV₀ : V₀ ∈ extSet r n n' Φ) :
    ∃ U₀ : UGrp (Bits r), ∃ U₀' : UGrp (Bits (r + n')),
      IsCoordUnitary (ancT (r + n') n) U₀' ∧ V = kronIdU n' U₀ * V₀ * U₀' := by
  have hnm : n ≤ r + n' := by omega
  set X : Matrix (Bits n' × Bits n) (Bits r) ℂ := fun p a =>
    (V : QOp (r + n')) ((splitBits r n').symm (a, p.1)) (joinLast n (fun _ => true) p.2) with hX
  set Y : Matrix (Bits n' × Bits n) (Bits r) ℂ := fun p a =>
    (V₀ : QOp (r + n')) ((splitBits r n').symm (a, p.1)) (joinLast n (fun _ => true) p.2) with hY
  have hXY : X * Xᴴ = Y * Yᴴ := by
    ext ⟨v, b⟩ ⟨v', b'⟩
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply]
    have e1 := gram_of_ext r n n' hnm Φ V hV v v' b b'
    have e2 := gram_of_ext r n n' hnm Φ V₀ hV₀ v v' b b'
    exact e1.trans e2.symm
  obtain ⟨Ue, hUe, hXYU⟩ := exists_unitary_of_gram X Y hXY
  have hUe1 : Ue * star Ue = 1 := (Matrix.mem_unitaryGroup_iff).1 hUe
  have hU₀mem : Ueᵀ ∈ Matrix.unitaryGroup (Bits r) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have := congrFun (congrFun hUe1 j) i
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    have e : ∑ k, (star Ueᵀ) i k * Ueᵀ k j = ∑ k, Ue j k * (star Ue) k i := by
      refine Finset.sum_congr rfl (fun k _ => ?_)
      simp only [Matrix.star_apply, Matrix.transpose_apply]
      ring
    rw [e, this]
    by_cases hij : i = j
    · subst hij; simp
    · rw [if_neg (Ne.symm hij), if_neg hij]
  set U₀ : UGrp (Bits r) := ⟨Ueᵀ, hU₀mem⟩ with hU₀
  set W := kronIdU n' U₀ * V₀ with hW
  have hcolW : ∀ b y, (W : QOp (r + n')) y (joinLast n (fun _ => true) b) =
      (V : QOp (r + n')) y (joinLast n (fun _ => true) b) := by
    intro b y
    obtain ⟨⟨a, v⟩, rfl⟩ : ∃ p, (splitBits r n').symm p = y :=
      ⟨splitBits r n' y, Equiv.symm_apply_apply _ _⟩
    have hXe := congrFun (congrFun hXYU (v, b)) a
    simp only [hX, hY, Matrix.mul_apply] at hXe
    rw [hXe]
    show (kronBits (Ueᵀ) (1 : QOp n') * (V₀ : QOp (r + n'))) _ _ = _
    rw [Matrix.mul_apply, sum_split r n']
    refine Finset.sum_congr rfl (fun a' _ => ?_)
    rw [Finset.sum_eq_single v]
    · rw [kron_entry, Matrix.transpose_apply, Matrix.one_apply, if_pos rfl, mul_one, mul_comm]
    · intro v' _ hv'
      rw [kron_entry, Matrix.one_apply, if_neg (Ne.symm hv'), mul_zero, zero_mul]
    · simp
  refine ⟨U₀, W⁻¹ * V, ?_, ?_⟩
  · intro x hx
    have hxS := not_mem_ancT_ones _ _ hnm x hx
    have hxeq : x = joinLast n (fun _ => true) (lastBits n x) := by
      conv_lhs => rw [← joinLast_fst_last hnm x]
      rw [(ancCond_iff x).1 hxS]
    have hVk : (V : QOp (r + n')) *ᵥ ket x = (W : QOp (r + n')) *ᵥ ket x := by
      funext y
      simp only [Matrix.mulVec, dotProduct, ket, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, if_true]
      rw [hxeq, hcolW]
    have hWinv : ((W⁻¹ : UGrp (Bits (r + n'))) : QOp (r + n')) * (W : QOp (r + n')) = 1 := by
      rw [← Submonoid.coe_mul, inv_mul_cancel]; rfl
    show ((W⁻¹ * V : UGrp (Bits (r + n'))) : QOp (r + n')) *ᵥ ket x = ket x
    rw [Submonoid.coe_mul, ← Matrix.mulVec_mulVec, hVk, Matrix.mulVec_mulVec, hWinv, Matrix.one_mulVec]
  · rw [mul_inv_cancel_left]

end R2Aux

open R2Aux

theorem solution (r n n' : ℕ) (h : n + n' ≤ r) (Φ : Superop (Bits n) (Bits n'))
    (V : UGrp (Bits (r + n'))) (hV : V ∈ extSet r n n' Φ) :
    ((haarU (Bits r)).prod (haarOn (ancT (r + n') n))).map (fV V) = muUnif r n n' Φ := by
  have h₀ : (extSet r n n' Φ).Nonempty := ⟨V, hV⟩
  unfold muUnif
  rw [dif_pos h₀]
  have hV₀ : h₀.some ∈ extSet r n n' Φ := h₀.some_mem
  obtain ⟨U₀, U₀', hU₀', hVeq⟩ := transitivity r n n' h Φ V h₀.some hV hV₀
  obtain ⟨W₀, hW₀⟩ := coord_eq_embedU _ U₀' hU₀'
  have hfV : fV V = fV h₀.some ∘ Prod.map (· * U₀) (U₀' * ·) := by
    funext p
    simp only [fV, Function.comp_apply, Prod.map_fst, Prod.map_snd]
    rw [hVeq, R2Aux.kronIdU_mul]
    simp only [mul_assoc]
  have hcont : Continuous (fV h₀.some) := by
    unfold fV
    exact (((R2Aux.kronIdU_continuous n').comp continuous_fst).mul continuous_const).mul continuous_snd
  have hm1 : Measurable (· * U₀ : UGrp (Bits r) → UGrp (Bits r)) := (continuous_mul_const U₀).measurable
  have hm2 : Measurable (U₀' * · : UGrp (Bits (r + n')) → UGrp (Bits (r + n'))) :=
    (continuous_const_mul U₀').measurable
  haveI : IsFiniteMeasure (haarOn (ancT (r + n') n)) := by unfold haarOn; infer_instance
  rw [hfV, ← Measure.map_map hcont.measurable (hm1.prodMap hm2),
    ← Measure.map_prod_map _ _ hm1 hm2, haarU_map_mul_right, ← hW₀, haarOn_map_mul_left]
