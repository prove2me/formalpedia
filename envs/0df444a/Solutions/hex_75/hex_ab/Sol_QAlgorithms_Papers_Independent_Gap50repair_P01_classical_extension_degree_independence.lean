-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Gap50repair.P01.classical_extension_degree_independence
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T00:56:15.562074+00:00
-- url     : https://prove2.me/submissions/03f0fd69-cba5-413d-916c-4ff72c96b110

import Definitions.hex_b5.hex_2e.Def_QAlgorithms_Papers_Independent_Gap50repair_P01

noncomputable section

open Set Filter QuadraticMap QuadraticForm
open scoped Topology

namespace P2M75ab

attribute [local instance] Classical.propDecidable

section Inertia

variable {M N : Type*} [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M]
  [AddCommGroup N] [Module ℝ N] [FiniteDimensional ℝ N]

lemma sigPos_le_finrank (Q : QuadraticForm ℝ M) : sigPos Q ≤ Module.finrank ℝ M := by
  obtain ⟨V, hV, -⟩ := exists_finrank_eq_sigPos_and_posDef Q
  rw [← hV]
  exact V.finrank_le

lemma sigPos_prod (Q : QuadraticForm ℝ M) (S : QuadraticForm ℝ N) :
    sigPos (Q.prod S) = sigPos Q + sigPos S := by
  classical
  obtain ⟨w, hw⟩ := Q.equivalent_weightedSumSquares
  obtain ⟨v, hv⟩ := S.equivalent_weightedSumSquares
  rw [QuadraticForm.sigPos_of_equiv_weightedSumSquares hw,
    QuadraticForm.sigPos_of_equiv_weightedSumSquares hv]
  let W := weightedSumSquares ℝ (Sum.elim w v)
  have he : Equivalent (Q.prod S) W := (hw.prod hv).trans ⟨{
    toLinearEquiv := (LinearEquiv.sumPiEquivProdPi ℝ _ _ (fun _ => ℝ)).symm
    map_app' := by
      rintro ⟨x, y⟩
      simp [W, weightedSumSquares_apply, prod_apply, Fintype.sum_sum_type] }⟩
  rw [QuadraticForm.sigPos_of_equiv_weightedSumSquares he]
  change {i | 0 < Sum.elim w v i}.ncard = _
  rw [Set.ncard_eq_toFinset_card' _, Set.ncard_eq_toFinset_card' _, Set.ncard_eq_toFinset_card' _]
  have hs : ({i | 0 < Sum.elim w v i} : Set _).toFinset =
      ({i | 0 < w i} : Set _).toFinset.disjSum ({i | 0 < v i} : Set _).toFinset := by
    ext (i | j) <;> simp
  rw [hs, Finset.card_disjSum]

lemma sigPos_eq_signature_compl {Q : QuadraticForm ℝ M} (h : Q.radical = ⊥) :
    sigPos Q + sigNeg Q = Module.finrank ℝ M := by
  have hr := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := Q)
  rw [h, finrank_bot, Nat.add_zero] at hr
  exact hr

lemma sigPos_congr_restrict {P : Submodule ℝ M} {Q : QuadraticForm ℝ M} :
    sigPos (Q.restrict P) =
      (Finset.range (Module.finrank ℝ M + 1) |>.filter
        (fun d => ∃ U : Submodule ℝ M, U ≤ P ∧ Module.finrank ℝ U = d ∧
          ∀ u ∈ U, u ≠ 0 → 0 < Q u)).sup id := by
  classical
  apply le_antisymm
  · obtain ⟨U, hU, hpos⟩ := exists_finrank_eq_sigPos_and_posDef (Q.restrict P)
    let U' : Submodule ℝ M := U.map P.subtype
    have hdim : Module.finrank ℝ U' = Module.finrank ℝ U :=
      (Submodule.equivMapOfInjective P.subtype P.subtype_injective U).finrank_eq.symm
    have hbound : sigPos (Q.restrict P) < Module.finrank ℝ M + 1 :=
      Nat.lt_succ_of_le ((hdim.trans hU) ▸ U'.finrank_le)
    apply Finset.le_sup (f := id)
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨hbound,
      U', ?_, hdim.trans hU, ?_⟩
    · rintro u ⟨v, -, rfl⟩
      exact v.property
    · rintro u ⟨v, hv, rfl⟩ hne
      exact hpos ⟨v, hv⟩ (by simpa using hne)
  · apply Finset.sup_le
    intro d hd
    obtain ⟨U, hUP, hdim, hpos⟩ := (Finset.mem_filter.mp hd).2
    let U' : Submodule ℝ P := U.comap P.subtype
    change d ≤ sigPos (Q.restrict P)
    rw [← hdim, ← (Submodule.comapSubtypeEquivOfLe hUP).finrank_eq]
    apply (sigPos_isGreatest (Q.restrict P)).2
    refine ⟨U', rfl, ?_⟩
    intro u hu
    exact hpos u.val u.property (by simpa using hu)

end Inertia

section Continuity

variable {X M : Type*} [TopologicalSpace X] [NormedAddCommGroup M] [NormedSpace ℝ M]
  [FiniteDimensional ℝ M]

/-- Strict positivity of a continuous family of quadratic forms on a fixed subspace
persists locally, by compactness of the unit sphere in the subspace. -/
lemma eventually_le_sigPos {Q : X → QuadraticForm ℝ M} {x : X}
    (hcont : Continuous fun z : X × M => Q z.1 z.2) :
    ∀ᶠ y in 𝓝 x, sigPos (Q x) ≤ sigPos (Q y) := by
  obtain ⟨V, hdim, hV⟩ := exists_finrank_eq_sigPos_and_posDef (Q x)
  have hpos : ∀ᶠ y in 𝓝 x, ∀ v ∈ Metric.sphere (0 : V) 1, 0 < Q y (v : M) := by
    apply (isCompact_sphere (0 : V) 1).eventually_forall_of_forall_eventually
    intro v hv
    have hc : Continuous (fun z : X × V => Q z.1 (z.2 : M)) :=
      hcont.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
    have hv' : v ≠ 0 := by
      intro h
      simp [h] at hv
    exact hc.continuousAt.eventually (lt_mem_nhds (hV v hv'))
  filter_upwards [hpos] with y hy
  rw [← hdim]
  apply (sigPos_isGreatest (Q y)).2
  refine ⟨V, rfl, ?_⟩
  intro v hv
  let r : ℝ := ‖v‖⁻¹
  have hr : 0 < r := inv_pos.mpr (norm_pos_iff.mpr hv)
  have hunit : r • v ∈ Metric.sphere (0 : V) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)
  have h := hy (r • v) hunit
  change 0 < Q y (r • (v : M)) at h
  rw [QuadraticMap.map_smul, smul_eq_mul] at h
  exact pos_of_mul_pos_right h (mul_nonneg hr.le hr.le)

lemma eventually_eq_sigPos {Q : X → QuadraticForm ℝ M} {x : X}
    (hcont : Continuous fun z : X × M => Q z.1 z.2) (hnd : (Q x).radical = ⊥) :
    ∀ᶠ y in 𝓝 x, sigPos (Q y) = sigPos (Q x) := by
  have hp := eventually_le_sigPos (x := x) hcont
  have hn := eventually_le_sigPos (x := x) (Q := fun y => -Q y) hcont.neg
  filter_upwards [hp, hn] with y hpy hny
  change sigNeg (Q x) ≤ sigNeg (Q y) at hny
  have hx := sigPos_eq_signature_compl hnd
  have hy := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := Q y)
  omega

end Continuity
end P2M75ab

namespace P2M75ab
open QuadraticMap QuadraticForm

lemma sigPos_smul_of_pos {M : Type*} [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M]
    (Q : QuadraticForm ℝ M) {r : ℝ} (hr : 0 < r) : sigPos (r • Q) = sigPos Q := by
  apply le_antisymm
  · obtain ⟨V, hdim, hV⟩ := exists_finrank_eq_sigPos_and_posDef (r • Q)
    apply (sigPos_isGreatest Q).2
    refine ⟨V, hdim, ?_⟩
    intro v hv
    exact pos_of_mul_pos_right (hV v hv) hr.le
  · obtain ⟨V, hdim, hV⟩ := exists_finrank_eq_sigPos_and_posDef Q
    apply (sigPos_isGreatest (r • Q)).2
    refine ⟨V, hdim, ?_⟩
    intro v hv
    exact mul_pos hr (hV v hv)

end P2M75ab

noncomputable section

open Set Filter Matrix QuadraticMap
open scoped BigOperators Topology Matrix.Norms.Frobenius ComplexConjugate

namespace P2M75ab

variable {d : Type*} [Fintype d]

set_option linter.unusedSectionVars false

private def pairing (H : Matrix d d ℂ) (v w : d → ℂ) : ℂ := star w ⬝ᵥ H *ᵥ v

private lemma pairing_conjTranspose (H : Matrix d d ℂ) (v w : d → ℂ) :
    pairing Hᴴ v w = star (pairing H w v) := by
  unfold pairing
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star, Matrix.star_dotProduct,
    dotProduct_comm (star v)]

private lemma pairing_apply_mulVec (H T : Matrix d d ℂ) (v w : d → ℂ) :
    pairing H (T *ᵥ v) w = pairing (H * T) v w := by
  simp only [pairing, Matrix.mulVec_mulVec]

private lemma pairing_mulVec_apply (H T : Matrix d d ℂ) (v w : d → ℂ) :
    pairing H v (T *ᵥ w) = pairing (Tᴴ * H) v w := by
  unfold pairing
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]

private lemma pairing_smul (B : Matrix d d ℂ) (z : ℂ) (v w : d → ℂ) :
    pairing (z • B) v w = z * pairing B v w := by
  simp only [pairing, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

private def realBilin (H : Matrix d d ℂ) : LinearMap.BilinForm ℝ (d → ℂ) :=
  LinearMap.mk₂ ℝ (fun v w => (pairing H v w).re)
    (by simp [pairing, Matrix.mulVec_add, dotProduct_add])
    (by simp [pairing, Matrix.mulVec_smul, dotProduct_smul])
    (by simp [pairing, star_add, add_dotProduct])
    (by simp [pairing, star_smul, smul_dotProduct])

private def hermitianQuad (H : Matrix d d ℂ) : QuadraticForm ℝ (d → ℂ) :=
  (realBilin H).toQuadraticMap

private lemma realBilin_apply (H : Matrix d d ℂ) (v w : d → ℂ) :
    realBilin H v w = (pairing H v w).re := rfl

private lemma hermitianQuad_apply (H : Matrix d d ℂ) (v : d → ℂ) :
    hermitianQuad H v = (pairing H v v).re := rfl

private lemma hermitianQuad_neg (H : Matrix d d ℂ) : hermitianQuad (-H) = -hermitianQuad H := by
  ext v
  simp [hermitianQuad_apply, pairing, Matrix.neg_mulVec, dotProduct_neg]

private lemma hermitianQuad_smul (t : ℝ) (H : Matrix d d ℂ) :
    hermitianQuad ((t : ℂ) • H) = t • hermitianQuad H := by
  ext v
  simp only [hermitianQuad_apply, pairing_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, _root_.smul_apply, smul_eq_mul]

private lemma continuous_hermitianQuad :
    Continuous (fun z : Matrix d d ℂ × (d → ℂ) => hermitianQuad z.1 z.2) := by
  simp only [hermitianQuad_apply, pairing, Matrix.mulVec, dotProduct, Pi.star_apply]
  fun_prop

private lemma realBilin_symm {H : Matrix d d ℂ} (hH : H.IsHermitian) (v w : d → ℂ) :
    realBilin H v w = realBilin H w v := by
  simp only [realBilin_apply]
  rw [← hH.eq, pairing_conjTranspose, Complex.star_def, Complex.conj_re, hH.eq]

private lemma pairing_eq_zero_of_forall_realBilin_eq_zero {H : Matrix d d ℂ}
    (V : Submodule ℂ (d → ℂ)) {v : d → ℂ}
    (hv : ∀ w ∈ V, realBilin H v w = 0) : ∀ w ∈ V, pairing H v w = 0 := by
  intro w hw
  have hre : (pairing H v w).re = 0 := hv w hw
  have him : (pairing H v w).im = 0 := by
    have h := hv (Complex.I • w) (V.smul_mem _ hw)
    simpa [realBilin_apply, pairing, star_smul, smul_dotProduct, Complex.star_def,
      neg_mul, Complex.I_mul_re] using h
  exact Complex.ext hre him

private lemma radical_hermitianQuad_restrict_eq_bot {H : Matrix d d ℂ} (hH : H.IsHermitian)
    (V : Submodule ℂ (d → ℂ))
    (hnd : ∀ v ∈ V, (∀ w ∈ V, pairing H v w = 0) → v = 0) :
    ((hermitianQuad H).restrict (V.restrictScalars ℝ)).radical = ⊥ := by
  let B := (realBilin H).restrict (V.restrictScalars ℝ)
  have heq : B.toQuadraticMap = (hermitianQuad H).restrict (V.restrictScalars ℝ) := by
    ext v; rfl
  rw [← heq, QuadraticMap.radical_eq_ker_associated,
    QuadraticMap.associated_left_inverse (S := ℝ) (B₁ := B) (fun x y => realBilin_symm hH x y)]
  rw [Submodule.eq_bot_iff]
  intro v hv
  change B v = 0 at hv
  apply Subtype.ext
  apply hnd v v.property
  apply pairing_eq_zero_of_forall_realBilin_eq_zero V
  intro w hw
  exact DFunLike.congr_fun hv ⟨w, hw⟩

variable [DecidableEq d]

private lemma pairing_nondegenerate {H : Matrix d d ℂ} (hH : IsUnit H.det) {v : d → ℂ}
    (h : ∀ w, pairing H v w = 0) : v = 0 := by
  have hzero : H *ᵥ v = 0 := by
    ext i
    have hi := h (Pi.single i 1)
    simpa [pairing, Pi.star_single, single_dotProduct] using hi
  have h' := congrArg (fun x => H⁻¹ *ᵥ x) hzero
  simpa [Matrix.mulVec_mulVec, H.nonsing_inv_mul hH] using h'

private lemma radical_hermitianQuad_eq_bot {H : Matrix d d ℂ} (hHerm : H.IsHermitian)
    (hH : IsUnit H.det) : (hermitianQuad H).radical = ⊥ := by
  rw [hermitianQuad, QuadraticMap.radical_eq_ker_associated,
    QuadraticMap.associated_left_inverse (S := ℝ) (realBilin_symm hHerm), Submodule.eq_bot_iff]
  intro v hv
  apply pairing_nondegenerate hH
  have hv' : ∀ w ∈ (⊤ : Submodule ℂ (d → ℂ)), realBilin H v w = 0 :=
    fun w _ => DFunLike.congr_fun (LinearMap.mem_ker.mp hv) w
  exact fun w => pairing_eq_zero_of_forall_realBilin_eq_zero ⊤ hv' w trivial

end P2M75ab

namespace P2M75ab

open Set Filter Matrix QuadraticMap QuadraticForm
set_option linter.unusedSectionVars false

open scoped BigOperators Topology Matrix.Norms.Frobenius ComplexConjugate

section Pencil
variable {d : Type*} [Fintype d] [DecidableEq d]

private def pencil (H T : Matrix d d ℂ) (s : ℝ) : Matrix d d ℂ :=
  H * (T - (s : ℂ) • 1)

private lemma pencil_hermitian {H T : Matrix d d ℂ} (hH : H.IsHermitian) (hT : Tᴴ * H = H * T)
    (s : ℝ) : (pencil H T s).IsHermitian := by
  change (H * (T - (s : ℂ) • 1))ᴴ = _
  unfold pencil
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
    hH.eq, Matrix.conjTranspose_one, show star (s : ℂ) = s from Complex.conj_ofReal s,
    sub_mul, mul_sub, hT, smul_mul_assoc, one_mul, mul_smul_comm, mul_one]

private lemma continuous_pencil (H : Matrix d d ℂ) :
    Continuous (fun z : Matrix d d ℂ × ℝ => pencil H z.1 z.2) := by
  unfold pencil
  fun_prop

private def realSpectrum (T : Matrix d d ℂ) : Set ℝ :=
  {s | (pencil (1 : Matrix d d ℂ) T s).det = 0}

private lemma finite_realSpectrum (T : Matrix d d ℂ) : (realSpectrum T).Finite := by
  refine (T.charpoly.roots.toFinset.finite_toSet.preimage Complex.ofReal_injective.injOn).subset ?_
  intro s hs
  change (s : ℂ) ∈ T.charpoly.roots.toFinset
  rw [Multiset.mem_toFinset, Polynomial.mem_roots T.charpoly_monic.ne_zero, Polynomial.IsRoot.def,
    Matrix.eval_charpoly]
  have h : (-(T - (s : ℂ) • 1)).det = 0 := by
    rw [Matrix.det_neg, show (T - (s : ℂ) • 1).det = 0 by simpa [realSpectrum, pencil] using hs, mul_zero]
  have hm : (s : ℂ) • (1 : Matrix d d ℂ) = Matrix.diagonal (fun _ => (s : ℂ)) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  simpa only [neg_sub, hm, Matrix.scalar_apply] using h

private def pencilIndex (H T : Matrix d d ℂ) (s : ℝ) : ℕ :=
  sigPos (hermitianQuad (pencil H T s))

set_option maxHeartbeats 800000 in
private lemma eventually_eq_pencilIndex {H T : Matrix d d ℂ} (hH : H.IsHermitian)
    (hHd : IsUnit H.det) (hT : Tᴴ * H = H * T) {s : ℝ} (hs : s ∉ realSpectrum T) :
    ∀ᶠ z : Matrix d d ℂ × ℝ in 𝓝 (T, s), pencilIndex H z.1 z.2 = pencilIndex H T s := by
  have hcont : Continuous (fun z : (Matrix d d ℂ × ℝ) × (d → ℂ) =>
      hermitianQuad (pencil H z.1.1 z.1.2) z.2) := by
    have hprod : Continuous (fun z : (Matrix d d ℂ × ℝ) × (d → ℂ) =>
        (pencil H z.1.1 z.1.2, z.2)) :=
      ((continuous_pencil H).comp continuous_fst).prodMk continuous_snd
    have hq : Continuous (fun z : Matrix d d ℂ × (d → ℂ) => hermitianQuad z.1 z.2) :=
      continuous_hermitianQuad
    have hcomp := Continuous.comp (g := fun z : Matrix d d ℂ × (d → ℂ) => hermitianQuad z.1 z.2) hq hprod
    exact hcomp
  have hdet : IsUnit (pencil H T s).det := by
    rw [pencil, Matrix.det_mul]
    exact hHd.mul (isUnit_iff_ne_zero.mpr (by simpa [realSpectrum, pencil] using hs))
  have hrad : (hermitianQuad (pencil H T s)).radical = ⊥ :=
    radical_hermitianQuad_eq_bot (pencil_hermitian hH hT s) hdet
  exact @eventually_eq_sigPos (Matrix d d ℂ × ℝ) (d → ℂ) _ _ _ _
    (fun z => hermitianQuad (pencil H z.1 z.2)) (T, s) hcont hrad

private def spectralSpace (T : Matrix d d ℂ) (s : ℂ) : Submodule ℂ (d → ℂ) :=
  Module.End.maxGenEigenspace (toLin' T) s

private def spectralRange (T : Matrix d d ℂ) (s : ℂ) : Submodule ℂ (d → ℂ) :=
  ((toLin' T - s • 1) ^ Module.finrank ℂ (d → ℂ) : Module.End ℂ (d → ℂ)).range

private lemma spectralSpace_compl (T : Matrix d d ℂ) (s : ℂ) :
    IsCompl (spectralSpace T s) (spectralRange T s) := by
  let L : Module.End ℂ (d → ℂ) := (toLin' T - s • 1)
  let k := Module.finrank ℂ (d → ℂ)
  have hk : spectralSpace T s = (L ^ k).ker := by
    simp [spectralSpace, L, k, Module.End.maxGenEigenspace_eq_genEigenspace_finrank,
      Module.End.genEigenspace_nat]
  have hr : spectralRange T s = (L ^ k).range := rfl
  have hdis : Disjoint (spectralSpace T s) (spectralRange T s) := by
    simpa only [spectralSpace, ← Module.End.maxGenEigenspace_eq_genEigenspace_finrank,
      Module.End.genEigenrange_nat, spectralRange] using
      (Module.End.generalized_eigenvec_disjoint_range_ker (toLin' T) s).symm
  refine ⟨hdis, codisjoint_iff.mpr ?_⟩
  have h := Submodule.finrank_sup_add_finrank_inf_eq (spectralSpace T s) (spectralRange T s)
  rw [hdis.eq_bot, finrank_bot, add_zero, hk, hr] at h
  have hsum := LinearMap.finrank_range_add_finrank_ker (L ^ k)
  apply Submodule.eq_top_of_finrank_eq
  rw [hk, hr]
  omega

private lemma pairing_pow_shift {H T : Matrix d d ℂ} (hT : Tᴴ * H = H * T) (s : ℝ)
    (k : ℕ) (v w : d → ℂ) :
    pairing H v (((toLin' T - (s : ℂ) • 1) ^ k : Module.End ℂ (d → ℂ)) w) =
    pairing H (((toLin' T - (s : ℂ) • 1) ^ k : Module.End ℂ (d → ℂ)) v) w := by
  let L : Matrix d d ℂ := T - (s : ℂ) • 1
  have hL : Lᴴ * H = H * L := by
    dsimp [L]
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      star_trivial, sub_mul, mul_sub, hT,
      smul_mul_assoc, one_mul, mul_smul_comm, mul_one]
  induction k generalizing v w with
  | zero => simp
  | succ k ih =>
    have he : (toLin' T - (s : ℂ) • 1 : Module.End ℂ (d → ℂ)) = toLin' L := by
      let e : Matrix d d ℂ ≃ₐ[ℂ] Module.End ℂ (d → ℂ) := Matrix.toLinAlgEquiv'
      change e T - (s : ℂ) • 1 = e L
      have hsc : e ((s : ℂ) • (1 : Matrix d d ℂ)) = (s : ℂ) • 1 := by
        rw [map_smul, map_one]
      change e T - (s : ℂ) • 1 = e (T - (s : ℂ) • 1)
      rw [map_sub, hsc]
    conv_lhs => rw [pow_succ, Module.End.mul_apply, ih, he]
    conv_rhs => rw [pow_succ', Module.End.mul_apply, he]
    simp only [Matrix.toLin'_apply, pairing_mulVec_apply, pairing_apply_mulVec, hL]

private lemma pairing_orthogonal_fitting {H T : Matrix d d ℂ} (hT : Tᴴ * H = H * T)
    (s : ℝ) {v w : d → ℂ} (hv : v ∈ spectralSpace T (s : ℂ)) (hw : w ∈ spectralRange T (s : ℂ)) :
    pairing H v w = 0 := by
  obtain ⟨w, rfl⟩ := hw
  have hv' : ((toLin' T - (s : ℂ) • 1) ^ Module.finrank ℂ (d → ℂ) :
      Module.End ℂ (d → ℂ)) v = 0 := by
    simpa only [spectralSpace, Module.End.maxGenEigenspace_eq_genEigenspace_finrank,
      Module.End.genEigenspace_nat, LinearMap.mem_ker] using hv
  rw [pairing_pow_shift hT, hv']
  simp [pairing]

private lemma pairing_left_add (H : Matrix d d ℂ) (v w x : d → ℂ) :
    pairing H (v + w) x = pairing H v x + pairing H w x := by
  simp [pairing, Matrix.mulVec_add, dotProduct_add]

private lemma pairing_right_add (H : Matrix d d ℂ) (v w x : d → ℂ) :
    pairing H v (w + x) = pairing H v w + pairing H v x := by
  simp [pairing, star_add, add_dotProduct]

private lemma spectralSpace_mapsTo (T : Matrix d d ℂ) (z : ℂ) :
    MapsTo (T.mulVec) (spectralSpace T z) (spectralSpace T z) := by
  intro v hv
  have hcomm : Commute (toLin' T : Module.End ℂ (d → ℂ)) (toLin' T - z • 1) :=
    (Commute.refl _).sub_right ((Commute.one_right _).smul_right _)
  have hk : spectralSpace T z = ((toLin' T - z • 1) ^ Module.finrank ℂ (d → ℂ) :
      Module.End ℂ (d → ℂ)).ker := by
    rw [spectralSpace, Module.End.maxGenEigenspace_eq_genEigenspace_finrank, Module.End.genEigenspace_nat]
  change v ∈ spectralSpace T z at hv
  change (toLin' T) v ∈ spectralSpace T z
  rw [hk, LinearMap.mem_ker] at hv ⊢
  rw [← Module.End.mul_apply, ← (hcomm.pow_right _).eq, Module.End.mul_apply, hv, map_zero]

private lemma pairing_orthogonal_fitting_pencil {H T : Matrix d d ℂ}
    (hT : Tᴴ * H = H * T) (s r : ℝ) {v w : d → ℂ}
    (hv : v ∈ spectralSpace T (s : ℂ)) (hw : w ∈ spectralRange T (s : ℂ)) :
    pairing (pencil H T r) v w = 0 := by
  rw [pencil, ← pairing_apply_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec]
  exact pairing_orthogonal_fitting hT s ((spectralSpace T (s : ℂ)).sub_mem
    (spectralSpace_mapsTo T s hv) ((spectralSpace T (s : ℂ)).smul_mem _ hv)) hw

private lemma sigPos_pencil_split {H T : Matrix d d ℂ} (hH : H.IsHermitian)
    (hT : Tᴴ * H = H * T) (s r : ℝ) :
    pencilIndex H T r =
      sigPos ((hermitianQuad (pencil H T r)).restrict ((spectralSpace T (s : ℂ)).restrictScalars ℝ)) +
      sigPos ((hermitianQuad (pencil H T r)).restrict ((spectralRange T (s : ℂ)).restrictScalars ℝ)) := by
  let V := (spectralSpace T (s : ℂ)).restrictScalars ℝ
  let W := (spectralRange T (s : ℂ)).restrictScalars ℝ
  let Q := hermitianQuad (pencil H T r)
  have hcompl : IsCompl V W := (Submodule.isCompl_restrictScalars_iff (S := ℝ)).mpr (spectralSpace_compl T s)
  let e := V.prodEquivOfIsCompl W hcompl
  have heq : Equivalent ((Q.restrict V).prod (Q.restrict W)) Q := ⟨{
    toLinearEquiv := e
    map_app' := by
      rintro ⟨v, w⟩
      have hvw : pairing (pencil H T r) v w = 0 :=
        pairing_orthogonal_fitting_pencil hT s r v.property w.property
      have hwv : pairing (pencil H T r) w v = 0 := by
        have h := pairing_conjTranspose (pencil H T r) w v
        rw [(pencil_hermitian hH hT r).eq, hvw, star_zero] at h
        exact h
      change Q ((v : d → ℂ) + w) = Q v + Q w
      simp only [Q, hermitianQuad_apply, pairing_left_add, pairing_right_add, hvw, hwv,
        zero_add, add_zero, Complex.add_re] }⟩
  change sigPos Q = sigPos (Q.restrict V) + sigPos (Q.restrict W)
  rw [← heq.sigPos_eq, sigPos_prod]

private lemma radical_pencil_restrict_range {H T : Matrix d d ℂ} (hH : H.IsHermitian)
    (hHd : IsUnit H.det) (hT : Tᴴ * H = H * T) (s : ℝ) :
    ((hermitianQuad (pencil H T s)).restrict ((spectralRange T (s : ℂ)).restrictScalars ℝ)).radical = ⊥ := by
  apply radical_hermitianQuad_restrict_eq_bot (pencil_hermitian hH hT s)
  intro v hv hvv
  have hW : ∀ w, pairing (pencil H T s) v w = 0 := by
    intro w
    obtain ⟨⟨x, y⟩, hxy⟩ := (Submodule.prodEquivOfIsCompl _ _ (spectralSpace_compl T s)).surjective w
    rw [← hxy, Submodule.coe_prodEquivOfIsCompl', pairing_right_add, hvv _ y.property, add_zero]
    have hx := pairing_orthogonal_fitting_pencil hT s s x.property hv
    have h := pairing_conjTranspose (pencil H T s) v x
    rw [(pencil_hermitian hH hT s).eq, hx, star_zero] at h
    exact h
  have hshift : (T - (s : ℂ) • 1) *ᵥ v = 0 := by
    apply pairing_nondegenerate hHd
    intro w
    rw [pairing_apply_mulVec]
    exact hW w
  have hlin : (toLin' T - (s : ℂ) • 1 : Module.End ℂ (d → ℂ)) v = 0 := by
    simpa [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.toLin'_apply] using hshift
  have hvs : v ∈ spectralSpace T (s : ℂ) := by
    change v ∈ Module.End.maxGenEigenspace _ _
    apply Module.End.eigenspace_le_maxGenEigenspace
    simpa [Module.End.eigenspace, Module.End.genEigenspace_nat, LinearMap.mem_ker] using (sub_eq_zero.mp (show T *ᵥ v - (s : ℂ) • v = 0 from hlin))
  exact Submodule.disjoint_def.mp (spectralSpace_compl T s).disjoint _ hvs hv

private lemma radical_scaled_pencil_space {H T : Matrix d d ℂ} (hH : H.IsHermitian)
    (hHd : IsUnit H.det) (hT : Tᴴ * H = H * T) (s r u : ℝ) (hrs : r ≠ s) :
    ((hermitianQuad (H * ((u : ℂ) • (T - (s : ℂ) • 1) + ((s - r : ℝ) : ℂ) • 1))).restrict
      ((spectralSpace T (s : ℂ)).restrictScalars ℝ)).radical = ⊥ := by
  let V := spectralSpace T (s : ℂ)
  let D : Module.End ℂ (d → ℂ) := toLin' T - (s : ℂ) • 1
  let B := H * ((u : ℂ) • (T - (s : ℂ) • 1) + ((s - r : ℝ) : ℂ) • 1)
  have hB : B.IsHermitian := by
    have heq : B = (u : ℂ) • pencil H T s + ((s - r : ℝ) : ℂ) • H := by
      simp [B, pencil, mul_add]
    rw [heq]
    exact ((pencil_hermitian hH hT s).smul (show IsSelfAdjoint (u : ℂ) from Complex.conj_ofReal u)).add
      (hH.smul (show IsSelfAdjoint ((s - r : ℝ) : ℂ) from Complex.conj_ofReal (s - r)))
  apply radical_hermitianQuad_restrict_eq_bot hB
  intro v hv hvv
  have hDmap : ∀ x ∈ V, D x ∈ V := by
    intro x hx
    exact V.sub_mem (spectralSpace_mapsTo T s hx) (V.smul_mem _ hx)
  let R : Module.End ℂ V := D.restrict hDmap
  have hnil : IsNilpotent R := by
    refine ⟨Module.finrank ℂ (d → ℂ), ?_⟩
    rw [Module.End.pow_restrict]
    ext x i
    have hx : (D ^ Module.finrank ℂ (d → ℂ)) x.val = 0 := by
      simpa only [V, spectralSpace, Module.End.maxGenEigenspace_eq_genEigenspace_finrank,
        Module.End.genEigenspace_nat, LinearMap.mem_ker, D] using x.property
    exact congrFun hx i
  let c : ℂ := (s - r : ℝ)
  have hc : c ≠ 0 := by
    change ((s - r : ℝ) : ℂ) ≠ 0
    exact_mod_cast sub_ne_zero.mpr hrs.symm
  have hunit : IsUnit ((u : ℂ) • R + c • 1) := by
    have hh : IsNilpotent (((u : ℂ) / c) • R : Module.End ℂ V) := hnil.smul _
    have hu := IsNilpotent.isUnit_one_sub (R := Module.End ℂ V)
      (IsNilpotent.neg (R := Module.End ℂ V) hh)
    have ha : IsUnit (c • (1 : Module.End ℂ V)) := by
      refine ⟨⟨c • 1, c⁻¹ • 1, ?_, ?_⟩, rfl⟩ <;>
        simp [smul_smul, hc]
    have h := ha.mul hu
    have eq : (c • (1 : Module.End ℂ V)) * (1 - -(((u : ℂ) / c) • R)) =
        (u : ℂ) • R + c • 1 := by
      have hc' : c * ((u : ℂ) / c) = u := by field_simp
      ext x i
      change c * (x.val i - -( (u : ℂ) / c * (R x).val i)) = (u : ℂ) * (R x).val i + c * x.val i
      linear_combination (R x).val i * hc' 
    rwa [eq] at h
  have hVsep : ∀ x ∈ V, (∀ w ∈ V, pairing H x w = 0) → x = 0 := by
    intro x hx hpair
    apply pairing_nondegenerate hHd
    intro w
    obtain ⟨⟨y, z⟩, hyz⟩ := (Submodule.prodEquivOfIsCompl _ _ (spectralSpace_compl T s)).surjective w
    rw [← hyz, Submodule.coe_prodEquivOfIsCompl', pairing_right_add, hpair _ y.property,
      pairing_orthogonal_fitting hT s hx z.property, add_zero]
  let v' : V := ⟨v, hv⟩
  have heval (w : d → ℂ) :
      pairing H (((u : ℂ) • R + c • 1) v').val w = pairing B v w := by
    change _ = pairing (H * _) v w
    rw [← pairing_apply_mulVec]
    congr 1
    simp [v', R, D, c, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.sub_mulVec,
      Matrix.toLin'_apply]
  have hzero : ((u : ℂ) • R + c • 1) v' = 0 := by
    apply Subtype.ext
    exact hVsep _ (Submodule.coe_mem _) (fun w hw => (heval w).trans (hvv w hw))
  have hinj : Function.Injective (fun x : V => ((u : ℂ) • R + c • 1) x) := by
    obtain ⟨q, hq⟩ := hunit
    change ↑q = (u : ℂ) • R + c • 1 at hq
    rw [← hq]
    refine Function.LeftInverse.injective (g := fun x => (↑q⁻¹ : Module.End ℂ V) x) ?_
    intro x
    change ((↑q⁻¹ : Module.End ℂ V) * ↑q) x = x
    simp
  exact congrArg Subtype.val (hinj (hzero.trans (map_zero _).symm))

set_option maxHeartbeats 800000 in
private lemma sigPos_scaled_pencil_space {H T : Matrix d d ℂ} (hH : H.IsHermitian)
    (hHd : IsUnit H.det) (hT : Tᴴ * H = H * T) (s r : ℝ) (hrs : r ≠ s) :
    sigPos ((hermitianQuad (pencil H T r)).restrict ((spectralSpace T (s : ℂ)).restrictScalars ℝ)) =
      sigPos ((hermitianQuad (((s - r : ℝ) : ℂ) • H)).restrict
        ((spectralSpace T (s : ℂ)).restrictScalars ℝ)) := by
  let V := (spectralSpace T (s : ℂ)).restrictScalars ℝ
  let B (u : ℝ) := H * ((u : ℂ) • (T - (s : ℂ) • 1) + ((s - r : ℝ) : ℂ) • 1)
  let Q (u : ℝ) := (hermitianQuad (B u)).restrict V
  have hb : Continuous B := by unfold B; fun_prop
  have hcont : Continuous (fun z : ℝ × V => Q z.1 z.2) := by
    change Continuous (fun z : ℝ × V => hermitianQuad (B z.1) (z.2 : d → ℂ))
    have h : Continuous (fun z : ℝ × V => (B z.1, (z.2 : d → ℂ))) :=
      (hb.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)
    have hq : Continuous (fun z : Matrix d d ℂ × (d → ℂ) => hermitianQuad z.1 z.2) :=
      continuous_hermitianQuad
    have hcomp := @Continuous.comp (ℝ × _ ) (Matrix d d ℂ × (d → ℂ)) ℝ _ _ _
      _ (fun z => hermitianQuad z.1 z.2) hq h
    exact hcomp
  have hnc (u : ℝ) : (Q u).radical = ⊥ := radical_scaled_pencil_space hH hHd hT s r u hrs
  have hl : IsLocallyConstant (fun u => sigPos (Q u)) :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun u => @eventually_eq_sigPos ℝ V _ _ _ _ Q u hcont (hnc u)
  have heq := hl.apply_eq_of_preconnectedSpace (1 : ℝ) 0
  have h1 : B 1 = pencil H T r := by
    simp only [B, pencil, Complex.ofReal_one, one_smul, Complex.ofReal_sub, sub_smul]
    congr 1
    abel
  have h0 : B 0 = ((s - r : ℝ) : ℂ) • H := by simp [B]
  simpa only [Q, h1, h0] using heq

set_option maxHeartbeats 800000 in
private lemma sigPos_pencil_range_eventually_eq {H T : Matrix d d ℂ} (hH : H.IsHermitian)
    (hHd : IsUnit H.det) (hT : Tᴴ * H = H * T) (s : ℝ) :
    let W := (spectralRange T (s : ℂ)).restrictScalars ℝ
    ∀ᶠ r in 𝓝 s, sigPos ((hermitianQuad (pencil H T r)).restrict W) =
      sigPos ((hermitianQuad (pencil H T s)).restrict W) := by
  dsimp only
  let W := (spectralRange T (s : ℂ)).restrictScalars ℝ
  let Q (r : ℝ) := (hermitianQuad (pencil H T r)).restrict W
  change ∀ᶠ r in 𝓝 s, sigPos (Q r) = sigPos (Q s)
  have hcont : Continuous (fun z : ℝ × W => Q z.1 z.2) := by
    change Continuous (fun z : ℝ × W => hermitianQuad (pencil H T z.1) (z.2 : d → ℂ))
    have hb : Continuous (fun r : ℝ => pencil H T r) :=
      (continuous_pencil H).comp (continuous_const.prodMk continuous_id)
    have h : Continuous (fun z : ℝ × W => (pencil H T z.1, (z.2 : d → ℂ))) :=
      (hb.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)
    have hq : Continuous (fun z : Matrix d d ℂ × (d → ℂ) => hermitianQuad z.1 z.2) :=
      continuous_hermitianQuad
    have hcomp := @Continuous.comp (ℝ × _ ) (Matrix d d ℂ × (d → ℂ)) ℝ _ _ _
      _ (fun z => hermitianQuad z.1 z.2) hq h
    exact hcomp
  exact @eventually_eq_sigPos ℝ W _ _ _ _ Q s hcont (radical_pencil_restrict_range hH hHd hT s)

private def signedMultiplicity (H T : Matrix d d ℂ) (s : ℝ) : ℤ :=
  let Q := (hermitianQuad H).restrict ((spectralSpace T (s : ℂ)).restrictScalars ℝ)
  (sigPos Q : ℤ) - sigNeg Q

/-- The jump of the positive inertia through a real eigenvalue is the signed
inertia on the whole generalized eigenspace. -/
private lemma pencilIndex_eq_jump_locally {H T : Matrix d d ℂ} (hH : H.IsHermitian)
    (hHd : IsUnit H.det) (hT : Tᴴ * H = H * T) (s : ℝ) :
    ∃ c : ℤ, ∀ᶠ r in 𝓝 s, r ≠ s →
      (pencilIndex H T r : ℤ) = c + (if r < s then signedMultiplicity H T s else 0) := by
  let V := (spectralSpace T (s : ℂ)).restrictScalars ℝ
  let W := (spectralRange T (s : ℂ)).restrictScalars ℝ
  let Q := (hermitianQuad H).restrict V
  let c := sigPos ((hermitianQuad (pencil H T s)).restrict W)
  refine ⟨(c : ℤ) + sigNeg Q, ?_⟩
  have hne := sigPos_pencil_range_eventually_eq hH hHd hT s
  filter_upwards [hne] with r hr hrs
  have hsplit := sigPos_pencil_split hH hT s r
  rw [sigPos_scaled_pencil_space hH hHd hT s r hrs] at hsplit
  change pencilIndex H T r = sigPos ((hermitianQuad (((s - r : ℝ) : ℂ) • H)).restrict V) +
    sigPos ((hermitianQuad (pencil H T r)).restrict W) at hsplit
  change sigPos ((hermitianQuad (pencil H T r)).restrict W) = c at hr
  rw [hermitianQuad_smul, hr] at hsplit
  change (pencilIndex H T r : ℤ) = (c : ℤ) + sigNeg Q +
    (if r < s then (sigPos Q : ℤ) - sigNeg Q else 0)
  change pencilIndex H T r = sigPos ((s - r) • Q) + c at hsplit
  rcases lt_or_gt_of_ne hrs with hlt | hgt
  · rw [sigPos_smul_of_pos _ (sub_pos.mpr hlt)] at hsplit
    rw [hsplit, if_pos hlt]
    omega
  · have heq : (s - r) • Q = (r - s) • (-Q) := by ext x; simp [sub_mul]
    rw [heq, sigPos_smul_of_pos _ (sub_pos.mpr hgt)] at hsplit
    rw [hsplit, if_neg hgt.not_gt]
    simp [add_comm]

end Pencil
end P2M75ab

namespace P2M75ab

open Set Filter MeasureTheory
open scoped Topology BigOperators

private def stepSum (S : Finset ℝ) (w : ℝ → ℤ) (r : ℝ) : ℤ :=
  ∑ s ∈ S, if r < s then w s else 0

/-- Removing the jumps of a function locally constant outside a finite set gives a
constant function there. The values at the finitely many jump points are immaterial. -/
private lemma eq_const_add_stepSum (S : Finset ℝ) (f w : ℝ → ℤ)
    (hreg : ∀ s ∉ S, ∀ᶠ r in 𝓝 s, f r = f s)
    (hjump : ∀ s ∈ S, ∃ c : ℤ, ∀ᶠ r in 𝓝 s, r ≠ s → f r = c + (if r < s then w s else 0)) :
    ∃ c : ℤ, ∀ r ∉ S, f r = c + stepSum S w r := by
  classical
  let diff : ℝ → ℤ := fun r => f r - stepSum S w r
  have hmain : ∀ s : ℝ, ∃ c : ℤ, ∀ᶠ r in 𝓝 s, r ∉ S → diff r = c := by
    intro s
    have htail (U : Finset ℝ) (hs : s ∉ U) : ∀ᶠ r in 𝓝 s, stepSum U w r = stepSum U w s := by
      have he : ∀ᶠ r in 𝓝 s, ∀ a ∈ U, (r < a ↔ s < a) := by
        rw [Filter.eventually_all_finset]
        intro a ha
        rcases lt_or_gt_of_ne (show s ≠ a from fun h => hs (h ▸ ha)) with hlt | hgt
        · filter_upwards [Iio_mem_nhds hlt] with r hr
          exact iff_of_true hr hlt
        · filter_upwards [Ioi_mem_nhds hgt] with r hr
          exact iff_of_false hr.not_gt hgt.not_gt
      filter_upwards [he] with r hr
      exact Finset.sum_congr rfl fun a ha => if_congr (hr a ha) rfl rfl
    by_cases hs : s ∈ S
    · obtain ⟨c, hc⟩ := hjump s hs
      refine ⟨c - stepSum (S.erase s) w s, ?_⟩
      filter_upwards [hc, htail (S.erase s) (Finset.notMem_erase s S)] with r hr ht hnot
      have hne : r ≠ s := fun h => hnot (h ▸ hs)
      have hsplit : stepSum S w r = (if r < s then w s else 0) + stepSum (S.erase s) w r :=
        (Finset.add_sum_erase _ _ hs).symm
      change f r - stepSum S w r = _
      rw [hr hne, hsplit, ht]
      abel
    · refine ⟨diff s, ?_⟩
      filter_upwards [hreg s hs, htail S hs] with r hr ht _
      simp only [diff, hr, ht]
  choose c hc using hmain
  have hloc : IsLocallyConstant c := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro s
    obtain ⟨U, hsub, hU, hUs⟩ := eventually_nhds_iff.mp (hc s)
    filter_upwards [hU.mem_nhds hUs] with r hr
    have hall := Filter.Eventually.and (hc r) (eventually_mem_set.mpr (hU.mem_nhds hr))
    obtain ⟨a, ha⟩ : ∃ a : ℝ, a ∉ S ∧ a ∈ U ∧ diff a = c r := by
      have hl : {a | a ∈ U ∧ (a ∉ S → diff a = c r)} ∈ 𝓝 r :=
        hall.mono fun a ha => ⟨ha.2, ha.1⟩
      obtain ⟨O, hOsub, hO, hrO⟩ := mem_nhds_iff.mp hl
      have hfin : ¬ O.Finite := by
        intro hf
        obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hO r hrO
        have hz := measure_mono hball (μ := (volume : Measure ℝ))
        rw [hf.measure_zero _, Real.volume_ball] at hz
        exact (not_le.mpr (by positivity : 0 < 2 * ε)) (ENNReal.ofReal_eq_zero.mp (nonpos_iff_eq_zero.mp hz))
      obtain ⟨a, haO, haS⟩ := not_subset.mp (fun h : O ⊆ (S : Set ℝ) => hfin (S.finite_toSet.subset h))
      exact ⟨a, haS, (hOsub haO).1, (hOsub haO).2 haS⟩
    exact ha.2.2.symm.trans (hsub a ha.2.1 ha.1)
  refine ⟨c 0, fun r hr => ?_⟩
  have h := mem_of_mem_nhds (hc r) hr
  rw [hloc.apply_eq_of_preconnectedSpace r 0] at h
  change f r - stepSum S w r = _ at h
  omega

end P2M75ab

namespace P2M75ab
open Set Matrix QuadraticMap QuadraticForm Filter MeasureTheory
open scoped Topology BigOperators Matrix.Norms.Frobenius

section Integral
variable {d : Type*} [Fintype d] [DecidableEq d]

private def realRoots (T : Matrix d d ℂ) : Finset ℝ := (finite_realSpectrum T).toFinset

private lemma index_eq_stepSum {H T : Matrix d d ℂ} (hH : H.IsHermitian)
    (hHd : IsUnit H.det) (hT : Tᴴ * H = H * T) :
    ∃ c : ℤ, ∀ r ∉ realRoots T, (pencilIndex H T r : ℤ) =
      c + stepSum (realRoots T) (signedMultiplicity H T) r := by
  apply eq_const_add_stepSum
  · intro r hr
    have hr' : r ∉ realSpectrum T := by simpa [realRoots] using hr
    have hprod : Tendsto (fun s : ℝ => (T, s)) (𝓝 r) (𝓝 (T, r)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    exact (hprod.eventually (eventually_eq_pencilIndex hH hHd hT hr')).mono
      fun s hs => congrArg Nat.cast hs
  · intro r _
    exact pencilIndex_eq_jump_locally hH hHd hT r

private def indexWeight (r : ℝ) : ℝ := (1 + r ^ 2)⁻¹

private def integratedIndex (H T : Matrix d d ℂ) : ℝ :=
  ∫ r : ℝ, (pencilIndex H T r : ℝ) * indexWeight r

set_option maxHeartbeats 600000 in
private lemma eventually_pencilIndex_atTop {H T : Matrix d d ℂ} (hH : H.IsHermitian)
    (hHd : IsUnit H.det) : ∀ᶠ r : ℝ in atTop, pencilIndex H T r = sigNeg (hermitianQuad H) := by
  let B (u : ℝ) := (u : ℂ) • (H * T) - H
  let Q (u : ℝ) := hermitianQuad (B u)
  have hb : Continuous B := by unfold B; fun_prop
  have hq : Continuous (fun z : ℝ × (d → ℂ) => Q z.1 z.2) := by
    simp only [Q, hermitianQuad_apply, pairing, Matrix.mulVec, dotProduct, Pi.star_apply]
    fun_prop
  have hB₀ : B 0 = -H := by simp [B]
  have hnd : (Q 0).radical = ⊥ := by
    change (hermitianQuad (B 0)).radical = ⊥
    rw [hB₀]
    apply radical_hermitianQuad_eq_bot hH.neg
    rw [Matrix.det_neg]
    exact (isUnit_iff_ne_zero.mpr (by norm_num : (-1 : ℂ) ≠ 0)).pow _ |>.mul hHd
  have hloc := @eventually_eq_sigPos ℝ (d → ℂ) _ _ _ _ Q 0 hq hnd
  have heq := (tendsto_inv_atTop_zero (𝕜 := ℝ)).eventually hloc
  filter_upwards [eventually_gt_atTop (0 : ℝ), heq] with r hr he
  have hmat : pencil H T r = (r : ℂ) • B r⁻¹ := by
    simp [pencil, B, mul_sub, smul_sub, smul_smul, hr.ne']
  unfold pencilIndex
  rw [hmat, hermitianQuad_smul, sigPos_smul_of_pos _ hr]
  change sigPos (Q r⁻¹) = _
  rw [he]
  change sigPos (hermitianQuad (B 0)) = _
  rw [hB₀, hermitianQuad_neg, sigPos_neg]

private lemma index_eq_stepSum_normalized {H T : Matrix d d ℂ} (hH : H.IsHermitian)
    (hHd : IsUnit H.det) (hT : Tᴴ * H = H * T) :
    ∀ r ∉ realRoots T, (pencilIndex H T r : ℤ) =
      (sigNeg (hermitianQuad H) : ℤ) + stepSum (realRoots T) (signedMultiplicity H T) r := by
  obtain ⟨c, hc⟩ := index_eq_stepSum hH hHd hT
  have hb : ∀ᶠ r : ℝ in atTop, ∀ s ∈ realRoots T, s < r :=
    (Filter.eventually_all_finset _).mpr (fun s _ => eventually_gt_atTop s)
  obtain ⟨r, hr, hb⟩ := ((eventually_pencilIndex_atTop hH hHd).and hb).exists
  have hconst := hc r (fun h => (hb r h).false)
  have hz : stepSum (realRoots T) (signedMultiplicity H T) r = 0 := by
    unfold stepSum
    exact Finset.sum_eq_zero fun s hs => if_neg (hb s hs).not_gt
  rw [hr, hz, add_zero] at hconst
  simpa only [hconst] using hc

private lemma ae_index_eq_of_steps {H T : Matrix d d ℂ} {c : ℤ}
    (hc : ∀ r ∉ realRoots T, (pencilIndex H T r : ℤ) =
      c + stepSum (realRoots T) (signedMultiplicity H T) r) :
    (fun r => (pencilIndex H T r : ℝ)) =ᵐ[(volume : Measure ℝ)] fun r =>
      (c : ℝ) + ∑ s ∈ realRoots T, (Iio s).indicator (fun _ => (signedMultiplicity H T s : ℝ)) r := by
  classical
  filter_upwards [(finite_realSpectrum T).countable.ae_notMem (volume : Measure ℝ)] with r hr
  have h := congrArg (fun z : ℤ => (z : ℝ)) (hc r (by simpa [realRoots] using hr))
  simpa [stepSum, Set.indicator, Int.cast_sum, Int.cast_ite] using h

private lemma weightIntegrable : Integrable indexWeight := integrable_inv_one_add_sq

private lemma aestronglyMeasurable_weightedIndex {H T : Matrix d d ℂ} (hH : H.IsHermitian)
    (hHd : IsUnit H.det) (hT : Tᴴ * H = H * T) :
    AEStronglyMeasurable (fun r => (pencilIndex H T r : ℝ) * indexWeight r) volume := by
  obtain ⟨c, hc⟩ := index_eq_stepSum hH hHd hT
  have hm : Measurable (fun r : ℝ => (c : ℝ) + ∑ s ∈ realRoots T,
        (Iio s).indicator (fun _ => (signedMultiplicity H T s : ℝ)) r) :=
    measurable_const.add (Finset.measurable_sum _ (fun _ _ => measurable_const.indicator measurableSet_Iio))
  exact (hm.aestronglyMeasurable.mul weightIntegrable.aestronglyMeasurable).congr
    ((ae_index_eq_of_steps hc).mul EventuallyEq.rfl).symm

private def selfAdjointSet (H : Matrix d d ℂ) : Set (Matrix d d ℂ) := {T | Tᴴ * H = H * T}

set_option maxHeartbeats 1000000 in
private lemma continuousOn_integratedIndex {H : Matrix d d ℂ} (hH : H.IsHermitian)
    (hHd : IsUnit H.det) : ContinuousOn (integratedIndex H) (selfAdjointSet H) := by
  intro T hT
  have hT' : Tᴴ * H = H * T := hT
  let l := 𝓝[selfAdjointSet H] T
  have : l.IsCountablyGenerated := by
    dsimp [l]
    have : FirstCountableTopology (Matrix d d ℂ) :=
      (inferInstance : FirstCountableTopology (d → d → ℂ))
    infer_instance
  let bound (r : ℝ) := (Module.finrank ℝ (d → ℂ) : ℝ) * indexWeight r
  change Tendsto (fun S => ∫ r : ℝ, (pencilIndex H S r : ℝ) * indexWeight r) l
    (𝓝 (∫ r : ℝ, (pencilIndex H T r : ℝ) * indexWeight r))
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence bound ?_ ?_
    (weightIntegrable.const_mul _) ?_
  · filter_upwards [self_mem_nhdsWithin (a := T) (s := selfAdjointSet H)] with S hS
    exact aestronglyMeasurable_weightedIndex hH hHd hS
  · exact Eventually.of_forall fun S => Eventually.of_forall fun r => by
      have hnon : 0 ≤ indexWeight r := by unfold indexWeight; positivity
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hnon)]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast sigPos_le_finrank (hermitianQuad (pencil H S r))) hnon
  · filter_upwards [(finite_realSpectrum T).countable.ae_notMem (volume : Measure ℝ)] with r hr
    have hprod : Tendsto (fun S : Matrix d d ℂ => (S, r)) l (𝓝 (T, r)) :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds
    have h := hprod.eventually (eventually_eq_pencilIndex hH hHd hT' hr)
    apply tendsto_const_nhds.congr'
    exact h.mono fun S hS => by simp [hS]

private lemma integratedIndex_eq {H T : Matrix d d ℂ} (hH : H.IsHermitian)
    (hHd : IsUnit H.det) (hT : Tᴴ * H = H * T) :
    integratedIndex H T = (sigNeg (hermitianQuad H) : ℝ) * Real.pi +
      ∑ s ∈ realRoots T, (signedMultiplicity H T s : ℝ) * (Real.arctan s + Real.pi / 2) := by
  let c : ℤ := sigNeg (hermitianQuad H)
  have hc := index_eq_stepSum_normalized hH hHd hT
  let f (s r : ℝ) := (Iio s).indicator (fun r => (signedMultiplicity H T s : ℝ) * indexWeight r) r
  have hfi (s : ℝ) : Integrable (f s) :=
    (weightIntegrable.const_mul _).indicator measurableSet_Iio
  have heq : (fun r : ℝ => (pencilIndex H T r : ℝ) * indexWeight r) =ᵐ[volume]
      fun r => (c : ℝ) * indexWeight r + ∑ s ∈ realRoots T, f s r := by
    filter_upwards [ae_index_eq_of_steps hc] with r hr
    rw [hr, add_mul, Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro s _
    by_cases h : r < s <;> simp [f, h]
  rw [integratedIndex, integral_congr_ae heq,
    integral_add (weightIntegrable.const_mul _) (integrable_finsetSum _ (fun s _ => hfi s)),
    integral_finsetSum _ (fun s _ => hfi s), integral_const_mul]
  rw [show (∫ r : ℝ, indexWeight r) = Real.pi from integral_univ_inv_one_add_sq]
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  change (∫ r : ℝ, (Iio s).indicator (fun r => _ * indexWeight r) r) = _
  rw [integral_indicator measurableSet_Iio, integral_const_mul,
    ← integral_Iic_eq_integral_Iio]
  exact congrArg _ integral_Iic_inv_one_add_sq

end Integral
end P2M75ab

noncomputable section

open Set Filter Matrix
open scoped BigOperators Topology Matrix.Norms.Frobenius ComplexConjugate

namespace QAlgorithms.Papers.Independent.Gap50repair.P01

open QAlgorithms.Papers.Independent.Dependency50.P10 (complexify)
open QAlgorithms.Papers.Independent.Frontier30.P02 (IsSymplectic canonicalJ)

local notation "J₀" => canonicalJ

private lemma complexify_mul {n : ℕ} (A B : GroupedRealMatrix n) :
    complexify (A * B) = complexify A * complexify B := by
  exact Matrix.map_mul (f := Complex.ofRealHom)

private lemma complexify_transpose {n : ℕ} (A : GroupedRealMatrix n) :
    (complexify A)ᴴ = complexify Aᵀ := by
  ext i j
  simp [complexify, Matrix.conjTranspose_apply, Matrix.transpose_apply]

private lemma complexify_unit {n : ℕ} : complexify (1 : GroupedRealMatrix n) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [complexify, Matrix.one_apply, h]

private lemma complexify_neg {n : ℕ} (A : GroupedRealMatrix n) :
    complexify (-A) = -complexify A := by
  ext i j
  simp [complexify]

private lemma J_transpose (n : ℕ) : (J₀ n)ᵀ = -J₀ n := by
  simp [canonicalJ, Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg]

private lemma J_sq (n : ℕ) : J₀ n * J₀ n = -(1 : GroupedRealMatrix n) := by
  simp only [canonicalJ, Matrix.fromBlocks_multiply, zero_mul, neg_mul, one_mul,
    add_zero, mul_neg, zero_add, mul_one, neg_zero]
  simpa only [Matrix.fromBlocks_neg, neg_zero] using
    congrArg Neg.neg (Matrix.fromBlocks_one (α := ℝ) (l := Fin n) (m := Fin n))

private def kreinMatrix (n : ℕ) : CMat n := (-Complex.I) • complexify (J₀ n)

private lemma kreinMatrix_conjTranspose (n : ℕ) : (kreinMatrix n)ᴴ = kreinMatrix n := by
  simp [kreinMatrix, Matrix.conjTranspose_smul, complexify_transpose, J_transpose,
    complexify_neg]

private lemma kreinMatrix_sq (n : ℕ) : kreinMatrix n * kreinMatrix n = 1 := by
  simp only [kreinMatrix, smul_mul_assoc, mul_smul_comm, smul_smul, neg_mul_neg,
    Complex.I_mul_I, ← complexify_mul, J_sq, complexify_neg, complexify_unit, neg_smul,
    one_smul, neg_neg]

private def realCayley {n : ℕ} (A : GroupedRealMatrix n) : GroupedRealMatrix n :=
  (A + 1) * (A - 1)⁻¹

/-- Cayley transform with the cut at `1`; unit eigenvalues become real eigenvalues. -/
private def cayley {n : ℕ} (A : GroupedRealMatrix n) : CMat n :=
  Complex.I • complexify (realCayley A)

private lemma continuousAt_matrix_inv {𝕜 d : Type*} [NontriviallyNormedField 𝕜] [Fintype d]
    [DecidableEq d] {M : Matrix d d 𝕜} (hM : M.det ≠ 0) :
    ContinuousAt (fun N : Matrix d d 𝕜 => N⁻¹) M := by
  have heq : (fun N : Matrix d d 𝕜 => N⁻¹) = fun N => N.det⁻¹ • N.adjugate := by
    ext N i j
    rw [Matrix.inv_def, Ring.inverse_eq_inv]
  rw [heq]
  exact (continuous_id.matrix_det.continuousAt.inv₀ hM).smul continuous_id.matrix_adjugate.continuousAt

private lemma continuousAt_realCayley {n : ℕ} {A : GroupedRealMatrix n} (hA : (A - 1).det ≠ 0) :
    ContinuousAt realCayley A := by
  change ContinuousAt (fun M : GroupedRealMatrix n => (M + 1) * (M - 1)⁻¹) A
  have hsub : ContinuousAt (fun M : GroupedRealMatrix n => M - 1) A :=
    continuous_id.sub continuous_const |>.continuousAt
  have hinv := (continuousAt_matrix_inv hA).comp (x := A) hsub
  exact (continuous_id.add continuous_const).continuousAt.mul hinv

private lemma continuous_complexify (n : ℕ) :
    Continuous (complexify : GroupedRealMatrix n → CMat n) := by
  exact continuous_pi fun i => continuous_pi fun j =>
    Complex.continuous_ofReal.comp ((continuous_apply j).comp (continuous_apply i))

private lemma continuousAt_cayley {n : ℕ} {A : GroupedRealMatrix n} (hA : (A - 1).det ≠ 0) :
    ContinuousAt cayley A := by
  change ContinuousAt (fun M => Complex.I • complexify (realCayley M)) A
  have hc : ContinuousAt (fun _ : GroupedRealMatrix n => Complex.I) A := continuousAt_const
  exact hc.smul ((continuous_complexify n).continuousAt.comp (continuousAt_realCayley hA))

private lemma realCayley_J_symm {n : ℕ} (A : GroupedRealMatrix n) (hA : IsSymplectic A)
    (hdet : (A - 1).det ≠ 0) : (J₀ n * realCayley A)ᵀ = J₀ n * realCayley A := by
  let D := A - 1
  let B := A + 1
  have hD : IsUnit D.det := isUnit_iff_ne_zero.mpr hdet
  have hD' : D * D⁻¹ = 1 := D.mul_nonsing_inv hD
  have hDt' : (D⁻¹)ᵀ * Dᵀ = 1 := by simpa only [Matrix.transpose_mul, Matrix.transpose_one] using congrArg Matrix.transpose hD'
  have hJ : Aᵀ * J₀ n * A = J₀ n := hA
  have key : Dᵀ * J₀ n * B = -(Bᵀ * J₀ n * D) := by
    dsimp [D, B]
    rw [Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_one]
    noncomm_ring [hJ]
  have key' := congrArg (fun X => (D⁻¹)ᵀ * (X * D⁻¹)) key
  calc
    (J₀ n * realCayley A)ᵀ = -((D⁻¹)ᵀ * (Bᵀ * J₀ n)) := by
      change (J₀ n * (B * D⁻¹))ᵀ = _
      rw [Matrix.transpose_mul, Matrix.transpose_mul, J_transpose, mul_neg, mul_assoc]
    _ = J₀ n * realCayley A := by
      change -((D⁻¹)ᵀ * (Bᵀ * J₀ n)) = J₀ n * (B * D⁻¹)
      have hleft : (D⁻¹)ᵀ * (Dᵀ * J₀ n * B * D⁻¹) = J₀ n * (B * D⁻¹) := by
        simp only [mul_assoc, ← mul_assoc (D⁻¹)ᵀ Dᵀ, hDt', one_mul]
      have hright : (D⁻¹)ᵀ * (-(Bᵀ * J₀ n * D) * D⁻¹) = -((D⁻¹)ᵀ * (Bᵀ * J₀ n)) := by
        simp only [neg_mul, mul_neg, mul_assoc, hD', mul_one]
      exact hright.symm.trans (key'.symm.trans hleft)

private lemma kreinMatrix_mul_cayley {n : ℕ} (A : GroupedRealMatrix n) :
    kreinMatrix n * cayley A = complexify (J₀ n * realCayley A) := by
  simp [kreinMatrix, cayley, smul_smul,
    ← complexify_mul, Complex.I_mul_I]

private lemma cayley_selfAdjoint {n : ℕ} (A : GroupedRealMatrix n) (hA : IsSymplectic A)
    (hdet : (A - 1).det ≠ 0) : (cayley A)ᴴ * kreinMatrix n = kreinMatrix n * cayley A := by
  have h := congrArg Matrix.conjTranspose (kreinMatrix_mul_cayley A)
  rw [Matrix.conjTranspose_mul, kreinMatrix_conjTranspose, complexify_transpose,
    realCayley_J_symm A hA hdet, ← kreinMatrix_mul_cayley] at h
  exact h

private lemma omegaC_eq_dotProduct {n : ℕ} (v w : Coord n → ℂ) :
    omegaC v w = w ⬝ᵥ (complexify (J₀ n)) *ᵥ v := by
  have hvL (i : Fin n) : ((complexify (J₀ n)) *ᵥ v) (Sum.inl i) = -v (Sum.inr i) := by
    classical
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, complexify, canonicalJ,
      Matrix.neg_apply, Matrix.one_apply, apply_ite]
  have hvR (i : Fin n) : ((complexify (J₀ n)) *ᵥ v) (Sum.inr i) = v (Sum.inl i) := by
    classical
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, complexify, canonicalJ,
      Matrix.one_apply, apply_ite]
  unfold omegaC dotProduct
  rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [hvL, hvR]
  ring

private lemma kreinPairing_eq_re {n : ℕ} (v w : Coord n → ℂ) :
    kreinPairing v w = (star w ⬝ᵥ kreinMatrix n *ᵥ v).re := by
  rw [kreinPairing, omegaC_eq_dotProduct]
  simp only [kreinMatrix, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    neg_mul, Complex.neg_re, Complex.I_mul_re, neg_neg]
  rfl

/-- Real generalized eigenspaces can be identified before and after the Cayley transform. -/
private lemma cayley_genEigenspace {n : ℕ} (A : GroupedRealMatrix n) (hdet : (A - 1).det ≠ 0)
    (z : ℂ) (hz : z ≠ 1) :
    Module.End.maxGenEigenspace (toLin' (cayley A)) (Complex.I * (z + 1) / (z - 1)) = generalizedSpace A z := by
  let M := complexify A
  let D := complexify (A - 1)
  let B := complexify ((A - 1)⁻¹)
  let e : Matrix (Coord n) (Coord n) ℂ ≃ₐ[ℂ] Module.End ℂ (Coord n → ℂ) := Matrix.toLinAlgEquiv'
  let a := e M
  let b := e B
  have hD : D = M - 1 := by
    rw [← complexify_unit]
    exact Matrix.map_sub Complex.ofReal Complex.ofReal_sub _ _
  have hB₁ : B * D = 1 := by
    dsimp [B, D]
    rw [← complexify_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet), complexify_unit]
  have hB₂ : D * B = 1 := by
    dsimp [B, D]
    rw [← complexify_mul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), complexify_unit]
  let d := e D
  have hbd : b * d = 1 := by simp only [b, d, ← map_mul, hB₁, map_one]
  have hdb : d * b = 1 := by simp only [b, d, ← map_mul, hB₂, map_one]
  have hd : d = a - 1 := by simp [d, a, hD]
  have hcomm : Commute (a - z • 1) b := by
    have hab : Commute a b := by
      rw [show a = d + 1 by rw [hd, sub_add_cancel]]
      have : Commute d b := hdb.trans hbd.symm
      exact this.add_left (Commute.one_left b)
    exact hab.sub_left ((Commute.one_left b).smul_left z)
  have hC : toLin' (cayley A) = Complex.I • ((a + 1) * b) := by
    change e (Complex.I • complexify ((A + 1) * (A - 1)⁻¹)) = _
    have hadd : complexify (A + 1) = M + 1 := by
      rw [← complexify_unit]
      exact Matrix.map_add Complex.ofReal Complex.ofReal_add _ _
    simp [complexify_mul, hadd, a, b, B]
  let u := Complex.I * (z + 1) / (z - 1)
  let c := Complex.I - u
  have hcoeff : Complex.I + u = -(c * z) := by
    dsimp [c, u]
    field_simp [sub_ne_zero.mpr hz]
    ring
  have hc : c ≠ 0 := by
    intro hc
    rw [hc, zero_mul, neg_zero] at hcoeff
    have hi : Complex.I = u := sub_eq_zero.mp hc
    rw [← hi] at hcoeff
    have hz' := congrArg Complex.im hcoeff
    norm_num at hz'
  have hmul : toLin' (cayley A) - u • 1 = c • (b * (a - z • 1)) := by
    have haux : toLin' (cayley A) - u • 1 =
        (Complex.I • (a + 1) - u • d) * b := by
      rw [hC, sub_mul, smul_mul_assoc, smul_mul_assoc, hdb]
    rw [haux, hd, smul_add, smul_sub]
    have comb : Complex.I • a + Complex.I • (1 : Module.End ℂ _) -
        (u • a - u • 1) = c • (a - z • 1) := by
      rw [smul_sub, smul_smul, sub_eq_add_neg (c • a), ← neg_smul, ← hcoeff, add_smul]
      have hc' : c • a = Complex.I • a - u • a := sub_smul Complex.I u a
      rw [hc']
      abel
    rw [comb, smul_mul_assoc, hcomm.eq]
  simp only [Module.End.maxGenEigenspace_eq_genEigenspace_finrank, Module.End.genEigenspace_nat]
  have hdim : Module.finrank ℂ (Coord n → ℂ) = 2 * n := by
    simp [Fintype.card_sum, two_mul]
  change ((toLin' (cayley A) - u • 1) ^ Module.finrank ℂ (Coord n → ℂ)).ker =
    ((a - z • 1) ^ (2 * n)).ker
  rw [hdim, hmul, smul_pow, hcomm.symm.mul_pow]
  have hker : (b ^ (2 * n)).ker = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    have hleft : d ^ (2 * n) * b ^ (2 * n) = 1 := by
      have hdb' : Commute d b := hdb.trans hbd.symm
      rw [← hdb'.mul_pow, hdb, one_pow]
    refine (Function.LeftInverse.injective (g := ⇑(d ^ (2 * n))) ?_)
    intro x
    rw [← Module.End.mul_apply, hleft]
    rfl
  change (c ^ (2 * n) • ((b ^ (2 * n)) ∘ₗ ((a - z • 1) ^ (2 * n)))).ker = _
  rw [LinearMap.ker_smul _ _ (pow_ne_zero _ hc)]
  exact LinearMap.ker_comp_of_ker_eq_bot _ hker

end QAlgorithms.Papers.Independent.Gap50repair.P01

noncomputable section

open Set
open scoped Matrix.Norms.Frobenius

namespace QAlgorithms.Papers.Independent.Gap50repair.P01

open QAlgorithms.Papers.Independent.Dependency50.P10 (complexify)
open QAlgorithms.Papers.Independent.Frontier30.P02 (IsSymplectic)

private def turn (x : ℝ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))

private lemma integral_sub_of_turn_eq {x y : ℝ} (h : turn x = turn y) :
    ∃ k : ℤ, x - y = (k : ℝ) := by
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  refine ⟨k, ?_⟩
  have hδ : (2 * (Real.pi : ℂ) * Complex.I) * ((x : ℂ) - y - (k : ℂ)) = 0 := by
    linear_combination hk
  have hn : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  have hδ' := congrArg Complex.re ((mul_eq_zero.mp hδ).resolve_left hn)
  simpa using (sub_eq_zero.mp (show x - y - (k : ℝ) = 0 by simpa using hδ'))

private lemma eq_of_continuous_integral_of_eq {s : Set ℝ} (hs : IsPreconnected s)
    {f : ℝ → ℝ} (hf : ContinuousOn f s) (hint : ∀ t ∈ s, ∃ k : ℤ, f t = (k : ℝ))
    {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) : f x = f y := by
  have no_lt : ∀ {u v : ℝ}, u ∈ s → v ∈ s → ¬ f u < f v := by
    intro u v hu hv hlt
    obtain ⟨a, ha⟩ := hint u hu
    obtain ⟨b, hb⟩ := hint v hv
    have hab : a + 1 ≤ b := Int.add_one_le_iff.mpr (by exact_mod_cast (ha ▸ hb ▸ hlt))
    have hz : (a : ℝ) + 1 / 2 ∈ Icc (f u) (f v) := by
      have hab' : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab
      rw [ha, hb]
      constructor <;> linarith
    obtain ⟨w, hw, hwval⟩ := hs.intermediate_value hu hv hf hz
    obtain ⟨c, hc⟩ := hint w hw
    have hcast : (c : ℝ) = a + 1 / 2 := hc.symm.trans hwval
    have hac : a < c := by exact_mod_cast (show (a : ℝ) < c by linarith)
    have hgap : (a : ℝ) + 1 ≤ c := by exact_mod_cast (Int.add_one_le_iff.mpr hac)
    linarith
  exact le_antisymm (le_of_not_gt (no_lt hy hx)) (le_of_not_gt (no_lt hx hy))

private lemma windingLift_unique {f : ℝ → ℂ} {T : ℝ} (hT : 0 ≤ T) {j k : ℤ}
    (hj : IsWindingLift f T j) (hk : IsWindingLift f T k) : j = k := by
  obtain ⟨a, hac, ha0, haT, ha⟩ := hj
  obtain ⟨b, hbc, hb0, hbT, hb⟩ := hk
  have h := eq_of_continuous_integral_of_eq isPreconnected_Icc (hac.sub hbc)
    (fun t ht => integral_sub_of_turn_eq ((ha t ht).symm.trans (hb t ht)))
    (right_mem_Icc.mpr hT) (left_mem_Icc.mpr hT)
  change a T - b T = a 0 - b 0 at h
  rw [haT, hbT, ha0, hb0, sub_self] at h
  exact_mod_cast (sub_eq_zero.mp h)

private lemma winding_eq_of_lift {f : ℝ → ℂ} {T : ℝ} (hT : 0 ≤ T) {k : ℤ}
    (hk : IsWindingLift f T k) : winding f T = k := by
  have hex : ∃ j, IsWindingLift f T j := ⟨k, hk⟩
  unfold winding
  rw [dif_pos hex]
  exact windingLift_unique hT (Classical.choose_spec hex) hk

/-- A lift of the shared part can be continued over either tail. Each tail's specified
real phase has endpoint zero, so the integer endpoint is the same for both continuations. -/
private lemma transfer_windingLift {f g : ℝ → ℂ} {u v : ℝ → ℝ} {k : ℤ}
    (hfg : EqOn f g (Icc 0 1)) (huv₁ : u 1 = v 1) (huc : ContinuousOn u (Icc 1 2))
    (hvc : ContinuousOn v (Icc 1 2)) (hu2 : u 2 = 0) (hv2 : v 2 = 0)
    (hu : ∀ t ∈ Icc (1 : ℝ) 2, f t = turn (u t))
    (hv : ∀ t ∈ Icc (1 : ℝ) 2, g t = turn (v t))
    (hf : IsWindingLift f 2 k) : IsWindingLift g 2 k := by
  obtain ⟨a, hac, ha0, ha2, ha⟩ := hf
  have hdiff : ∀ t ∈ Icc (1 : ℝ) 2, a t - u t = (k : ℝ) := by
    intro t ht
    have heq := eq_of_continuous_integral_of_eq isPreconnected_Icc
      ((hac.mono (Icc_subset_Icc_left (by norm_num))).sub huc)
      (fun s hs => integral_sub_of_turn_eq ((ha s ⟨by linarith [hs.1], hs.2⟩).symm.trans (hu s hs)))
      ht (by norm_num : (2 : ℝ) ∈ Icc 1 2)
    change a t - u t = a 2 - u 2 at heq
    simpa [ha2, hu2] using heq
  have h1 : (1 : ℝ) ∈ Icc 1 2 := by norm_num
  have huv : turn (u 1) = turn (v 1) :=
    (hu 1 h1).symm.trans ((hfg (by norm_num : (1 : ℝ) ∈ Icc 0 1)).trans (hv 1 h1))
  let b : ℝ → ℝ := fun t => v t + (a 1 - v 1)
  have hb1 : b 1 = a 1 := by dsimp [b]; ring
  have hbc : ContinuousOn b (Icc 1 2) := hvc.add continuousOn_const
  have hb : ∀ t ∈ Icc (1 : ℝ) 2, g t = turn (b t) := by
    intro t ht
    have hl : turn (a 1) = turn (v 1) :=
      ((ha 1 (by norm_num)).symm.trans (hu 1 h1)).trans huv
    have hturn_add (x y : ℝ) : turn (x + y) = turn x * turn y := by
      simp only [turn, Complex.ofReal_add, mul_add, Complex.exp_add]
    have hzero : turn (a 1 - v 1) = 1 := by
      apply (mul_left_cancel₀ (Complex.exp_ne_zero _) : _)
      change turn (v 1) * turn (a 1 - v 1) = turn (v 1) * 1
      rw [← hturn_add, mul_one, ← hl]
      congr 1
    simpa [b, hturn_add, hzero] using hv t ht
  let lift : ℝ → ℝ := (Iic (1 : ℝ)).piecewise a b
  have hlift : ContinuousOn lift (Icc 0 2) := by
    apply ContinuousOn.piecewise
    · rw [frontier_Iic]
      rintro t ⟨_, ht⟩
      subst t
      exact hb1.symm
    · exact hac.mono inter_subset_left
    · rw [compl_Iic, closure_Ioi]
      exact hbc.mono fun t ht => ⟨ht.2, ht.1.2⟩
  refine ⟨lift, hlift, ?_, ?_, ?_⟩
  · simp [lift, ha0]
  · have hshift : a 1 - v 1 = (k : ℝ) := by
      rw [← huv₁]
      exact hdiff 1 h1
    simp [lift, b, hv2, hshift]
  · intro t ht
    by_cases ht₁ : t ≤ 1
    · have ht' : t ∈ Icc 0 1 := ⟨ht.1, ht₁⟩
      simpa [lift, piecewise, ht₁] using (hfg ht').symm.trans (ha t ht)
    · simpa [lift, piecewise, ht₁] using (show g t = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (b t : ℂ)) from
        hb t ⟨le_of_not_ge ht₁, ht.2⟩)

private lemma winding_eq_of_tail_phases (f g : ℝ → ℂ) (u v : ℝ → ℝ)
    (hfg : EqOn f g (Icc 0 1)) (huv : u 1 = v 1)
    (huc : ContinuousOn u (Icc 1 2)) (hvc : ContinuousOn v (Icc 1 2))
    (hu2 : u 2 = 0) (hv2 : v 2 = 0)
    (hu : ∀ t ∈ Icc (1 : ℝ) 2, f t = turn (u t))
    (hv : ∀ t ∈ Icc (1 : ℝ) 2, g t = turn (v t)) :
    winding f 2 = winding g 2 := by
  classical
  by_cases hf : ∃ k, IsWindingLift f 2 k
  · obtain ⟨k, hk⟩ := hf
    have hg := transfer_windingLift hfg huv huc hvc hu2 hv2 hu hv hk
    rw [winding_eq_of_lift (by norm_num) hk, winding_eq_of_lift (by norm_num) hg]
  · have hg : ¬ ∃ k, IsWindingLift g 2 k := by
      rintro ⟨k, hk⟩
      exact hf ⟨k, transfer_windingLift hfg.symm huv.symm hvc huc hv2 hu2 hv hu hk⟩
    simp [winding, hf, hg]

private def nonfixedSymplectic (n : ℕ) : Set (GroupedRealMatrix n) :=
  {A | IsSymplectic A ∧ (A - 1).det ≠ 0}

/-- A continuous normalized real phase on the nonfixed symplectic set suffices for
extension independence. -/
theorem extension_degree_independence_of_phase {n : ℕ}
    (phase : GroupedRealMatrix n → ℝ)
    (hcont : ContinuousOn phase (nonfixedSymplectic n))
    (hexp : ∀ A ∈ nonfixedSymplectic n, spectralRotation A ^ 2 = turn (phase A))
    (hplus : phase (wPlus n) = 0) (hminus : phase (wMinus n) = 0)
    (p e₁ e₂ : ℝ → GroupedRealMatrix n) (he₁ : IsExtension p e₁) (he₂ : IsExtension p e₂) :
    winding (fun t => spectralRotation (e₁ t) ^ 2) 2 =
      winding (fun t => spectralRotation (e₂ t) ^ 2) 2 := by
  have hsub : Icc (1 : ℝ) 2 ⊆ Icc 0 2 := Icc_subset_Icc_left (by norm_num)
  have hmaps (e : ℝ → GroupedRealMatrix n) (he : IsExtension p e) :
      MapsTo e (Icc 1 2) (nonfixedSymplectic n) :=
    fun t ht => ⟨he.1.2 t (hsub ht), he.2.2.1 t ht⟩
  have hagree : EqOn e₁ e₂ (Icc 0 1) := fun t ht => (he₁.2.1 t ht).trans (he₂.2.1 t ht).symm
  have hlast (e : ℝ → GroupedRealMatrix n) (he : IsExtension p e) : phase (e 2) = 0 :=
    he.2.2.2.elim (fun h => h ▸ hplus) (fun h => h ▸ hminus)
  exact winding_eq_of_tail_phases _ _ (phase ∘ e₁) (phase ∘ e₂)
    (fun _ ht => congrArg (fun A => spectralRotation A ^ 2) (hagree ht))
    (congrArg phase (hagree (by norm_num)))
    (hcont.comp (he₁.1.1.mono hsub) (hmaps e₁ he₁))
    (hcont.comp (he₂.1.1.mono hsub) (hmaps e₂ he₂))
    (hlast e₁ he₁) (hlast e₂ he₂)
    (fun t ht => hexp (e₁ t) (hmaps e₁ he₁ ht))
    (fun t ht => hexp (e₂ t) (hmaps e₂ he₂ ht))

end QAlgorithms.Papers.Independent.Gap50repair.P01

noncomputable section

open Set
open scoped BigOperators ComplexConjugate Matrix.Norms.Frobenius

namespace QAlgorithms.Papers.Independent.Gap50repair.P01

open QAlgorithms.Papers.Independent.Dependency50.P10 (complexify)
open QAlgorithms.Papers.Independent.Frontier30.P02 (IsSymplectic)

private def phaseTurn (x : ℝ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))

private def circleSpectrum {n : ℕ} (A : GroupedRealMatrix n) : Finset ℂ :=
  (eigenvalues A).filter (fun z => ‖z‖ = 1 ∧ z ≠ 1 ∧ z ≠ -1)

/-- The circle argument cut at the missing eigenvalue `1`, centered at `-1`. -/
private def centeredArg (z : ℂ) : ℝ := Complex.arg (-z)

private def spectralPhase {n : ℕ} (A : GroupedRealMatrix n) : ℝ :=
  ∑ z ∈ circleSpectrum A, (kreinPositive A z / 2 : ℕ) * centeredArg z / Real.pi

private lemma exp_centeredArg {z : ℂ} (hz : ‖z‖ = 1) :
    Complex.exp (Complex.I * (centeredArg z : ℂ)) = -z := by
  simpa [centeredArg, hz, mul_comm] using Complex.norm_mul_exp_arg_mul_I (-z)

private lemma turn_add (x y : ℝ) : phaseTurn (x + y) = phaseTurn x * phaseTurn y := by
  simp only [phaseTurn, Complex.ofReal_add, mul_add, Complex.exp_add]

private lemma turn_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    phaseTurn (∑ i ∈ s, f i) = ∏ i ∈ s, phaseTurn (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [phaseTurn]
  | @insert a s hnot ih => rw [Finset.sum_insert hnot, Finset.prod_insert hnot, turn_add, ih]

private lemma turn_arg_factor {z : ℂ} (hz : ‖z‖ = 1) (k : ℕ) :
    phaseTurn ((k : ℝ) * centeredArg z / Real.pi) = (z ^ k) ^ 2 := by
  unfold phaseTurn
  simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have harg : 2 * (Real.pi : ℂ) * Complex.I * (k * (centeredArg z : ℂ) / (Real.pi : ℂ)) =
      (k : ℂ) * (2 * (Complex.I * (centeredArg z : ℂ))) := by
    field_simp
  rw [harg, Complex.exp_nat_mul, two_mul, Complex.exp_add, exp_centeredArg hz]
  rw [← _root_.sq, neg_sq, ← pow_mul, Nat.mul_comm 2 k, pow_mul]

private lemma spectralRotation_sq_eq_turn_phase {n : ℕ} (A : GroupedRealMatrix n) :
    spectralRotation A ^ 2 = phaseTurn (spectralPhase A) := by
  classical
  rw [spectralPhase, turn_sum]
  unfold spectralRotation
  rw [mul_pow, ← pow_mul, Nat.mul_comm _ 2, pow_mul]
  simp only [neg_one_sq, one_pow, one_mul]
  change (∏ z ∈ circleSpectrum A, z ^ (kreinPositive A z / 2)) ^ 2 = _
  rw [← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro z hz
  have hz' := (Finset.mem_filter.mp hz).2.1
  exact (turn_arg_factor hz' _).symm

private lemma mem_eigenvalues_diagonal {n : ℕ} (d : Coord n → ℝ) {z : ℂ}
    (hz : z ∈ eigenvalues (Matrix.diagonal d)) : ∃ i, z = (d i : ℂ) := by
  classical
  have hdiag : complexify (Matrix.diagonal d) = Matrix.diagonal (fun i => (d i : ℂ)) := by
    ext i j
    by_cases h : i = j
    · subst j; simp [complexify]
    · simp [complexify, Matrix.diagonal_apply_ne _ h]
  have hroot := (Polynomial.mem_roots'.mp (Multiset.mem_toFinset.mp hz)).2
  rw [Polynomial.IsRoot.def, hdiag, Matrix.charpoly_diagonal, Polynomial.eval_prod] at hroot
  obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.mp hroot
  use i
  simpa [sub_eq_zero] using hi

private lemma spectralPhase_diagonal {n : ℕ} (d : Coord n → ℝ) :
    spectralPhase (Matrix.diagonal d) = 0 := by
  classical
  unfold spectralPhase
  apply Finset.sum_eq_zero
  intro z hz
  obtain ⟨hzroot, hznorm, hzne, hzne'⟩ := Finset.mem_filter.mp hz
  obtain ⟨i, hi⟩ := mem_eigenvalues_diagonal d hzroot
  rw [hi, Complex.norm_real, Real.norm_eq_abs, abs_eq (by norm_num : (0 : ℝ) ≤ 1)] at hznorm
  rcases hznorm with h | h
  · exact (hzne (by simp [hi, h])).elim
  · exact (hzne' (by simp [hi, h])).elim

private lemma spectralPhase_wPlus (n : ℕ) : spectralPhase (wPlus n) = 0 := by
  rw [wPlus, ← Matrix.diagonal_one, Matrix.diagonal_neg]
  exact spectralPhase_diagonal _

private lemma spectralPhase_wMinus (n : ℕ) : spectralPhase (wMinus n) = 0 :=
  spectralPhase_diagonal _

end QAlgorithms.Papers.Independent.Gap50repair.P01

namespace P2M75ab
open Set Matrix QuadraticMap QuadraticForm
open scoped BigOperators ComplexConjugate Matrix.Norms.Frobenius

section Parity
variable {d : Type*} [Fintype d] [DecidableEq d]

private lemma pairing_unitary_congr (H : Matrix d d ℂ) (U : Matrix.unitaryGroup d ℂ)
    (v : d → ℂ) : hermitianQuad (Unitary.conjStarAlgAut ℂ _ U H) ((Matrix.UnitaryGroup.toLinearEquiv U) v) =
    hermitianQuad H v := by
  have hU : (U.val)ᴴ * U.val = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using (Unitary.star_mul_self_of_mem U.property)
  simp only [hermitianQuad_apply]
  change (pairing (Unitary.conjStarAlgAut ℂ (Matrix d d ℂ) U H) (U.val *ᵥ v) (U.val *ᵥ v)).re = _
  rw [pairing_apply_mulVec, pairing_mulVec_apply, Unitary.conjStarAlgAut_apply,
    Matrix.star_eq_conjTranspose]
  simp only [mul_assoc, hU, mul_one, ← mul_assoc U.valᴴ U.val, one_mul]

private lemma sigPos_diag_hermitian_even (w : d → ℝ) :
    Even (sigPos (hermitianQuad (Matrix.diagonal (fun i => (w i : ℂ))))) := by
  let e₁ : (d → ℂ) ≃ₗ[ℝ] d → ℝ × ℝ := LinearEquiv.piCongrRight (fun _ => Complex.equivRealProdLm)
  let e₂ : (d → ℝ × ℝ) ≃ₗ[ℝ] (d → ℝ) × (d → ℝ) := {
    toFun := fun x => (fun i => (x i).1, fun i => (x i).2)
    invFun := fun x i => (x.1 i, x.2 i)
    left_inv := by intro x; funext i; exact Prod.eta _
    right_inv := by intro x; exact Prod.eta _
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  let Q := weightedSumSquares ℝ w
  have hiso : Equivalent (hermitianQuad (Matrix.diagonal (fun i => (w i : ℂ)))) (Q.prod Q) :=
    ⟨{ toLinearEquiv := e₁.trans e₂
       map_app' := fun v => by
        change Q.prod Q ((e₁.trans e₂) v) = _
        have hcoords : (e₁.trans e₂) v = ((fun i => (v i).re), (fun i => (v i).im)) := rfl
        rw [hcoords, prod_apply]
        simp only [Q, weightedSumSquares_apply, smul_eq_mul]
        rw [← Finset.sum_add_distrib, hermitianQuad_apply, pairing]
        simp only [Matrix.mulVec_diagonal, dotProduct, Complex.re_sum]
        apply Finset.sum_congr rfl
        intro i _
        have hnorm := Complex.normSq_eq_conj_mul_self (z := v i)
        change _ = (conj (v i) * ((w i : ℂ) * v i)).re
        rw [show conj (v i) * ((w i : ℂ) * v i) = (w i : ℂ) * (conj (v i) * v i) by ring,
          ← hnorm]
        simp [Complex.mul_re, Complex.normSq_apply]
        ring }⟩
  rw [hiso.sigPos_eq, sigPos_prod]
  exact ⟨_, rfl⟩

private lemma sigPos_hermitian_even {H : Matrix d d ℂ} (hH : H.IsHermitian) :
    Even (sigPos (hermitianQuad H)) := by
  have hs := hH.spectral_theorem
  let U := hH.eigenvectorUnitary
  let B : Matrix d d ℂ := Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ))
  have he : Equivalent (hermitianQuad B) (hermitianQuad H) := ⟨{
    toLinearEquiv := (Matrix.UnitaryGroup.toLinearEquiv U).restrictScalars ℝ
    map_app' := fun v => by
      change hermitianQuad H ((Matrix.UnitaryGroup.toLinearEquiv U) v) = _
      rw [hs]
      exact pairing_unitary_congr B U v }⟩
  rw [← he.sigPos_eq]
  exact sigPos_diag_hermitian_even _

omit [DecidableEq d] in
private lemma sigPos_hermitian_restrict_even {H : Matrix d d ℂ} (hH : H.IsHermitian)
    (V : Submodule ℂ (d → ℂ)) :
    Even (sigPos ((hermitianQuad H).restrict (V.restrictScalars ℝ))) := by
  let ι := Fin (Module.finrank ℂ V)
  let e : V ≃ₗ[ℂ] ι → ℂ := (Module.finBasis ℂ V).equivFun
  let F := LinearMap.toMatrix' (V.subtype.comp e.symm.toLinearMap)
  let B := Fᴴ * H * F
  have hB : B.IsHermitian := by
    change Bᴴ = B
    simpa only [B, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hH.eq] using
      (Matrix.mul_assoc Fᴴ H F).symm
  let er : (V.restrictScalars ℝ) ≃ₗ[ℝ] ι → ℂ :=
    ((Submodule.restrictScalarsEquiv ℝ ℂ (d → ℂ) V).trans e).restrictScalars ℝ
  have he : Equivalent ((hermitianQuad H).restrict (V.restrictScalars ℝ)) (hermitianQuad B) :=
    ⟨{ toLinearEquiv := er
       map_app' := fun v => by
        change (pairing B (er v) (er v)).re = (pairing H v.val v.val).re
        have hv : F *ᵥ er v = v.val := by
          rw [← Matrix.toLin'_apply]
          simp [F, er]
          rfl
        unfold B
        rw [Matrix.mul_assoc]
        change ((star (er v)) ⬝ᵥ (Fᴴ * (H * F)) *ᵥ er v).re = _
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec,
          ← Matrix.mulVec_mulVec, hv]
        rfl }⟩
  rw [he.sigPos_eq]
  exact sigPos_hermitian_even hB

end Parity
end P2M75ab

namespace QAlgorithms.Papers.Independent.Gap50repair.P01

open P2M75ab Set Filter Matrix QuadraticMap QuadraticForm
open QAlgorithms.Papers.Independent.Dependency50.P10 (complexify)
open QAlgorithms.Papers.Independent.Frontier30.P02 (IsSymplectic)
open scoped Matrix.Norms.Frobenius ComplexConjugate Topology BigOperators

private def circleCayley (z : ℂ) : ℂ := Complex.I * (z + 1) / (z - 1)

private def circleUncayley (s : ℝ) : ℂ := ((s : ℂ) + Complex.I) / ((s : ℂ) - Complex.I)

private lemma real_sub_I_ne_zero (s : ℝ) : (s : ℂ) - Complex.I ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  simp at him

private lemma circleUncayley_ne_one (s : ℝ) : circleUncayley s ≠ 1 := by
  intro h
  have hx := (div_eq_iff (real_sub_I_ne_zero s)).mp h
  have him := congrArg Complex.im hx
  norm_num at him

private lemma circleUncayley_unit (s : ℝ) : ‖circleUncayley s‖ = 1 := by
  have he : Complex.normSq ((s : ℂ) + Complex.I) = Complex.normSq ((s : ℂ) - Complex.I) := by
    simp [Complex.normSq_apply]
  have he' : ‖(s : ℂ) + Complex.I‖ = ‖(s : ℂ) - Complex.I‖ := by
    simp only [Complex.normSq_eq_norm_sq] at he
    nlinarith [norm_nonneg ((s : ℂ) + Complex.I), norm_nonneg ((s : ℂ) - Complex.I)]
  rw [circleUncayley, norm_div, he', div_self (norm_ne_zero_iff.mpr (real_sub_I_ne_zero s))]

private lemma circleCayley_circleUncayley (s : ℝ) : circleCayley (circleUncayley s) = s := by
  unfold circleCayley
  have hd := sub_ne_zero.mpr (circleUncayley_ne_one s)
  apply (div_eq_iff hd).mpr
  unfold circleUncayley
  field_simp [real_sub_I_ne_zero]
  ring

private lemma circleCayley_real {z : ℂ} (hz : ‖z‖ = 1) (hne : z ≠ 1) :
    ((circleCayley z).re : ℂ) = circleCayley z := by
  have hzz : z * conj z = 1 := by
    simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
  have hconj : conj (circleCayley z) = circleCayley z := by
    unfold circleCayley
    have hd : z - 1 ≠ 0 := sub_ne_zero.mpr hne
    have hc : conj z - 1 ≠ 0 := by
      rw [← map_one (starRingEnd ℂ), ← map_sub]
      exact (map_ne_zero_iff _ (starRingEnd ℂ).injective).2 hd
    simp only [map_div₀, map_mul, map_add, map_one, map_sub, Complex.conj_I]
    field_simp [hd, hc]
    linear_combination (-2) * hzz
  apply Complex.ext
  · simp
  · have h := congrArg Complex.im hconj
    simp at h
    simp
    linarith

private lemma circleUncayley_circleCayley {z : ℂ} (hz : ‖z‖ = 1) (hne : z ≠ 1) :
    circleUncayley (circleCayley z).re = z := by
  unfold circleUncayley
  apply (div_eq_iff (real_sub_I_ne_zero _)).mpr
  rw [circleCayley_real hz hne]
  unfold circleCayley
  field_simp [sub_ne_zero.mpr hne]
  ring

private lemma centeredArg_circleUncayley (s : ℝ) :
    centeredArg (circleUncayley s) = -(2 * Real.arctan s) := by
  have hden : (1 + s ^ 2 : ℝ) ≠ 0 := by positivity
  have h := Real.cos_sq_arctan s
  have hcos : Real.cos (-(2 * Real.arctan s)) = (1 - s ^ 2) / (1 + s ^ 2) := by
    rw [Real.cos_neg, Real.cos_two_mul, h]
    field_simp
    ring
  have hsin : Real.sin (-(2 * Real.arctan s)) = -(2 * s / (1 + s ^ 2)) := by
    rw [Real.sin_neg, Real.sin_two_mul, ← neg_inj, Real.sin_arctan, Real.cos_arctan]
    have hsq : (√(1 + s ^ 2)) ^ 2 = 1 + s ^ 2 := Real.sq_sqrt (by positivity)
    have hsq' : √(1 + s ^ 2) ≠ 0 := by positivity
    field_simp [hsq', hden]
    linear_combination (-s) * hsq
  have hex : Complex.cos ((-(2 * Real.arctan s) : ℝ) : ℂ) +
      Complex.sin ((-(2 * Real.arctan s) : ℝ) : ℂ) * Complex.I = -circleUncayley s := by
    apply Complex.ext <;>
      simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.add_re, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.mul_I_re, Complex.mul_I_im, add_zero, zero_add,
        hcos, hsin, Complex.neg_re, Complex.neg_im, circleUncayley, Complex.div_re, Complex.div_im,
        Complex.sub_re, Complex.add_re, Complex.sub_im, Complex.add_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.normSq_apply] <;>
      ring_nf
  unfold centeredArg
  rw [← hex, Complex.arg_cos_add_sin_mul_I]
  have hθ := Real.arctan_mem_Ioo s
  constructor <;> linarith [hθ.1, hθ.2]

end QAlgorithms.Papers.Independent.Gap50repair.P01

namespace P2M75ab

open Set Filter Matrix QuadraticMap QuadraticForm
open scoped Matrix.Norms.Frobenius ComplexConjugate Topology BigOperators

section Symmetry
variable {d : Type*} [Fintype d] [DecidableEq d]

private lemma mem_realRoots_iff (T : Matrix d d ℂ) (s : ℝ) :
    s ∈ realRoots T ↔ Module.End.HasEigenvalue (toLin' T) (s : ℂ) := by
  rw [realRoots, Set.Finite.mem_toFinset, Module.End.hasEigenvalue_iff, Module.End.eigenspace_def]
  let e : Matrix d d ℂ ≃ₐ[ℂ] Module.End ℂ (d → ℂ) := Matrix.toLinAlgEquiv'
  have he : toLin' T - (s : ℂ) • 1 = e (T - (s : ℂ) • 1) := by
    change e T - (s : ℂ) • 1 = _
    rw [map_sub, map_smul, map_one]
  rw [he, ne_eq, LinearMap.ker_eq_bot]
  change (pencil 1 T s).det = 0 ↔ ¬ Function.Injective ((T - (s : ℂ) • 1).mulVec)
  rw [pencil, one_mul, Matrix.mulVec_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, not_ne_iff]

private lemma unit_of_not_mem_realRoots (T : Matrix d d ℂ) {s : ℝ}
    (hs : s ∉ realRoots T) : spectralSpace T (s : ℂ) = ⊥ := by
  have hker : (Module.End.eigenspace (toLin' T) (s : ℂ)) = ⊥ := by
    simpa [mem_realRoots_iff, Module.End.hasEigenvalue_iff] using hs
  apply (Submodule.eq_bot_iff _).mpr
  intro v hv
  obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace _ _ _).mp hv
  have hlin : Function.Injective (toLin' T - (s : ℂ) • 1 : Module.End ℂ (d → ℂ)) :=
    LinearMap.ker_eq_bot.mp (by simpa [Module.End.eigenspace_def] using hker)
  have he := hk.trans (LinearMap.map_zero ((toLin' T - (s : ℂ) • 1 : Module.End ℂ (d → ℂ)) ^ k)).symm
  rw [Module.End.pow_apply, Module.End.pow_apply] at he
  exact (hlin.iterate k) he

omit [DecidableEq d] in
private lemma pairing_conj_both (H : Matrix d d ℂ) (v w : d → ℂ) :
    pairing (H.map star) (star v) (star w) = star (pairing H v w) := by
  simp [pairing, Matrix.mulVec, dotProduct, Pi.star_apply, mul_comm]

omit [DecidableEq d] in
private lemma star_mulVec_eq (T : Matrix d d ℂ) (v : d → ℂ) :
    star (T *ᵥ v) = T.map star *ᵥ star v := by
  ext i
  simp [Matrix.mulVec, dotProduct, Pi.star_apply]

private lemma star_spectralSpace_iff (T : Matrix d d ℂ)
    (hT : T.map star = -T) (s : ℝ) (v : d → ℂ) :
    v ∈ spectralSpace T (s : ℂ) ↔ star v ∈ spectralSpace T ((-s : ℝ) : ℂ) := by
  have hh (a : ℝ) (x : d → ℂ) :
      star ((toLin' T - (a : ℂ) • 1 : Module.End ℂ (d → ℂ)) x) =
      -((toLin' T - ((-a : ℝ) : ℂ) • 1 : Module.End ℂ (d → ℂ)) (star x)) := by
    change star (T *ᵥ x - (a : ℂ) • x) = -(T *ᵥ star x - ((-a : ℝ) : ℂ) • star x)
    rw [star_sub, star_mulVec_eq, hT, Matrix.neg_mulVec, star_smul,
      show star (a : ℂ) = a from Complex.conj_ofReal _, Complex.ofReal_neg]
    ext i
    simp [sub_eq_add_neg, add_comm]
  have hp (a : ℝ) (k : ℕ) (x : d → ℂ) :
      star (((toLin' T - (a : ℂ) • 1) ^ k : Module.End ℂ (d → ℂ)) x) =
      ((-1 : ℂ) ^ k) • (((toLin' T - ((-a : ℝ) : ℂ) • 1) ^ k : Module.End ℂ (d → ℂ)) (star x)) := by
    induction k generalizing x with
    | zero => simp
    | succ k ih =>
      simp only [pow_succ', Module.End.mul_apply, hh, ih, map_smul, neg_mul, one_mul, neg_smul]
  have hf (a : ℝ) (x : d → ℂ) (hx : x ∈ spectralSpace T (a : ℂ)) :
      star x ∈ spectralSpace T ((-a : ℝ) : ℂ) := by
    obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace _ _ _).mp hx
    apply (Module.End.mem_maxGenEigenspace _ _ _).mpr
    refine ⟨k, ?_⟩
    have he := hp a k x
    rw [hk, star_zero, eq_comm, smul_eq_zero] at he
    exact he.resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  exact ⟨hf s v, fun hv => by simpa using hf (-s) (star v) hv⟩

private lemma realRoots_neg_mem_iff (T : Matrix d d ℂ) (hT : T.map star = -T) (s : ℝ) :
    -s ∈ realRoots T ↔ s ∈ realRoots T := by
  have f (a : ℝ) (ha : a ∈ realRoots T) : -a ∈ realRoots T := by
    obtain ⟨v, hv⟩ := (mem_realRoots_iff T a |>.mp ha).exists_hasEigenvector
    rw [Module.End.hasEigenvector_iff] at hv
    have hV : star v ∈ spectralSpace T ((-a : ℝ) : ℂ) :=
      (star_spectralSpace_iff T hT a v).mp (Module.End.eigenspace_le_maxGenEigenspace hv.1)
    by_contra h
    rw [unit_of_not_mem_realRoots _ h, Submodule.mem_bot] at hV
    exact hv.2 (star_eq_zero.mp hV)
  exact ⟨fun hs => by simpa using f (-s) hs, f s⟩

private lemma positive_eq_negative_of_conjugate (H T : Matrix d d ℂ)
    (hH : H.map star = -H) (hT : T.map star = -T) (s : ℝ) :
    sigPos ((hermitianQuad H).restrict ((spectralSpace T (-s : ℝ)).restrictScalars ℝ)) =
    sigNeg ((hermitianQuad H).restrict ((spectralSpace T (s : ℂ)).restrictScalars ℝ)) := by
  let X := (spectralSpace T (s : ℂ)).restrictScalars ℝ
  let Y := (spectralSpace T ((-s : ℝ) : ℂ)).restrictScalars ℝ
  let e : Y ≃ₗ[ℝ] X := {
    toFun v := ⟨star v.val, by change star v.val ∈ spectralSpace T (s : ℂ); simpa using (star_spectralSpace_iff T hT (-s) v.val).mp v.property⟩
    invFun v := ⟨star v.val, (star_spectralSpace_iff T hT s v.val).mp v.property⟩
    left_inv v := Subtype.ext (star_star v.val)
    right_inv v := Subtype.ext (star_star v.val)
    map_add' v w := Subtype.ext (star_add v.val w.val)
    map_smul' r v := Subtype.ext (by simp [star_smul, star_trivial]) }
  have hq (v : d → ℂ) : hermitianQuad H (star v) = -hermitianQuad H v := by
    have h := pairing_conj_both H v v
    rw [hH] at h
    have hneg : pairing (-H) (star v) (star v) = -pairing H (star v) (star v) := by
      simp [pairing, Matrix.neg_mulVec, dotProduct_neg]
    have he := congrArg Complex.re (hneg.symm.trans h)
    simp only [Complex.neg_re, Complex.star_def, Complex.conj_re] at he
    exact neg_eq_iff_eq_neg.mp he
  have hiso : Equivalent ((hermitianQuad H).restrict Y) (-((hermitianQuad H).restrict X)) :=
    ⟨{ toLinearEquiv := e
       map_app' := fun v => by
         change -hermitianQuad H (star v.val) = hermitianQuad H v.val
         rw [hq, neg_neg] }⟩
  exact hiso.sigPos_eq

private lemma signedMultiplicity_neg (H T : Matrix d d ℂ) (hH : H.map star = -H)
    (hT : T.map star = -T) (s : ℝ) : signedMultiplicity H T (-s) = -signedMultiplicity H T s := by
  have h₁ := positive_eq_negative_of_conjugate H T hH hT s
  have h₂ := positive_eq_negative_of_conjugate H T hH hT (-s)
  change sigPos ((hermitianQuad H).restrict ((spectralSpace T ((-(-s) : ℝ) : ℂ)).restrictScalars ℝ)) = _ at h₂
  rw [neg_neg] at h₂
  dsimp only [signedMultiplicity]
  rw [h₁, ← h₂]
  ring

private lemma sum_signedMultiplicity_zero (H T : Matrix d d ℂ) (hH : H.map star = -H)
    (hT : T.map star = -T) : ∑ s ∈ realRoots T, signedMultiplicity H T s = 0 := by
  have hperm : (∑ s ∈ realRoots T, signedMultiplicity H T (-s)) =
      ∑ s ∈ realRoots T, signedMultiplicity H T s := by
    exact Finset.sum_bij' (fun s _ => -s) (fun s _ => -s)
      (fun s hs => (realRoots_neg_mem_iff T hT s).mpr hs)
      (fun s hs => (realRoots_neg_mem_iff T hT s).mpr hs)
      (fun s _ => neg_neg s) (fun s _ => neg_neg s) (fun _ _ => rfl)
  simp only [signedMultiplicity_neg H T hH hT, Finset.sum_neg_distrib] at hperm
  omega

end Symmetry
end P2M75ab

namespace QAlgorithms.Papers.Independent.Gap50repair.P01

open P2M75ab Set Matrix QuadraticMap QuadraticForm
open QAlgorithms.Papers.Independent.Dependency50.P10 (complexify)
open QAlgorithms.Papers.Independent.Frontier30.P02 (IsSymplectic)
open scoped Matrix.Norms.Frobenius ComplexConjugate Topology BigOperators

private lemma kreinMatrix_unit (n : ℕ) : IsUnit (kreinMatrix n).det :=
  Matrix.isUnit_det_of_right_inverse (kreinMatrix_sq n)

private lemma star_kreinMatrix (n : ℕ) : (kreinMatrix n).map star = -kreinMatrix n := by
  ext i j
  simp [kreinMatrix, complexify]

private lemma star_cayley {n : ℕ} (A : GroupedRealMatrix n) :
    (cayley A).map star = -cayley A := by
  ext i j
  simp [cayley, complexify]

private lemma generalizedSpace_eq_spectralSpace {n : ℕ} (A : GroupedRealMatrix n) (z : ℂ) :
    generalizedSpace A z = spectralSpace (complexify A) z := by
  rw [spectralSpace, Module.End.maxGenEigenspace_eq_genEigenspace_finrank,
    Module.End.genEigenspace_nat]
  have hdim : Module.finrank ℂ (Coord n → ℂ) = 2 * n := by simp [Fintype.card_sum, two_mul]
  rw [hdim]
  rfl

private lemma eigenvalues_iff_genSpace {n : ℕ} (A : GroupedRealMatrix n) (z : ℂ) :
    z ∈ eigenvalues A ↔ generalizedSpace A z ≠ ⊥ := by
  rw [generalizedSpace_eq_spectralSpace]
  let F : Module.End ℂ (Coord n → ℂ) := Matrix.toLin' (complexify A)
  have hroot : z ∈ eigenvalues A ↔ F.HasEigenvalue z := by
    rw [eigenvalues, Multiset.mem_toFinset, Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero,
      Module.End.hasEigenvalue_iff_isRoot_charpoly, show F = toLin' (complexify A) from rfl,
      Matrix.charpoly_toLin']
  rw [hroot]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨v, hv⟩ := h.exists_hasEigenvector
    rw [Module.End.hasEigenvector_iff] at hv
    intro he
    have hmem := Module.End.eigenspace_le_maxGenEigenspace hv.1
    change v ∈ spectralSpace (complexify A) z at hmem
    rw [he, Submodule.mem_bot] at hmem
    exact hv.2 hmem
  · by_contra hn
    rw [Module.End.hasEigenvalue_iff, not_ne_iff] at hn
    apply h
    apply (Submodule.eq_bot_iff _).mpr
    intro v hv
    obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace F z v).mp hv
    have hinj : Function.Injective (F - z • (1 : Module.End ℂ (Coord n → ℂ))) :=
      LinearMap.ker_eq_bot.mp (by simpa [Module.End.eigenspace_def] using hn)
    have he := hk.trans (LinearMap.map_zero ((F - z • 1) ^ k)).symm
    rw [Module.End.pow_apply, Module.End.pow_apply] at he
    exact (hinj.iterate k) he

private lemma realRoots_iff_genSpace {d : Type*} [Fintype d] [DecidableEq d]
    (T : Matrix d d ℂ) (s : ℝ) : s ∈ realRoots T ↔ spectralSpace T (s : ℂ) ≠ ⊥ := by
  constructor
  · intro h he
    obtain ⟨v, hv⟩ := (mem_realRoots_iff T s |>.mp h).exists_hasEigenvector
    rw [Module.End.hasEigenvector_iff] at hv
    have hmem := Module.End.eigenspace_le_maxGenEigenspace hv.1
    change v ∈ spectralSpace T (s : ℂ) at hmem
    rw [he, Submodule.mem_bot] at hmem
    exact hv.2 hmem
  · contrapose!
    exact unit_of_not_mem_realRoots T

private lemma circleSpectrum_map_roots {n : ℕ} (A : GroupedRealMatrix n) (hdet : (A - 1).det ≠ 0)
    (s : ℝ) (hz : circleUncayley s ≠ -1) :
    s ∈ realRoots (cayley A) ↔ circleUncayley s ∈ circleSpectrum A := by
  have hG : spectralSpace (cayley A) (s : ℂ) = generalizedSpace A (circleUncayley s) := by
    have h := cayley_genEigenspace A hdet (circleUncayley s) (circleUncayley_ne_one s)
    change spectralSpace (cayley A) (circleCayley (circleUncayley s)) = _ at h
    rw [circleCayley_circleUncayley] at h
    exact h
  rw [realRoots_iff_genSpace, hG, ← eigenvalues_iff_genSpace]
  simp [circleSpectrum, circleUncayley_unit, circleUncayley_ne_one, hz]

private lemma centeredArg_neg_one : centeredArg (-1 : ℂ) = 0 := by simp [centeredArg]

private lemma sigPos_eq_kreinPositive {n : ℕ} (A : GroupedRealMatrix n) (z : ℂ) :
    sigPos ((hermitianQuad (kreinMatrix n)).restrict ((generalizedSpace A z).restrictScalars ℝ)) =
      kreinPositive A z := by
  classical
  rw [sigPos_congr_restrict]
  have hdim : Module.finrank ℝ (Coord n → ℂ) = 4 * n := by
    rw [← Module.finrank_mul_finrank ℝ ℂ, Complex.finrank_real_complex]
    simp [Fintype.card_sum]
    omega
  rw [hdim]
  unfold kreinPositive
  have hq (v : Coord n → ℂ) : hermitianQuad (kreinMatrix n) v =
      (omegaC v (fun i => star (v i))).im := (kreinPairing_eq_re v v).symm
  let W := (generalizedSpace A z).restrictScalars ℝ
  have heq := congrArg (fun q : (Coord n → ℂ) → ℝ =>
    ((Finset.range (4 * n + 1)).filter (fun d => ∃ U : Submodule ℝ (Coord n → ℂ),
        U ≤ W ∧ Module.finrank ℝ U = d ∧ ∀ u ∈ U, u ≠ 0 → 0 < q u)).sup id) (funext hq)
  exact heq

private lemma cayley_space_eq {n : ℕ} (A : GroupedRealMatrix n) (hdet : (A - 1).det ≠ 0) (s : ℝ) :
    spectralSpace (cayley A) (s : ℂ) = generalizedSpace A (circleUncayley s) := by
  have h := cayley_genEigenspace A hdet (circleUncayley s) (circleUncayley_ne_one s)
  change spectralSpace (cayley A) (circleCayley (circleUncayley s)) = _ at h
  rwa [circleCayley_circleUncayley] at h

private lemma signedMultiplier_eq {n : ℕ} (A : GroupedRealMatrix n)
    (hdet : (A - 1).det ≠ 0) (s : ℝ) :
    signedMultiplicity (kreinMatrix n) (cayley A) s =
      (kreinPositive A (circleUncayley s) : ℤ) - kreinPositive A (circleUncayley (-s)) := by
  have hs := positive_eq_negative_of_conjugate (kreinMatrix n) (cayley A)
    (star_kreinMatrix n) (star_cayley A) s
  dsimp only [signedMultiplicity]
  rw [← hs, cayley_space_eq A hdet s, cayley_space_eq A hdet (-s),
    sigPos_eq_kreinPositive, sigPos_eq_kreinPositive]

private lemma kreinPositive_even {n : ℕ} (A : GroupedRealMatrix n) (z : ℂ) :
    Even (kreinPositive A z) := by
  rw [← sigPos_eq_kreinPositive]
  exact sigPos_hermitian_restrict_even (kreinMatrix_conjTranspose n) _

private lemma spectralPhase_eq_sum {n : ℕ} (A : GroupedRealMatrix n)
    (hdet : (A - 1).det ≠ 0) :
    spectralPhase A = - (∑ s ∈ realRoots (cayley A),
      (kreinPositive A (circleUncayley s) : ℝ) * Real.arctan s) / Real.pi := by
  classical
  let roots := realRoots (cayley A)
  let F (s : ℝ) := (kreinPositive A (circleUncayley s) : ℝ) * Real.arctan s
  have hsum : spectralPhase A = ∑ s ∈ roots, -F s / Real.pi := by
    let U := roots.filter (fun s => circleUncayley s ≠ -1)
    have hfilter : (∑ s ∈ U, -F s / Real.pi) = ∑ s ∈ roots, -F s / Real.pi := by
      apply Finset.sum_filter_of_ne
      intro s hs hn
      by_contra h
      have hh : circleUncayley s = -1 := h
      have ha := centeredArg_circleUncayley s
      rw [hh, centeredArg_neg_one] at ha
      have hz : Real.arctan s = 0 := by linarith
      exact hn (by simp [F, hz])
    rw [← hfilter, spectralPhase]
    refine Finset.sum_bij' (fun z _ => (circleCayley z).re) (fun s _ => circleUncayley s)
      ?_ ?_ ?_ ?_ ?_
    · intro z hz
      obtain ⟨_, hunit, hne, hneg⟩ := Finset.mem_filter.mp hz
      have he := circleUncayley_circleCayley hunit hne
      have hneg' : circleUncayley (circleCayley z).re ≠ -1 := by rw [he]; exact hneg
      exact Finset.mem_filter.mpr ⟨(circleSpectrum_map_roots A hdet _ hneg').mpr (by rw [he]; exact hz), hneg'⟩
    · intro s hs
      obtain ⟨hr, hn⟩ := Finset.mem_filter.mp hs
      exact (circleSpectrum_map_roots A hdet s hn).mp hr
    · intro z hz
      obtain ⟨_, hunit, hne, _⟩ := Finset.mem_filter.mp hz
      exact circleUncayley_circleCayley hunit hne
    · intro s _
      rw [circleCayley_circleUncayley, Complex.ofReal_re]
    · intro z hz
      obtain ⟨_, hunit, hne, _⟩ := Finset.mem_filter.mp hz
      have he := circleUncayley_circleCayley hunit hne
      have ha := centeredArg_circleUncayley (circleCayley z).re
      rw [he] at ha
      change (kreinPositive A z / 2 : ℕ) * centeredArg z / Real.pi = -F (circleCayley z).re / Real.pi
      have hcast : 2 * (↑(kreinPositive A z / 2) : ℝ) = (kreinPositive A z : ℝ) := by
        obtain ⟨k, hk⟩ := kreinPositive_even A z
        exact_mod_cast (show 2 * (kreinPositive A z / 2) = kreinPositive A z by omega)
      dsimp only [F]
      rw [he, ha]
      congr 1
      rw [← hcast]
      ring
  rw [hsum, ← Finset.sum_div, Finset.sum_neg_distrib]

private lemma integratedIndex_cayley_eq {n : ℕ} (A : GroupedRealMatrix n)
    (hA : IsSymplectic A) (hdet : (A - 1).det ≠ 0) :
    integratedIndex (kreinMatrix n) (cayley A) = (sigNeg (hermitianQuad (kreinMatrix n)) : ℝ) * Real.pi +
      2 * ∑ s ∈ realRoots (cayley A), (kreinPositive A (circleUncayley s) : ℝ) * Real.arctan s := by
  let H := kreinMatrix n
  let T := cayley A
  have hH : H.IsHermitian := kreinMatrix_conjTranspose n
  have hT : Tᴴ * H = H * T := cayley_selfAdjoint A hA hdet
  have hre : (∑ s ∈ realRoots T, (signedMultiplicity H T s : ℝ)) = 0 := by
    exact_mod_cast sum_signedMultiplicity_zero H T (star_kreinMatrix n) (star_cayley A)
  change integratedIndex H T = _
  rw [integratedIndex_eq hH (kreinMatrix_unit n) hT]
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul _ _ (Real.pi / 2), hre,
    zero_mul, add_zero]
  congr 1
  have hswap : (∑ s ∈ realRoots T, (kreinPositive A (circleUncayley (-s)) : ℝ) * Real.arctan s) =
      ∑ s ∈ realRoots T, -((kreinPositive A (circleUncayley s) : ℝ) * Real.arctan s) := by
    exact Finset.sum_bij' (fun s _ => -s) (fun s _ => -s)
      (fun s hs => (realRoots_neg_mem_iff T (star_cayley A) s).mpr hs)
      (fun s hs => (realRoots_neg_mem_iff T (star_cayley A) s).mpr hs)
      (fun s _ => neg_neg s) (fun s _ => neg_neg s)
      (fun s _ => by rw [Real.arctan_neg, mul_neg, neg_neg])
  simp only [H, T, signedMultiplier_eq A hdet, Int.cast_sub, Int.cast_natCast, sub_mul, Finset.sum_sub_distrib,
    hswap, Finset.sum_neg_distrib, sub_neg_eq_add, two_mul]

private lemma spectralPhase_continuousOn (n : ℕ) :
    ContinuousOn (spectralPhase (n := n)) (nonfixedSymplectic n) := by
  have hc : ContinuousOn (fun A : GroupedRealMatrix n => cayley A) (nonfixedSymplectic n) :=
    fun A hA => (continuousAt_cayley hA.2).continuousWithinAt
  have hm : MapsTo (cayley (n := n)) (nonfixedSymplectic n) (selfAdjointSet (kreinMatrix n)) :=
    fun A hA => cayley_selfAdjoint A hA.1 hA.2
  have h := (continuousOn_integratedIndex (kreinMatrix_conjTranspose n) (kreinMatrix_unit n)).comp hc hm
  have hbase : ContinuousOn (fun _ : GroupedRealMatrix n =>
      (sigNeg (hermitianQuad (kreinMatrix n)) : ℝ) * Real.pi) (nonfixedSymplectic n) := continuousOn_const
  have h' := (h.sub hbase).neg.div_const (2 * Real.pi)
  refine h'.congr ?_
  intro A hA
  have heq := integratedIndex_cayley_eq A hA.1 hA.2
  change spectralPhase A = -(integratedIndex (kreinMatrix n) (cayley A) -
    (sigNeg (hermitianQuad (kreinMatrix n)) : ℝ) * Real.pi) / (2 * Real.pi)
  rw [heq, spectralPhase_eq_sum A hA.2]
  field_simp [Real.pi_ne_zero]
  ring

end QAlgorithms.Papers.Independent.Gap50repair.P01

open QAlgorithms.Papers.Independent.Gap50repair.P01
open scoped Matrix.Norms.Frobenius

/-- The degree computed from a symplectic extension is independent of the extension. -/
theorem solution {n : ℕ} (_hn : 1 ≤ n)
    (p e₁ e₂ : ℝ → GroupedRealMatrix n) (_hp : IsAdmissible p 1)
    (he₁ : IsExtension p e₁) (he₂ : IsExtension p e₂) :
    winding (fun t => spectralRotation (e₁ t) ^ 2) 2 =
      winding (fun t => spectralRotation (e₂ t) ^ 2) 2 := by
  exact extension_degree_independence_of_phase spectralPhase (spectralPhase_continuousOn n)
    (fun A _ => spectralRotation_sq_eq_turn_phase A) (spectralPhase_wPlus n)
    (spectralPhase_wMinus n) p e₁ e₂ he₁ he₂
