-- Prove2me | solution 1 for CSOffTheGrid.atomicNorm_eq_sdp
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T19:37:14.190444+00:00
-- url     : https://prove2.me/submissions/f4251620-5eb0-4308-87dd-18cc3b151020

import Mathlib
import Definitions.hex_aa.hex_5a.Def_CSOffTheGrid_Basic

open MeasureTheory
open scoped ENNReal ComplexOrder

namespace CSOffTheGrid

theorem _root_.solution (J : Finset ℤ)
    (hJ : (∃ n : ℕ, 0 < n ∧ J = stdJ n) ∨ (∃ M : ℕ, 0 < M ∧ J = symJ M)) (x : J → ℂ) :
    atomicNorm J x = sdpValue J x := by
  classical
  have htrace (u : ℤ → ℂ) :
      (Matrix.trace (toep J u)).re = J.card * (u 0).re := by
    simp [Matrix.trace, Matrix.diag, toep]
  have hentry (f φ : ℝ) (j : J) : ‖atom J f φ j‖ = 1 :=
    Complex.norm_exp_I_mul_ofReal _
  have hcost (r : ℕ) (c f φ : Fin r → ℝ) (hc : ∀ k, 0 ≤ c k)
      (hx : x = ∑ k, (c k : ℂ) • atom J (f k) (φ k)) (j : J) :
      ‖x j‖ ≤ ∑ k, c k := by
    rw [hx, Finset.sum_apply]
    calc
      _ ≤ _ := norm_sum_le _ _
      _ = _ := by simp [Pi.smul_apply, norm_smul, hentry, Real.norm_eq_abs, abs_of_nonneg, hc]
  have hfeas (r : ℕ) (c f φ : Fin r → ℝ) (hc : ∀ k, 0 ≤ c k)
      (hx : x = ∑ k, (c k : ℂ) • atom J (f k) (φ k)) :
      ∃ u : ℤ → ℂ, (sdpBlock J u x (∑ k, c k)).PosSemidef ∧
        u 0 = ((∑ k, c k : ℝ) : ℂ) := by
    let w (k : Fin r) (l : ℤ) : ℂ :=
      Complex.exp (Complex.I * ((2 * Real.pi * f k * (l : ℝ) : ℝ) : ℂ))
    let u (l : ℤ) := ∑ k, (c k : ℂ) * w k l
    let v (k : Fin r) : J ⊕ Unit → ℂ := Sum.elim (atom J (f k) (φ k)) (fun _ => 1)
    have hd (k : Fin r) (a b : J) :
        atom J (f k) (φ k) a * star (atom J (f k) (φ k) b) =
          w k ((a : ℤ) - b) := by
      simp only [atom, w, Complex.star_def, ← Complex.exp_conj, map_mul,
        Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hn (k : Fin r) (a b : J) :
        star (w k ((b : ℤ) - a)) = w k ((a : ℤ) - b) := by
      simp only [w, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I,
        Complex.conj_ofReal]
      congr 1
      push_cast
      ring
    have ht (a b : J) : toep J u a b = ∑ k, (c k : ℂ) *
        (atom J (f k) (φ k) a * star (atom J (f k) (φ k) b)) := by
      simp only [toep, hd, u]
      split_ifs
      · rfl
      · simp [star_sum, star_mul', hn]
    have heq : sdpBlock J u x (∑ k, c k) =
        ∑ k, (c k : ℂ) • Matrix.vecMulVec (v k) (star (v k)) := by
      ext i j
      cases i with
      | inl a =>
        cases j with
        | inl b => simpa [sdpBlock, Matrix.sum_apply, Matrix.vecMulVec, v] using ht a b
        | inr b => simp [sdpBlock, hx, Matrix.sum_apply, Matrix.vecMulVec, v, Finset.sum_apply]
      | inr a =>
        cases j with
        | inl b => simp [sdpBlock, hx, Matrix.sum_apply, Matrix.vecMulVec, v, Finset.sum_apply, star_sum, star_mul']
        | inr b => simp [sdpBlock, Matrix.sum_apply, Matrix.vecMulVec, v]
    refine ⟨u, heq ▸ ?_, by simp [u, w]⟩
    apply Matrix.posSemidef_sum
    intro k _
    exact (Matrix.posSemidef_vecMulVec_self_star _).smul (show 0 ≤ (c k : ℂ) by exact_mod_cast hc k)
  have hcard : 0 < (J.card : ℝ) := by
    have hmem : (0 : ℤ) ∈ J := by
      rcases hJ with ⟨n, hn, rfl⟩ | ⟨M, hM, rfl⟩
      · simp [stdJ, hn]
      · simp [symJ]
    exact_mod_cast Finset.card_pos.mpr ⟨0, hmem⟩
  have hnonneg (u : ℤ → ℂ) (t : ℝ) (h : (sdpBlock J u x t).PosSemidef) :
      0 ≤ 1 / (2 * (J.card : ℝ)) * (Matrix.trace (toep J u)).re + t / 2 := by
    have ht : 0 ≤ (t : ℂ) := h.diag_nonneg (i := Sum.inr ())
    have hP : (toep J u).PosSemidef := h.submatrix Sum.inl
    have htr := (Complex.nonneg_iff.mp hP.trace_nonneg).1
    have ht' : 0 ≤ t := by exact_mod_cast ht
    positivity
  have hupper (r : ℕ) (c f φ : Fin r → ℝ) (hc : ∀ k, 0 ≤ c k)
      (hx : x = ∑ k, (c k : ℂ) • atom J (f k) (φ k)) :
      sdpValue J x ≤ ∑ k, c k := by
    obtain ⟨u, hP, hu⟩ := hfeas r c f φ hc hx
    apply csInf_le
    · refine ⟨0, ?_⟩
      rintro _ ⟨v, t, hv, rfl⟩
      exact hnonneg v t hv
    · refine ⟨u, ∑ k, c k, hP, ?_⟩
      rw [htrace, hu, Complex.ofReal_re]
      field_simp
      <;> ring
  have hforward (hrep : ∃ (r : ℕ) (c f φ : Fin r → ℝ), (∀ k, 0 ≤ c k) ∧
      (∀ k, f k ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ k, φ k ∈ Set.Ico (0 : ℝ) (2 * Real.pi)) ∧
      x = ∑ k, (c k : ℂ) • atom J (f k) (φ k)) : sdpValue J x ≤ atomicNorm J x := by
    obtain ⟨r, c, f, φ, hc, hf, hφ, hx⟩ := hrep
    apply le_csInf
    · exact ⟨_, r, c, f, φ, hc, hf, hφ, hx, rfl⟩
    · rintro _ ⟨r', c', f', φ', hc', _, _, hx', rfl⟩
      exact hupper r' c' f' φ' hc' hx'
  have hrange (u : ℤ → ℂ) (t : ℝ) (h : (sdpBlock J u x t).PosSemidef) :
      x ∈ LinearMap.range (toep J u).mulVecLin := by
    have hgram : ∃ B : Matrix (J ⊕ Unit) (J ⊕ Unit) ℂ, sdpBlock J u x t = star B * B :=
      open scoped MatrixOrder Matrix.Norms.L2Operator in by
        letI : PartialOrder (Matrix (J ⊕ Unit) (J ⊕ Unit) ℂ) := Matrix.instPartialOrder
        letI : StarOrderedRing (Matrix (J ⊕ Unit) (J ⊕ Unit) ℂ) := Matrix.instStarOrderedRing
        letI : NonnegSpectrumClass ℝ (Matrix (J ⊕ Unit) (J ⊕ Unit) ℂ) := Matrix.instNonnegSpectrumClass
        exact CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg
    obtain ⟨B, hB⟩ := hgram
    let V := B.submatrix id (Sum.inl : J → J ⊕ Unit)
    have hV : toep J u = V.conjTranspose * V := by
      ext i j
      exact congrArg (fun A : Matrix (J ⊕ Unit) (J ⊕ Unit) ℂ => A (.inl i) (.inl j)) hB
    have hX : x = V.conjTranspose.mulVec (B.col (.inr ())) := by
      funext i
      exact congrArg (fun A : Matrix (J ⊕ Unit) (J ⊕ Unit) ℂ => A (.inl i) (.inr ())) hB
    have heq : LinearMap.range (V.conjTranspose * V).mulVecLin =
        LinearMap.range V.conjTranspose.mulVecLin := by
      apply Submodule.eq_of_le_of_finrank_eq
      · rw [Matrix.mulVecLin_mul]
        exact LinearMap.range_comp_le_range _ _
      · change (V.conjTranspose * V).rank = V.conjTranspose.rank
        rw [Matrix.rank_conjTranspose_mul_self, Matrix.rank_conjTranspose]
    rw [hV, heq]
    exact ⟨_, hX.symm⟩
  have hpolar (z : ℂ) : ∃ φ ∈ Set.Ico (0 : ℝ) (2 * Real.pi),
      (‖z‖ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) = z := by
    have hp := Real.pi_pos
    have harg := Complex.arg_le_pi z
    have hnarg := Complex.neg_pi_lt_arg z
    by_cases ha : 0 ≤ z.arg
    · exact ⟨z.arg, ⟨ha, by linarith⟩, by
        rw [mul_comm Complex.I]; exact Complex.norm_mul_exp_arg_mul_I z⟩
    · refine ⟨z.arg + 2 * Real.pi, ⟨by linarith, by linarith⟩, ?_⟩
      push_cast
      rw [mul_add, Complex.exp_add, mul_comm Complex.I (2 * _),
        Complex.exp_two_pi_mul_I, mul_one, mul_comm Complex.I]
      exact Complex.norm_mul_exp_arg_mul_I z
  have hnonempty : ∃ (u : ℤ → ℂ) (t : ℝ), (sdpBlock J u x t).PosSemidef := by
    let u (l : ℤ) : ℂ := if l = 0 then 1 else 0
    let B : Matrix J (J ⊕ Unit) ℂ := fun i j => Sum.elim
      (fun a : J => if i = a then 1 else 0) (fun _ => x i) j
    have hi : toep J u = 1 := by
      ext i j
      by_cases h : i = j
      · subst j; simp [toep, u, Matrix.one_apply]
      · have h' : (i : ℤ) ≠ j := fun he => h (Subtype.ext he)
        simp [toep, u, Matrix.one_apply, h, sub_ne_zero.mpr h', sub_ne_zero.mpr h'.symm]
    refine ⟨u, ∑ i, Complex.normSq (x i), ?_⟩
    have he : sdpBlock J u x (∑ i, Complex.normSq (x i)) = B.conjTranspose * B := by
      ext i j
      cases i <;> cases j <;> rw [Matrix.mul_apply] <;>
        simp only [Matrix.conjTranspose_apply] <;>
        simp [sdpBlock, hi, B, Matrix.conjTranspose_apply, Matrix.one_apply,
          Complex.normSq_eq_conj_mul_self, Complex.star_def, apply_ite] <;> split_ifs <;> grind
    rw [he]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  have decomp (u : ℤ → ℂ) (hP : (toep J u).PosSemidef) :
      ∃ f d : Fin (toep J u).rank → ℝ, (∀ k, f k ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ k, 0 < d k) ∧
        toep J u = ∑ k, (d k : ℂ) • Matrix.vecMulVec (atom J (f k) 0) (star (atom J (f k) 0)) := by
    classical
    by_cases hr : (toep J u).rank = 0
    · have hZ : toep J u = 0 := by
          rw [Matrix.rank_eq_finrank_span_cols, Submodule.finrank_eq_zero] at hr
          ext i j
          have hj : (toep J u).col j ∈ Submodule.span ℂ (Set.range (toep J u).col) := Submodule.subset_span (Set.mem_range_self j :
            (toep J u).col j ∈ Set.range (toep J u).col)
          rw [hr, Submodule.mem_bot] at hj
          exact congrFun hj i
      haveI : IsEmpty (Fin (toep J u).rank) := by rw [hr]; infer_instance
      exact ⟨0, 0, isEmptyElim, isEmptyElim, by simpa using hZ⟩
    have hshift (a b a' b' : J) (h : (a : ℤ) - b = (a' : ℤ) - b') :
        toep J u a b = toep J u a' b' := by
      unfold toep
      have ho : ((b : ℤ) ≤ a) ↔ ((b' : ℤ) ≤ a') := by omega
      have hn : (b : ℤ) - a = (b' : ℤ) - a' := by omega
      simp only [ho, h, hn]
    by_cases hcard : J.card = 1
    · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard
      subst J
      let j : ↥({a} : Finset ℤ) := ⟨a, by simp⟩
      have hu : 0 ≤ u 0 := by
        simpa [toep] using hP.diag_nonneg (i := j)
      have hu' := Complex.nonneg_iff.mp hu
      have hne : u 0 ≠ 0 := by
        intro hz
        have hzero : toep {a} u = 0 := by
          ext i k
          have hik : i = k := Subsingleton.elim _ _
          subst k
          simp [toep, hz]
        exact hr (by simp [hzero])
      have hpos : 0 < (u 0).re := by
        refine lt_of_le_of_ne hu'.1 ?_
        intro h
        apply hne
        exact Complex.ext h.symm hu'.2.symm
      have hone : (toep {a} u).rank = 1 := by
        have hle := (toep {a} u).rank_le_card_width
        simp at hle
        omega
      refine ⟨0, fun _ => (u 0).re, fun _ => ⟨le_rfl, zero_le_one⟩, fun _ => hpos, ?_⟩
      ext i k
      have hik : i = k := Subsingleton.elim _ _
      subst k
      simp [toep, Matrix.sum_apply, Matrix.vecMulVec, atom, hone,
        ← Complex.eq_re_of_ofReal_le (r := 0) (by simpa using hu : ((0 : ℝ) : ℂ) ≤ u 0)]
    obtain ⟨B, hB⟩ : ∃ B : Matrix J J ℂ, toep J u = star B * B :=
      open scoped MatrixOrder Matrix.Norms.L2Operator in by
        letI : PartialOrder (Matrix J J ℂ) := Matrix.instPartialOrder
        letI : StarOrderedRing (Matrix J J ℂ) := Matrix.instStarOrderedRing
        letI : NonnegSpectrumClass ℝ (Matrix J J ℂ) := Matrix.instNonnegSpectrumClass
        exact CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hP.nonneg
    let v₀ (j : J) : EuclideanSpace ℂ J := WithLp.toLp 2 (B.col j)
    let V := Submodule.span ℂ (Set.range v₀)
    let v (j : J) : V := ⟨v₀ j, Submodule.subset_span (Set.mem_range_self j)⟩
    have hspan : Submodule.span ℂ (Set.range v) = ⊤ :=
      (Submodule.span_range_subtype_eq_top_iff V _).mpr rfl
    have hdim : Module.finrank ℂ V = (toep J u).rank := by
      let e := (WithLp.linearEquiv 2 ℂ (J → ℂ)).symm
      have he : V = (Submodule.span ℂ (Set.range B.col)).map e.toLinearMap := by
        rw [Submodule.map_span, ← Set.range_comp]
        rfl
      rw [he, e.finrank_map_eq, hB]
      change _ = (B.conjTranspose * B).rank
      rw [Matrix.rank_conjTranspose_mul_self, Matrix.rank_eq_finrank_span_cols]
    have hv (i j : J) : inner ℂ (v i) (v j) = toep J u i j := by
      rw [hB]
      exact inner_matrix_col_col B B i j
    let K := {j : J // (j : ℤ) + 1 ∈ J}
    let succIndex (i : K) : J := ⟨(i.val : ℤ) + 1, i.property⟩
    have hg : Matrix.gram ℂ (fun i : K => v (succIndex i)) =
        Matrix.gram ℂ (fun i : K => v i.val) := by
      ext i j
      simp only [Matrix.gram_apply, hv]
      apply hshift
      dsimp [succIndex]
      omega
    have extendGram {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
        [FiniteDimensional ℂ V] {K : Type} [Fintype K] (p q : K → V)
        (hg : Matrix.gram ℂ q = Matrix.gram ℂ p) :
        ∃ U : V →ₗᵢ[ℂ] V, ∀ i, U (p i) = q i := by
      let synth (w : K → V) : (K → ℂ) →ₗ[ℂ] V :=
        { toFun := fun c => ∑ i, c i • w i
          map_add' := by intro x y; simp [add_smul, Finset.sum_add_distrib]
          map_smul' := by intro c x; simp [Finset.smul_sum, smul_smul] }
      let A := synth (fun i => p i)
      let C := synth (fun i => q i)
      have hip (x y : K → ℂ) : inner ℂ (C x) (C y) = inner ℂ (A x) (A y) := by
        change inner ℂ (∑ i, x i • q i) (∑ i, y i • q i) =
          inner ℂ (∑ i, x i • p i) (∑ i, y i • p i)
        rw [← Matrix.star_dotProduct_gram_mulVec, ← Matrix.star_dotProduct_gram_mulVec, hg]
      obtain ⟨g, hsec⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
      have hAg (x : LinearMap.range A) : A (g x) = x.val :=
        congrArg Subtype.val (LinearMap.congr_fun hsec x)
      let L : LinearMap.range A →ₗᵢ[ℂ] V := LinearMap.isometryOfInner (𝕜 := ℂ) (E := LinearMap.range A) (E' := V) (C.comp g) (fun x y => by
        change inner ℂ (C (g x)) (C (g y)) = inner ℂ x.val y.val
        rw [hip, hAg, hAg])
      have hker (x : K → ℂ) (hx : A x = 0) : C x = 0 := by
        apply (inner_self_eq_zero (𝕜 := ℂ)).mp
        rw [hip, hx, inner_zero_left]
      have hU (x : K → ℂ) : L.extend (A x) = C x := by
        refine (L.extend_apply (A.rangeRestrict x)).trans ?_
        change C (g (A.rangeRestrict x)) = C x
        apply sub_eq_zero.mp
        rw [← map_sub]
        apply hker
        rw [map_sub, hAg]
        exact sub_self _
      refine ⟨L.extend, fun i => ?_⟩
      simpa [A, C, synth, Pi.single_apply] using hU (Pi.single i 1)
    obtain ⟨U, hsucc⟩ := extendGram (fun i : K => v i.val) (fun i => v (succIndex i)) hg
    have spectralSpan {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
        [FiniteDimensional ℂ V] (U : V →ₗᵢ[ℂ] V) :
        (⨆ z : ℂ, Module.End.eigenspace U.toLinearMap z) = ⊤ := by
      let T := U.toLinearMap
      let S := ⨆ z : ℂ, Module.End.eigenspace T z
      have hinv {x : V} (hx : x ∈ S.orthogonal) : T x ∈ S.orthogonal := by
        change x ∈ (⨆ z : ℂ, Module.End.eigenspace T z).orthogonal at hx
        change T x ∈ (⨆ z : ℂ, Module.End.eigenspace T z).orthogonal
        rw [← Submodule.iInf_orthogonal] at hx ⊢
        apply (Submodule.mem_iInf _).mpr
        intro z y hy
        have he := Module.End.mem_eigenspace_iff.mp hy
        have hxy := ((Submodule.mem_iInf _).mp hx z : x ∈ (Module.End.eigenspace T z).orthogonal) y hy
        have ht := U.inner_map_map y x
        change inner ℂ (T y) (T x) = inner ℂ y x at ht
        rw [he, inner_smul_left, hxy] at ht
        rcases mul_eq_zero.mp ht with hz | hh
        · have hz' : z = 0 := by simpa using hz
          rw [hz', zero_smul] at he
          have hy0 : y = 0 := U.injective (he.trans U.map_zero.symm)
          simp [hy0]
        · exact hh
      have htop : S = ⊤ := by
        apply Submodule.orthogonal_eq_bot_iff.mp
        by_contra hn
        letI : Nontrivial S.orthogonal := Submodule.nontrivial_iff_ne_bot.mpr hn
        let R := T.restrict (p := S.orthogonal) (fun _ hx => hinv hx)
        obtain ⟨z, hz⟩ := Module.End.exists_eigenvalue R
        apply hz
        apply Module.End.eigenspace_restrict_eq_bot
        exact ((Submodule.isOrtho_orthogonal_right S).mono_left (le_iSup _ z)).disjoint
      exact htop
    have htop := spectralSpan U
    have diagonalize {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
        [FiniteDimensional ℂ E] (U : E →ₗᵢ[ℂ] E) {r : ℕ} (hr : Module.finrank ℂ E = r) :
        ∃ (b : OrthonormalBasis (Fin r) ℂ E) (z : Fin r → ℂ),
        (∀ k, ‖z k‖ = 1) ∧ ∀ k, U (b k) = z k • b k := by
      let T := U.toLinearMap
      let P (z : Module.End.Eigenvalues T) := Module.End.eigenspace T z
      have hunit (z : Module.End.Eigenvalues T) : ‖(z : ℂ)‖ = 1 := by
        obtain ⟨x, hx, hn⟩ := Module.End.HasEigenvalue.exists_hasEigenvector (f := T) (μ := (z : ℂ)) z.prop
        have he : U x = (z : ℂ) • x := Module.End.mem_eigenspace_iff.mp hx
        have h := U.norm_map x
        rw [he, norm_smul] at h
        exact (mul_right_cancel₀ (norm_ne_zero_iff.mpr hn)) (h.trans (one_mul _).symm)
      have hconj (z : Module.End.Eigenvalues T) : (starRingEnd ℂ) (z : ℂ) * (z : ℂ) = 1 := by
        rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hunit]
        norm_num
      have ho : OrthogonalFamily ℂ (fun z => P z) (fun z => (P z).subtypeₗᵢ) := by
        intro z w hzw x y
        change inner ℂ x.val y.val = 0
        have hx : U x.val = (z : ℂ) • x.val := Module.End.mem_eigenspace_iff.mp x.prop
        have hy : U y.val = (w : ℂ) • y.val := Module.End.mem_eigenspace_iff.mp y.prop
        have h := U.inner_map_map x.val y.val
        rw [hx, hy, inner_smul_right, inner_smul_left] at h
        have hdiff : ((w : ℂ) - z) * inner ℂ x.val y.val = 0 := by
          linear_combination (z : ℂ) * h - (w : ℂ) * inner ℂ x.val y.val * hconj z
        exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr (fun h => hzw (Subtype.ext h.symm)))
      have hi : DirectSum.IsInternal P := by
        apply ho.isInternal_iff.mpr
        have hs : (⨆ z : Module.End.Eigenvalues T, P z) = ⊤ := by
          change (⨆ z : {z : ℂ // Module.End.eigenspace T z ≠ ⊥}, Module.End.eigenspace T z.val) = ⊤
          rw [iSup_ne_bot_subtype]
          exact spectralSpan U
        rw [hs, Submodule.top_orthogonal_eq_bot]
      let idx := hi.subordinateOrthonormalBasisIndex hr
      refine ⟨hi.subordinateOrthonormalBasis hr ho, fun k => (idx k ho : ℂ),
        fun k => hunit _, fun k => ?_⟩
      exact Module.End.mem_eigenspace_iff.mp (hi.subordinateOrthonormalBasis_subordinate hr k ho)
    obtain ⟨b, z, hz, hb⟩ := diagonalize U hdim
    have hpolar (z : ℂ) : ∃ φ ∈ Set.Ico (0 : ℝ) (2 * Real.pi),
        (‖z‖ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) = z := by
      have hp := Real.pi_pos
      have harg := Complex.arg_le_pi z
      have hnarg := Complex.neg_pi_lt_arg z
      by_cases ha : 0 ≤ z.arg
      · exact ⟨z.arg, ⟨ha, by linarith⟩, by
          rw [mul_comm Complex.I]; exact Complex.norm_mul_exp_arg_mul_I z⟩
      · refine ⟨z.arg + 2 * Real.pi, ⟨by linarith, by linarith⟩, ?_⟩
        push_cast
        rw [mul_add, Complex.exp_add, mul_comm Complex.I (2 * _),
          Complex.exp_two_pi_mul_I, mul_one, mul_comm Complex.I]
        exact Complex.norm_mul_exp_arg_mul_I z
    have hfex k : ∃ f ∈ Set.Icc (0 : ℝ) 1,
        Complex.exp (Complex.I * ((2 * Real.pi * f : ℝ) : ℂ)) = star (z k) := by
      obtain ⟨φ, hφ, he⟩ := hpolar (star (z k))
      refine ⟨φ / (2 * Real.pi), ⟨div_nonneg hφ.1 Real.two_pi_pos.le,
        (div_le_one Real.two_pi_pos).mpr hφ.2.le⟩, ?_⟩
      rw [mul_div_cancel₀ _ Real.two_pi_pos.ne']
      simpa [hz] using he
    choose f hf hphase using hfex
    obtain ⟨a, t, hat, hinterval⟩ : ∃ a t : ℤ, a ≤ t ∧ J = Finset.Icc a t := by
      rcases hJ with ⟨n, hn, rfl⟩ | ⟨M, hM, rfl⟩
      · refine ⟨0, (n : ℤ) - 1, by omega, ?_⟩
        ext i
        simp only [stdJ, Finset.mem_Ico, Finset.mem_Icc]
        omega
      · exact ⟨-(2 * (M : ℤ)), 2 * (M : ℤ), by omega, rfl⟩
    let j₀ : J := ⟨a, by rw [hinterval]; exact Finset.mem_Icc.mpr ⟨le_rfl, hat⟩⟩
    let c k := inner ℂ (v j₀) (b k) / atom J (f k) 0 j₀
    have coord k (j : J) : inner ℂ (v j) (b k) = c k * atom J (f k) 0 j := by
      have step (i : K) : inner ℂ (v (succIndex i)) (b k) =
          star (z k) * inner ℂ (v i.val) (b k) := by
        have h := U.inner_map_map (v i.val) (b k)
        rw [hsucc i, hb, inner_smul_right] at h
        have hc : star (z k) * z k = 1 := by
          rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hz]
          norm_num
        rw [← h, ← mul_assoc, hc, one_mul]
      have astep (i : K) : atom J (f k) 0 (succIndex i) =
          star (z k) * atom J (f k) 0 i.val := by
        rw [← hphase k]
        simp only [atom, succIndex, add_zero, ← Complex.exp_add]
        congr 1
        push_cast
        ring
      have run (n : ℕ) (hn : a + n ∈ J) :
          inner ℂ (v ⟨a + n, hn⟩) (b k) = c k * atom J (f k) 0 ⟨a + n, hn⟩ := by
        induction n with
        | zero =>
          simpa [c, j₀, atom] using
            (div_mul_cancel₀ (inner ℂ (v j₀) (b k)) (Complex.exp_ne_zero _) :
              c k * atom J (f k) 0 j₀ = inner ℂ (v j₀) (b k)).symm
        | succ n ih =>
          have hp : a + n ∈ J := by
            rw [hinterval, Finset.mem_Icc] at hn ⊢
            omega
          let i : K := ⟨⟨a + n, hp⟩, by simpa [Nat.cast_succ, add_assoc] using hn⟩
          have hidx : succIndex i = ⟨a + (n + 1 : ℕ), hn⟩ := Subtype.ext (by simp [succIndex, i, add_assoc])
          rw [← hidx, step, astep]
          change star (z k) * inner ℂ (v ⟨a + n, hp⟩) (b k) = _
          rw [ih hp]
          ring
      have hmem (x : ℤ) : x ∈ J ↔ a ≤ x ∧ x ≤ t := by rw [hinterval, Finset.mem_Icc]
      have hj := (hmem j.val).mp j.prop
      have hd : a + ((j.val - a).toNat : ℤ) = j.val := by omega
      have hm : a + ((j.val - a).toNat : ℤ) ∈ J := hd.symm ▸ j.prop
      have hjEq : (⟨_, hm⟩ : J) = j := Subtype.ext hd
      simpa only [hjEq] using run (j.val - a).toNat hm
    have separates {E I : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
        (w : I → E) (hspan : Submodule.span ℂ (Set.range w) = ⊤)
        (x : E) (h : ∀ i, inner ℂ (w i) x = 0) : x = 0 := by
      let F := (innerSL ℂ x).toLinearMap
      have hh : Submodule.span ℂ (Set.range w) ≤ LinearMap.ker F := by
        apply Submodule.span_le.mpr
        rintro _ ⟨i, rfl⟩
        exact (inner_eq_zero_symm (𝕜 := ℂ)).mpr (h i)
      rw [hspan] at hh
      have he : inner ℂ x x = 0 := hh (show x ∈ (⊤ : Submodule ℂ E) from trivial)
      exact (inner_self_eq_zero (𝕜 := ℂ)).mp he
    have hc k : c k ≠ 0 := by
      intro hzero
      apply b.toBasis.ne_zero k
      apply separates v hspan (b k)
      intro i
      rw [coord, hzero, zero_mul]
    refine ⟨f, fun k => Complex.normSq (c k), hf, fun k => Complex.normSq_pos.mpr (hc k), ?_⟩
    ext i j
    rw [← hv, ← b.sum_inner_mul_inner]
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro k _
    rw [← inner_conj_symm (𝕜 := ℂ) (b k) (v j), coord, coord, map_mul, Complex.normSq_eq_conj_mul_self]
    change _ = _ * (_ * star _)
    simp only [Complex.star_def]
    ring

  have convertBlock (u : ℤ → ℂ) (t : ℝ) (hP : (sdpBlock J u x t).PosSemidef) :
      ∃ (r : ℕ) (c f φ : Fin r → ℝ), (∀ k, 0 ≤ c k) ∧
        (∀ k, f k ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ k, φ k ∈ Set.Ico (0 : ℝ) (2 * Real.pi)) ∧
        x = ∑ k, (c k : ℂ) • atom J (f k) (φ k) ∧
        ∑ k, c k ≤ 1 / (2 * (J.card : ℝ)) * (Matrix.trace (toep J u)).re + t / 2 := by
    obtain ⟨f, d, hf, hd, hdec⟩ := decomp u (hP.submatrix Sum.inl)
    let r := (toep J u).rank
    obtain ⟨y, hy⟩ := hrange u t hP
    let a (k : Fin r) := atom J (f k) 0
    let z (k : Fin r) := (d k : ℂ) * dotProduct (star (a k)) y
    choose φ hφ hz using fun k => hpolar (z k)
    have hx' : x = ∑ k, z k • a k := by
      change (toep J u).mulVec y = x at hy
      rw [← hy, hdec, Matrix.sum_mulVec]
      apply Finset.sum_congr rfl
      intro k _
      ext j
      simp [Matrix.mulVec, Matrix.vecMulVec, dotProduct, z, a, Finset.mul_sum, mul_assoc,
        mul_left_comm, mul_comm]
    refine ⟨r, fun k => ‖z k‖, f, φ, fun _ => norm_nonneg _, hf, hφ, ?_, ?_⟩
    · rw [hx']
      apply Finset.sum_congr rfl
      intro k _
      ext j
      simp only [a, atom, add_zero, Pi.smul_apply, smul_eq_mul, Complex.ofReal_add,
        mul_add, Complex.exp_add]
      conv_lhs => rw [← hz k]
      ring
    change (toep J u).mulVec y = x at hy
    let v : J ⊕ Unit → ℂ := Sum.elim y (fun _ => -1)
    have hmv : (sdpBlock J u x t).mulVec v =
        Sum.elim (0 : J → ℂ) (fun _ => dotProduct (star x) y - (t : ℂ)) := by
      rw [sdpBlock, Matrix.fromBlocks_mulVec]
      have hi : v ∘ Sum.inl = y := rfl
      have hj : v ∘ Sum.inr = fun _ => -1 := rfl
      rw [hi, hj, hy]
      funext j
      cases j <;> simp [Matrix.mulVec, dotProduct, sub_eq_add_neg]
    have hsv : star v = Sum.elim (star y) (fun _ => -1) := by
      funext j
      cases j <;> simp [v]
    have hp := hP.dotProduct_mulVec_nonneg v
    rw [hmv, hsv, sumElim_dotProduct_sumElim] at hp
    have hbound : (dotProduct (star x) y).re ≤ t := by
      have := (Complex.nonneg_iff.mp hp).1
      simpa [dotProduct, sub_eq_add_neg] using this
    let q (k : Fin r) := dotProduct (star (a k)) y
    have he : dotProduct (star x) y = ∑ k, ((d k * ‖q k‖ ^ 2 : ℝ) : ℂ) := by
      rw [hx', star_sum, sum_dotProduct]
      apply Finset.sum_congr rfl
      intro k _
      have he' : star (z k • a k) = star (z k) • star (a k) := by ext j; simp [mul_comm]
      rw [he', smul_dotProduct]
      change star ((d k : ℂ) * q k) * q k = _
      simp [star_mul', mul_assoc, Complex.sq_norm, Complex.normSq_eq_conj_mul_self, Complex.star_def]
    rw [he] at hbound
    simp only [Complex.re_sum, Complex.ofReal_re] at hbound
    have hdiag : (u 0).re = ∑ k, d k := by
      obtain ⟨j, hj⟩ := Finset.card_pos.mp (show 0 < J.card by exact_mod_cast hcard)
      let i : J := ⟨j, hj⟩
      have hi := congrArg (fun A : Matrix J J ℂ => A i i) hdec
      have hn (k : Fin r) : atom J (f k) 0 i * star (atom J (f k) 0 i) = 1 := by
        rw [Complex.star_def, Complex.mul_conj, ← Complex.sq_norm, hentry]
        norm_num
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
        Pi.star_apply, smul_eq_mul, hn, mul_one] at hi
      simpa [toep] using congrArg Complex.re hi
    have hs : ∑ k, ‖z k‖ ≤ ∑ k, (d k + d k * ‖q k‖ ^ 2) / 2 := by
      apply Finset.sum_le_sum
      intro k _
      simp only [z, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hd k)]
      change d k * ‖q k‖ ≤ _
      nlinarith [mul_nonneg (hd k).le (sq_nonneg (‖q k‖ - 1))]
    rw [← Finset.sum_div, Finset.sum_add_distrib] at hs
    rw [htrace, hdiag]
    field_simp
    nlinarith [mul_nonneg hcard.le (sub_nonneg.mpr hs), mul_nonneg hcard.le (sub_nonneg.mpr hbound)]
  obtain ⟨u, t, hp⟩ := hnonempty
  obtain ⟨r,c,f,φ,hc,hf,hφ,hx,_⟩ := convertBlock u t hp
  refine le_antisymm ?_ (hforward ⟨r,c,f,φ,hc,hf,hφ,hx⟩)
  apply le_csInf
  · exact ⟨_, u, t, hp, rfl⟩
  · rintro _ ⟨v,s,hv,rfl⟩
    obtain ⟨m,b,g,θ,hb,hg,hθ,he,hcost'⟩ := convertBlock v s hv
    apply le_trans _ hcost'
    apply csInf_le
    · refine ⟨0, ?_⟩
      rintro _ ⟨_,_,_,_,hh,_,_,_,rfl⟩
      exact Finset.sum_nonneg (fun i _ => hh i)
    · exact ⟨m,b,g,θ,hb,hg,hθ,he,rfl⟩

end CSOffTheGrid
