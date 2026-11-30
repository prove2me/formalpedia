-- Prove2me | solution 1 for CSOffTheGrid.caratheodory_toeplitz
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T19:19:02.409323+00:00
-- url     : https://prove2.me/submissions/bef7cb50-56b3-48e5-92ec-5ced8106e08f

import Mathlib
import Definitions.hex_aa.hex_5a.Def_CSOffTheGrid_Basic

open MeasureTheory
open scoped ENNReal ComplexOrder

namespace CSOffTheGrid

theorem _root_.solution (J : Finset ℤ)
    (hJ : (∃ n : ℕ, 0 < n ∧ J = stdJ n) ∨ (∃ M : ℕ, 0 < M ∧ J = symJ M)) (u : ℤ → ℂ) (hP : (toep J u).PosSemidef) :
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

end CSOffTheGrid
