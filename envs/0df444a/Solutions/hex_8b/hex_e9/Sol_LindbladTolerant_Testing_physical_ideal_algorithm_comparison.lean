-- Prove2me | solution 1 for LindbladTolerant.Testing.physical_ideal_algorithm_comparison
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:46:44.881241+00:00
-- url     : https://prove2.me/submissions/bb8cbf3f-4bc2-4ef6-8ab9-bf362a323745

import Definitions.hex_17.hex_d4.Def_LindbladTolerant_Testing_ideal_algorithm
import Theorems.hex_0a.hex_73.Thm_LindbladTolerant_Testing_Aux_lindblad_evolution_channel
import Theorems.hex_d0.hex_0f.Thm_LindbladTolerant_Testing_PHI_flagged_hybrid
import Theorems.hex_83.hex_91.Thm_LindbladTolerant_Testing_TN_hermitian_trace_norm_toolkit
import Theorems.hex_bf.hex_ac.Thm_LindbladTolerant_Testing_canonical_jump_block
import Theorems.hex_74.hex_ca.Thm_LindbladTolerant_Testing_copy_count_range_bound
import Theorems.hex_5c.hex_7f.Thm_LindbladTolerant_Testing_strength_bounds
import Theorems.hex_b2.hex_3c.Thm_LindbladTolerant_Testing_upper_parameter_bounds
set_option autoImplicit false
open scoped ComplexOrder
noncomputable section
open scoped BigOperators Matrix
namespace LindbladTolerant.Testing.PHIM
set_option linter.unusedSectionVars false
open LindbladTolerant.Testing Matrix
section gen
variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
lemma tensorId_eq_mulVec (g : Super I I) (x : Op (I × K)) (i j : I × K) :
    tensorId g x i j = (g *ᵥ (fun p : I × I => x (p.1, i.2) (p.2, j.2))) (i.1, j.1) := by
  simp [tensorId, mulVec, dotProduct, Fintype.sum_prod_type]
lemma tensorId_mul (g h : Super I I) (x : Op (I × K)) :
    tensorId (g * h) x = tensorId g (tensorId h x) := by
  funext i j
  rw [tensorId_eq_mulVec, tensorId_eq_mulVec, ← Matrix.mulVec_mulVec]
  congr 2
  funext p
  rw [tensorId_eq_mulVec]
lemma tensorId_add (g h : Super I I) (x : Op (I × K)) :
    tensorId (g + h) x = tensorId g x + tensorId h x := by
  funext i j; simp [tensorId, add_mul, Finset.sum_add_distrib]
lemma tensorId_sub (g h : Super I I) (x : Op (I × K)) :
    tensorId (g - h) x = tensorId g x - tensorId h x := by
  funext i j; simp [tensorId, sub_mul, Finset.sum_sub_distrib]
lemma tensorId_smul (c : ℂ) (g : Super I I) (x : Op (I × K)) :
    tensorId (c • g) x = c • tensorId g x := by
  funext i j; simp [tensorId, Finset.mul_sum, mul_assoc]
lemma tensorId_one (x : Op (I × K)) : tensorId (1 : Super I I) x = x := by
  funext i j
  simp only [tensorId, Matrix.one_apply, Prod.ext_iff]
  rw [Finset.sum_eq_single i.1 (fun r _ hr => by simp [Ne.symm hr]) (by simp)]
  rw [Finset.sum_eq_single j.1 (fun s _ hs => by simp [Ne.symm hs]) (by simp)]
  simp
lemma tensorId_submatrix {K' : Type} [Fintype K'] [DecidableEq K'] (g : Super I I)
    (x : Op (I × K)) (h : K' → K) :
    tensorId g (x.submatrix (Prod.map id h) (Prod.map id h)) =
      (tensorId g x).submatrix (Prod.map id h) (Prod.map id h) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp [tensorId, Matrix.submatrix_apply]
lemma tensorId_psd_of_isCP (g : Super I I) (hg : IsCP g) (x : Op (I × K)) (hx : x.PosSemidef) :
    (tensorId g x).PosSemidef := by
  let e := Fintype.equivFin K
  have h1 : (x.submatrix (Prod.map id e.symm) (Prod.map id e.symm)).PosSemidef := hx.submatrix _
  have h2 := hg _ _ h1
  rw [tensorId_submatrix] at h2
  have h3 := h2.submatrix (Prod.map id e)
  have : ((tensorId g x).submatrix (Prod.map id e.symm) (Prod.map id e.symm)).submatrix
      (Prod.map id e) (Prod.map id e) = tensorId g x := by
    ext ⟨a, b⟩ ⟨c, d⟩; simp
  rwa [this] at h3
def HP (g : Super I I) : Prop := ∀ i j r s : I, g (i, j) (r, s) = star (g (j, i) (s, r))
lemma tensorId_herm (g : Super I I) (hg : HP g) (Y : Op (I × K)) (hY : Y.IsHermitian) :
    (tensorId g Y).IsHermitian := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [Matrix.conjTranspose_apply, tensorId, star_sum, star_mul']
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun s _ => ?_))
  rw [hg a c r s]
  congr 1
  exact hY.apply (r, b) (s, d)
lemma HP_one : HP (1 : Super I I) := by
  intro i j r s
  simp only [Matrix.one_apply, Prod.mk.injEq]
  by_cases h : i = r ∧ j = s
  · obtain ⟨rfl, rfl⟩ := h; simp
  · have h' : ¬ (j = s ∧ i = r) := fun ⟨a, b⟩ => h ⟨b, a⟩
    simp [h, h']
lemma HP_mul (g h : Super I I) (hg : HP g) (hh : HP h) : HP (g * h) := by
  intro i j r s
  simp only [Matrix.mul_apply, star_sum, star_mul']
  rw [← Equiv.sum_comp (Equiv.prodComm I I)]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  obtain ⟨u1, u2⟩ := u
  simp only [Equiv.prodComm_apply, Prod.swap_prod_mk]
  rw [hg i j u2 u1, hh u2 u1 r s]
lemma HP_pow (g : Super I I) (hg : HP g) (m : ℕ) : HP (g ^ m) := by
  induction m with
  | zero => simpa using HP_one
  | succ m ih => rw [pow_succ]; exact HP_mul _ _ ih hg
lemma HP_add (g h : Super I I) (hg : HP g) (hh : HP h) : HP (g + h) := by
  intro i j r s; simp [hg i j r s, hh i j r s]
lemma HP_sub (g h : Super I I) (hg : HP g) (hh : HP h) : HP (g - h) := by
  intro i j r s; simp [hg i j r s, hh i j r s]
lemma HP_real_smul (c : ℝ) (g : Super I I) (hg : HP g) : HP ((c : ℂ) • g) := by
  intro i j r s; simp [hg i j r s]
lemma HP_sum {ι : Type} (s : Finset ι) (f : ι → Super I I) (h : ∀ a ∈ s, HP (f a)) :
    HP (∑ a ∈ s, f a) := by
  intro i j r t
  simp only [Matrix.sum_apply, star_sum]
  exact Finset.sum_congr rfl (fun a ha => h a ha i j r t)
lemma HP_conjugation (l : Op I) : HP (conjugation l) := by
  intro i j r s; simp [conjugation, mul_comm]
lemma HP_anticomm (a : Op I) (ha : a.IsHermitian) : HP (leftRight a 1 + leftRight 1 a) := by
  intro i j r s
  have h1 : star (a j s) = a s j := ha.apply s j
  have h2 : star (a r i) = a i r := ha.apply i r
  simp only [Matrix.add_apply, leftRight, Matrix.one_apply, star_add, star_mul']
  split_ifs <;> subst_vars <;> simp_all <;> ring
lemma HP_ham (H : Op I) (hH : H.IsHermitian) :
    HP ((-Complex.I) • (leftRight H 1 - leftRight 1 H)) := by
  intro i j r s
  have h1 : star (H j s) = H s j := hH.apply s j
  have h2 : star (H r i) = H i r := hH.apply i r
  simp only [Matrix.smul_apply, Matrix.sub_apply, leftRight, Matrix.one_apply, smul_eq_mul,
    star_mul', star_sub, star_neg]
  split_ifs <;> subst_vars <;> simp_all <;> ring
end gen
variable {n : ℕ}
lemma HP_generator (r : LindbladRepresentation n) : HP (generator r) := by
  unfold generator hamiltonianGenerator representationD
  refine HP_add _ _ (HP_ham _ r.hermitian) (HP_sub _ _ (HP_sum _ _ (fun a _ => HP_conjugation _)) ?_)
  have hA : (representationA r).IsHermitian := by
    unfold representationA
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl (fun a _ => (Matrix.isHermitian_conjTranspose_mul_self _).eq)
  have := HP_real_smul (1/2 : ℝ) _ (HP_anticomm _ hA)
  simpa using this
end LindbladTolerant.Testing.PHIM
namespace LindbladTolerant.Testing.PHIM
set_option linter.unusedSectionVars false
open LindbladTolerant.Testing Matrix
section phi
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
lemma sqc_mul : ((Real.sqrt (Fintype.card I : ℝ) : ℝ) : ℂ) * ((Real.sqrt (Fintype.card I : ℝ) : ℝ) : ℂ) =
    (Fintype.card I : ℂ) := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]; simp
lemma card_ne : (Fintype.card I : ℂ) ≠ 0 := by
  exact_mod_cast (Fintype.card_pos (α := I)).ne'
lemma phiProj_apply (a b c d : I) :
    (phiProjector : Op (I × I)) (a, b) (c, d) =
      if a = b ∧ c = d then (Fintype.card I : ℂ)⁻¹ else 0 := by
  simp only [phiProjector, outer, phi, ket, Matrix.one_apply]
  by_cases h1 : a = b <;> by_cases h2 : c = d
  · simp only [h1, h2, if_true, and_self, star_div₀, star_one, Complex.star_def,
      Complex.conj_ofReal]
    rw [div_mul_div_comm, one_mul, sqc_mul, one_div]
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]
lemma choi_eq (g : Super I I) : choi g = tensorId g (phiProjector : Op (I × I)) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [choi, tensorId, phiProj_apply]
  rw [Finset.sum_eq_single b, Finset.sum_eq_single d]
  · simp [div_eq_mul_inv]
  · intro s _ hs; simp [hs]
  · simp
  · intro r _ hr
    refine Finset.sum_eq_zero (fun s _ => ?_)
    simp [hr]
  · simp
lemma phiProj_psd : (phiProjector : Op (I × I)).PosSemidef := by
  have : (phiProjector : Op (I × I)) = vecMulVec phi (star phi) := by
    ext i j; rfl
  rw [this]; exact posSemidef_vecMulVec_self_star _
lemma phiProj_trace : (phiProjector : Op (I × I)).trace = 1 := by
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, phiProj_apply]
  simp only [and_self]
  rw [Finset.sum_congr rfl (fun a _ => Finset.sum_ite_eq Finset.univ a
    (fun _ => (Fintype.card I : ℂ)⁻¹))]
  simp [Finset.sum_const, Finset.card_univ, card_ne]
lemma phiProj_idem : (phiProjector : Op (I × I)) * phiProjector = phiProjector := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, phiProj_apply]
  have : ∀ u v : I, (if a = b ∧ u = v then (Fintype.card I : ℂ)⁻¹ else 0) *
      (if u = v ∧ c = d then (Fintype.card I : ℂ)⁻¹ else 0) =
      if u = v then (if a = b ∧ c = d then (Fintype.card I : ℂ)⁻¹ * (Fintype.card I : ℂ)⁻¹ else 0)
      else 0 := by
    intro u v; by_cases huv : u = v <;> by_cases hab : a = b <;> by_cases hcd : c = d <;>
      simp [huv, hab, hcd]
  simp only [this]
  rw [Finset.sum_congr rfl (fun u _ => Finset.sum_ite_eq Finset.univ u _)]
  simp only [Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  split_ifs
  · field_simp [card_ne]
  · simp
lemma orth_herm : (orthogonalProjector : Op (I × I)).IsHermitian := by
  unfold orthogonalProjector
  exact (Matrix.isHermitian_one).sub phiProj_psd.1
lemma orth_idem : (orthogonalProjector : Op (I × I)) * orthogonalProjector = orthogonalProjector := by
  unfold orthogonalProjector
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, phiProj_idem]
  simp
lemma orth_phi_orth :
    (orthogonalProjector : Op (I × I)) * phiProjector * orthogonalProjector = 0 := by
  unfold orthogonalProjector
  rw [Matrix.sub_mul, phiProj_idem, Matrix.one_mul, sub_self, Matrix.zero_mul]
lemma tp_diag (g : Super I I) (htp : ∀ x : Op I, (applySuper g x).trace = x.trace) (r s : I) :
    ∑ a, g (a, a) (r, s) = if r = s then 1 else 0 := by
  have h := htp (Matrix.of fun u v => if u = r ∧ v = s then 1 else 0)
  have lhs : (applySuper g (Matrix.of fun u v => if u = r ∧ v = s then (1:ℂ) else 0)).trace =
      ∑ a, g (a, a) (r, s) := by
    simp only [applySuper, Matrix.trace, Matrix.diag, Matrix.of_apply]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.sum_eq_single r, Finset.sum_eq_single s]
    · simp
    · intro b _ hb; simp [hb]
    · simp
    · intro b _ hb; refine Finset.sum_eq_zero (fun c _ => ?_); simp [hb]
    · simp
  have rhs : (Matrix.of fun u v => if u = r ∧ v = s then (1:ℂ) else 0).trace =
      if r = s then 1 else 0 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.of_apply]
    by_cases hrs : r = s
    · subst hrs; simp
    · rw [if_neg hrs]
      refine Finset.sum_eq_zero (fun a _ => ?_)
      split_ifs with h'
      · exact absurd (h'.1.symm.trans h'.2) hrs
      · rfl
  rw [← lhs, h, rhs]
lemma choi_trace_tp (g : Super I I) (htp : ∀ x : Op I, (applySuper g x).trace = x.trace) :
    (choi g).trace = 1 := by
  simp only [choi, Matrix.trace, Matrix.diag, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_div, tp_diag g htp, if_true]
  simp [Finset.sum_const, Finset.card_univ, card_ne]
end phi
section tn
variable {ι : Type} [Fintype ι] [DecidableEq ι]
lemma tn_nonneg_herm (X : Matrix ι ι ℂ) (hX : X.IsHermitian) : 0 ≤ QAlgorithms.traceNorm X := by
  rw [(TN.hermitian_trace_norm_toolkit (ι := ι)).1 X hX]
  exact Finset.sum_nonneg (fun i _ => abs_nonneg _)
lemma herm_sum {α : Type} (s : Finset α) (f : α → Matrix ι ι ℂ) (h : ∀ a ∈ s, (f a).IsHermitian) :
    (∑ a ∈ s, f a).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl (fun a ha => (h a ha).eq)
lemma herm_real_smul (c : ℝ) (X : Matrix ι ι ℂ) (hX : X.IsHermitian) : ((c : ℂ) • X).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_smul, hX.eq]; simp
lemma tn_sum_le (N : ℕ) (W : ℕ → Matrix ι ι ℂ) (hW : ∀ m, (W m).IsHermitian) :
    QAlgorithms.traceNorm (∑ m ∈ Finset.range N, W m) ≤
      ∑ m ∈ Finset.range N, QAlgorithms.traceNorm (W m) := by
  induction N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    have := (TN.hermitian_trace_norm_toolkit (ι := ι)).2.1 0 PosSemidef.zero
    simp [this]
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have := (TN.hermitian_trace_norm_toolkit (ι := ι)).2.2.1 (∑ m ∈ Finset.range N, W m) (W N)
      (herm_sum (Finset.range N) W (fun m _ => hW m)) (hW N)
    linarith
lemma tn_le_of_tendsto (Z : ℕ → Matrix ι ι ℂ) (Zl : Matrix ι ι ℂ) (hZl : Zl.IsHermitian)
    (hZ : ∀ N, (Z N).IsHermitian) (hlim : Filter.Tendsto Z Filter.atTop (nhds Zl)) (c : ℝ)
    (hc : ∀ N, QAlgorithms.traceNorm (Z N) ≤ c) : QAlgorithms.traceNorm Zl ≤ c := by
  obtain ⟨T1, -, -, -, -, -, -, T8, -⟩ := TN.hermitian_trace_norm_toolkit (ι := ι)
  set U : Matrix ι ι ℂ := (hZl.eigenvectorUnitary : Matrix ι ι ℂ) with hU
  let E : ι → Matrix ι ι ℂ := fun k => vecMulVec (fun i => U i k) (star fun i => U i k)
  have hE : ∀ k, (E k).PosSemidef := fun k => posSemidef_vecMulVec_self_star _
  have hUU : U * star U = 1 := Unitary.coe_mul_star_self _
  have hUU' : star U * U = 1 := Unitary.coe_star_mul_self _
  have hEsum : ∑ k, E k = 1 := by
    ext i j
    have := congrFun (congrFun hUU i) j
    simp only [Matrix.mul_apply, Matrix.star_apply] at this
    simp only [Matrix.sum_apply, E, vecMulVec_apply, Pi.star_apply]
    exact this
  let φ : Matrix ι ι ℂ → ℝ := fun Y => ∑ k, |(E k * Y).trace.re|
  have hφc : Continuous φ := by
    refine continuous_finsetSum Finset.univ (fun k _ => ?_)
    exact (Complex.continuous_re.comp ((continuous_const.matrix_mul continuous_id).matrix_trace)).abs
  have hφle : ∀ Y : Matrix ι ι ℂ, Y.IsHermitian → φ Y ≤ QAlgorithms.traceNorm Y :=
    fun Y hY => T8 E Y hE hEsum hY
  have hs : Zl = U * diagonal (fun i => ((hZl.eigenvalues i : ℝ) : ℂ)) * star U := by
    conv_lhs => rw [hZl.spectral_theorem, Unitary.conjStarAlgAut_apply]
    rfl
  have hD : star U * Zl * U = diagonal (fun i => ((hZl.eigenvalues i : ℝ) : ℂ)) := by
    calc star U * Zl * U = star U * (U * diagonal (fun i => ((hZl.eigenvalues i : ℝ) : ℂ)) *
          star U) * U := by rw [← hs]
      _ = (star U * U) * diagonal (fun i => ((hZl.eigenvalues i : ℝ) : ℂ)) * (star U * U) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hUU', Matrix.one_mul, Matrix.mul_one]
  have htrE : ∀ k, (E k * Zl).trace = (star U * Zl * U) k k := by
    intro k
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, E, vecMulVec_apply, Pi.star_apply,
      Matrix.star_apply, Finset.sum_mul]
    first
      | (refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => ?_)); ring)
      | (rw [Finset.sum_comm]
         refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => ?_)); ring)
  have hφZ : φ Zl = QAlgorithms.traceNorm Zl := by
    rw [T1 Zl hZl]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [htrE, hD]; simp
  rw [← hφZ]
  exact le_of_tendsto' ((hφc.tendsto Zl).comp hlim) (fun N => (hφle _ (hZ N)).trans (hc N))
end tn
lemma real_tail (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (N : ℕ) :
    ∑ m ∈ Finset.range N, x^(m+2) / ((m+2).factorial : ℝ) ≤ x^2 := by
  have h : HasSum (fun m => x^m / (m.factorial : ℝ)) (Real.exp x) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp x
  have h2 := (hasSum_nat_add_iff' 2).mpr h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero, Nat.factorial_one,
    pow_zero, pow_one, Nat.cast_one, div_one, zero_add] at h2
  have h3 := sum_le_hasSum (Finset.range N) (fun i _ => by positivity) h2
  have h4 := Real.abs_exp_sub_one_sub_id_le (x := x) (by rw [abs_of_nonneg hx0]; exact hx1)
  have h5 : Real.exp x - (1 + x) ≤ x^2 := by
    have := (abs_le.mp h4).2; linarith
  linarith
end LindbladTolerant.Testing.PHIM
namespace LindbladTolerant.Testing.PHIM
set_option linter.unusedSectionVars false
open LindbladTolerant.Testing Matrix
lemma series_bound {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] (g : Super I I)
    (hHP : HP g) (Λ t : ℝ) (hΛ0 : 0 ≤ Λ) (hd : diamond g ≤ Λ) (ht : 0 ≤ t) (hΛt : Λ * t ≤ 1) :
    QAlgorithms.traceNorm (orthogonalProjector * choi (evolution g t) * orthogonalProjector -
      (t : ℂ) • (orthogonalProjector * choi g * orthogonalProjector)) ≤ (Λ * t)^2 := by
  obtain ⟨T1, T2, T3, T4, T5, T6, T7, T8, -⟩ := TN.hermitian_trace_norm_toolkit (ι := I × I)
  have T9 := (TN.hermitian_trace_norm_toolkit (ι := I)).2.2.2.2.2.2.2.2
  have hJ : ∀ m : ℕ, (tensorId (g^m) (phiProjector : Op (I × I))).IsHermitian ∧
      QAlgorithms.traceNorm (tensorId (g^m) (phiProjector : Op (I × I))) ≤ Λ^m := by
    intro m
    induction m with
    | zero =>
      simp only [pow_zero, tensorId_one]
      refine ⟨phiProj_psd.1, ?_⟩
      rw [T2 _ phiProj_psd, phiProj_trace]; simp
    | succ m ih =>
      rw [pow_succ', tensorId_mul]
      refine ⟨tensorId_herm g hHP _ ih.1, ?_⟩
      have h9 := T9 g _ ih.1
      have hnn := tn_nonneg_herm _ ih.1
      have h1 := mul_le_mul_of_nonneg_right hd hnn
      have h2 := mul_le_mul_of_nonneg_left ih.2 hΛ0
      calc _ ≤ diamond g * QAlgorithms.traceNorm (tensorId (g^m) (phiProjector : Op (I × I))) := h9
        _ ≤ Λ * Λ^m := by linarith
        _ = Λ^(m+1) := by ring
  have hPiH : (orthogonalProjector : Op (I × I)).IsHermitian := orth_herm
  have hPiP : (orthogonalProjector : Op (I × I)) * orthogonalProjector = orthogonalProjector :=
    orth_idem
  have hconj : ∀ X : Op (I × I), X.IsHermitian →
      (orthogonalProjector * X * orthogonalProjector).IsHermitian := by
    intro X hX
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hPiH.eq, hX.eq, Matrix.mul_assoc]
  let W : ℕ → Op (I × I) := fun m => orthogonalProjector *
    tensorId ((((m+2).factorial : ℂ))⁻¹ • ((t : ℂ) • g)^(m+2)) (phiProjector : Op (I × I)) *
    orthogonalProjector
  have hWeq : ∀ m, W m = ((t^(m+2) / ((m+2).factorial : ℝ) : ℝ) : ℂ) •
      (orthogonalProjector * tensorId (g^(m+2)) (phiProjector : Op (I × I)) * orthogonalProjector) := by
    intro m
    simp only [W, smul_pow, smul_smul, tensorId_smul, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    push_cast
    ring
  have hWH : ∀ m, (W m).IsHermitian := by
    intro m; rw [hWeq]; exact herm_real_smul _ _ (hconj _ (hJ (m+2)).1)
  have hWtn : ∀ m, QAlgorithms.traceNorm (W m) ≤ (Λ*t)^(m+2) / ((m+2).factorial : ℝ) := by
    intro m
    rw [hWeq, T4, abs_of_nonneg (by positivity)]
    have h7 := T7 _ orthogonalProjector (hJ (m+2)).1 hPiH hPiP
    calc t^(m+2) / ((m+2).factorial : ℝ) *
          QAlgorithms.traceNorm (orthogonalProjector * tensorId (g^(m+2))
            (phiProjector : Op (I × I)) * orthogonalProjector)
        ≤ t^(m+2) / ((m+2).factorial : ℝ) * Λ^(m+2) :=
          mul_le_mul_of_nonneg_left (h7.trans (hJ (m+2)).2) (by positivity)
      _ = _ := by rw [mul_pow]; ring
  have hser : HasSum (fun m : ℕ => (((m+2).factorial : ℂ))⁻¹ • ((t : ℂ) • g)^(m+2))
      (evolution g t - 1 - (t : ℂ) • g) := by
    let _ : NormedRing (Super I I) := Matrix.linftyOpNormedRing
    let _ : NormedAlgebra ℂ (Super I I) := Matrix.linftyOpNormedAlgebra
    have h1 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) ((t : ℂ) • g)
    have h2 := (hasSum_nat_add_iff' 2).mpr h1
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
      Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, one_smul] at h2
    rw [evolution, sub_sub]
    exact h2
  have hTc : Continuous (fun h : Super I I => tensorId h (phiProjector : Op (I × I))) := by
    unfold tensorId; fun_prop
  let G : Super I I →+ Op (I × I) :=
    { toFun := fun h => orthogonalProjector * tensorId h (phiProjector : Op (I × I)) *
        orthogonalProjector
      map_zero' := by
        have : tensorId (0 : Super I I) (phiProjector : Op (I × I)) = 0 := by
          funext i j; simp [tensorId]
        show orthogonalProjector * tensorId (0 : Super I I) (phiProjector : Op (I × I)) *
          orthogonalProjector = 0
        rw [this, Matrix.mul_zero, Matrix.zero_mul]
      map_add' := fun a b => by
        show orthogonalProjector * tensorId (a + b) (phiProjector : Op (I × I)) *
          orthogonalProjector = _
        rw [tensorId_add, Matrix.mul_add, Matrix.add_mul] }
  have hG : Continuous G :=
    (continuous_const.matrix_mul hTc).matrix_mul continuous_const
  have hsum : HasSum W (orthogonalProjector *
      tensorId (evolution g t - 1 - (t : ℂ) • g) (phiProjector : Op (I × I)) * orthogonalProjector) :=
    hser.map G hG
  have hlimH : (orthogonalProjector *
      tensorId (evolution g t - 1 - (t : ℂ) • g) (phiProjector : Op (I × I)) *
      orthogonalProjector).IsHermitian := by
    have hc : IsClosed {A : Op (I × I) | Aᴴ = A} :=
      isClosed_eq (Continuous.matrix_conjTranspose continuous_id) continuous_id
    exact hc.mem_of_tendsto hsum.tendsto_sum_nat
      (Filter.Eventually.of_forall (fun N => (herm_sum _ _ (fun m _ => hWH m)).eq))
  have hbound : ∀ N, QAlgorithms.traceNorm (∑ m ∈ Finset.range N, W m) ≤ (Λ * t)^2 := by
    intro N
    refine (tn_sum_le N W hWH).trans ((Finset.sum_le_sum (fun m _ => hWtn m)).trans ?_)
    exact real_tail (Λ * t) (mul_nonneg hΛ0 ht) hΛt N
  have hmain := tn_le_of_tendsto _ _ hlimH (fun N => herm_sum _ _ (fun m _ => hWH m))
    hsum.tendsto_sum_nat _ hbound
  have heq : orthogonalProjector * choi (evolution g t) * orthogonalProjector -
      (t : ℂ) • (orthogonalProjector * choi g * orthogonalProjector) =
      orthogonalProjector * tensorId (evolution g t - 1 - (t : ℂ) • g)
        (phiProjector : Op (I × I)) * orthogonalProjector := by
    rw [tensorId_sub, tensorId_sub, tensorId_one, tensorId_smul, choi_eq, choi_eq]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [orth_phi_orth, sub_zero]
  rw [heq]; exact hmain
variable {n : ℕ}
lemma reprC_psd (r : LindbladRepresentation n) : (representationC r).PosSemidef := by
  unfold representationC
  refine Matrix.posSemidef_sum _ (fun a _ => ?_)
  have : outer (ket (r.jump a)) (ket (r.jump a)) =
      vecMulVec (ket (r.jump a)) (star (ket (r.jump a))) := by ext i j; rfl
  rw [this]; exact posSemidef_vecMulVec_self_star _
lemma block_facts (hn : 1 ≤ n) (g : Super (Qubits n) (Qubits n)) (hg : IsLindblad g)
    (Λ t : ℝ) (hΛ0 : 0 ≤ Λ) (hd : diamond g ≤ Λ) (ht : 0 ≤ t) (hΛt : Λ * t ≤ 1/2) :
    (preparedBlock g t).PosSemidef ∧ (preparedBlock g t).trace.re ≤ 1 ∧
    ((t : ℂ) • canonicalC g).PosSemidef ∧ ((t : ℂ) • canonicalC g).trace.re ≤ 1 ∧
    QAlgorithms.traceNorm (preparedBlock g t - (t : ℂ) • canonicalC g) ≤ (Λ * t)^2 := by
  obtain ⟨T1, T2, T3, T4, T5, T6, T7, T8, T9⟩ :=
    TN.hermitian_trace_norm_toolkit (ι := Qubits n × Qubits n)
  obtain ⟨r, hr⟩ := hg
  obtain ⟨hcp, htp⟩ := Aux.lindblad_evolution_channel g ⟨r, hr⟩ t ht
  have hX : (choi (evolution g t)).PosSemidef := by
    rw [choi_eq]; exact tensorId_psd_of_isCP _ hcp _ phiProj_psd
  have hPiH : (orthogonalProjector : Op (Qubits n × Qubits n)).IsHermitian := orth_herm
  have hB : (preparedBlock g t).PosSemidef := by
    have := hX.conjTranspose_mul_mul_same (orthogonalProjector : Op (Qubits n × Qubits n))
    rw [hPiH.eq] at this
    exact this
  have hBtr : (preparedBlock g t).trace.re ≤ 1 := by
    rw [← T2 _ hB]
    have h7 := T7 _ orthogonalProjector hX.1 hPiH orth_idem
    rw [T2 _ hX, choi_trace_tp _ htp, Complex.one_re] at h7
    exact h7
  have hC : (canonicalC g).PosSemidef := by
    rw [← hr, ← (canonical_jump_block hn r).2.1]; exact reprC_psd r
  have hCt : ((t : ℂ) • canonicalC g).PosSemidef := hC.smul (by exact_mod_cast ht)
  have hrate : rate g ≤ Λ := ((strength_bounds hn g ⟨r, hr⟩).1).trans hd
  have hrate0 : 0 ≤ rate g := (Complex.le_def.mp hC.trace_nonneg).1
  have hCttr : ((t : ℂ) • canonicalC g).trace.re ≤ 1 := by
    rw [Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
    have : t * (canonicalC g).trace.re ≤ t * Λ := mul_le_mul_of_nonneg_left hrate ht
    unfold rate at hrate
    nlinarith
  have hHP : HP g := hr ▸ HP_generator r
  refine ⟨hB, hBtr, hCt, hCttr, ?_⟩
  have := series_bound g hHP Λ t hΛ0 hd ht (by linarith)
  unfold preparedBlock canonicalC
  exact this
end LindbladTolerant.Testing.PHIM
open LindbladTolerant.Testing LindbladTolerant.Testing.PHIM in
theorem solution {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (bound eps1 eps2 : ℝ) (hbound : 0 < bound) (he1 : 0 ≤ eps1)
    (he12 : eps1 < eps2) (he2 : eps2 ≤ bound / Real.sqrt 2)
    (g : Super (Qubits n) (Qubits n)) (hg : SourceClass k bound g) (b : Bool) :
    |algorithmProbability k bound eps1 eps2 g b -
      idealAlgorithmProbability k bound eps1 eps2 g b| ≤ 1/32 := by
  have hC := (copy_count_range_bound k hk).1
  have hT : 0 < totalTime k eps1 eps2 :=
    ((upper_parameter_bounds k hk hC).2 eps1 eps2 he1 he12).1
  set T := totalTime k eps1 eps2 with hTdef
  have hMc : max 1 (max (2*bound*T) (32*bound^2*T^2)) ≤ (attemptCount k bound eps1 eps2 : ℝ) := by
    unfold attemptCount; exact Nat.le_ceil _
  set M := attemptCount k bound eps1 eps2 with hMdef
  have hM1 : (1:ℝ) ≤ M := (le_max_left _ _).trans hMc
  have hM2 : 2*bound*T ≤ M := ((le_max_left _ _).trans (le_max_right _ _)).trans hMc
  have hM3 : 32*bound^2*T^2 ≤ M := ((le_max_right _ _).trans (le_max_right _ _)).trans hMc
  have hMpos : (0:ℝ) < M := by linarith
  have htdef : attemptTime k bound eps1 eps2 = T / M := rfl
  set t := attemptTime k bound eps1 eps2 with ht
  have ht0 : 0 < t := by rw [htdef]; positivity
  have hΛt : bound * t ≤ 1/2 := by
    rw [htdef, mul_div_assoc', div_le_iff₀ hMpos]; linarith
  obtain ⟨r, hr, -⟩ := hg.1
  have hl : IsLindblad g := ⟨r, hr⟩
  obtain ⟨hB, hBtr, hCt, hCttr, hdiff⟩ := block_facts hn g hl bound t hbound.le hg.2 ht0.le hΛt
  have hδ0 : 0 < testAccuracy eps1 eps2 := by
    unfold testAccuracy; apply div_pos <;> linarith
  have hδ1 : testAccuracy eps1 eps2 ≤ 1/16 := by
    unfold testAccuracy
    rw [div_le_iff₀ (by linarith)]; linarith
  have hN : copyCount k (testAccuracy eps1 eps2) ≤ retainedCount k eps1 eps2 :=
    ((copy_count_range_bound k hk).2 n hn _ hδ0 hδ1).1
  have hyb := PHI.flagged_hybrid k eps1 eps2 M hN (preparedBlock g t) ((t : ℂ) • canonicalC g)
    hB hCt hBtr hCttr b
  have e1 : algorithmProbability k bound eps1 eps2 g b =
      ∑ f : Fin M → Bool, flagsWeight (preparedBlock g t).trace.re f *
        flagDecisionProbability k eps1 eps2
          (if 0 < (preparedBlock g t).trace.re then
            (((preparedBlock g t).trace.re : ℂ)⁻¹ • preparedBlock g t) else 0) f b := rfl
  have hrate : ((t : ℂ) • canonicalC g).trace.re = rate g * t := by
    rw [Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]; unfold rate; ring
  have hrate0 : 0 ≤ rate g := by
    have := (Complex.le_def.mp hCt.trace_nonneg).1
    simp only [Complex.zero_re] at this
    rw [hrate] at this
    exact nonneg_of_mul_nonneg_left this ht0
  have hcond : idealConditional g = (if 0 < ((t : ℂ) • canonicalC g).trace.re then
      ((((t : ℂ) • canonicalC g).trace.re : ℂ)⁻¹ • ((t : ℂ) • canonicalC g)) else 0) := by
    rw [hrate]
    unfold idealConditional
    by_cases h1 : 0 < rate g
    · rw [dif_pos h1, if_pos (mul_pos h1 ht0)]
      unfold jumpState
      rw [smul_smul]
      congr 1
      have : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
      push_cast
      field_simp
    · have h2 : ¬ (0 < rate g * t) := fun h => h1 (pos_of_mul_pos_left h ht0.le)
      rw [dif_neg h1, if_neg h2]
  have e2 : idealAlgorithmProbability k bound eps1 eps2 g b =
      ∑ f : Fin M → Bool, flagsWeight ((t : ℂ) • canonicalC g).trace.re f *
        flagDecisionProbability k eps1 eps2
          (if 0 < ((t : ℂ) • canonicalC g).trace.re then
            ((((t : ℂ) • canonicalC g).trace.re : ℂ)⁻¹ • ((t : ℂ) • canonicalC g)) else 0) f b := by
    rw [← hcond, hrate]; rfl
  rw [e1, e2]
  refine hyb.trans ?_
  calc (M : ℝ) * QAlgorithms.traceNorm (preparedBlock g t - (t : ℂ) • canonicalC g)
      ≤ M * (bound * t)^2 := mul_le_mul_of_nonneg_left hdiff hMpos.le
    _ = bound^2 * T^2 / M := by rw [htdef]; field_simp
    _ ≤ 1/32 := by rw [div_le_iff₀ hMpos]; linarith
