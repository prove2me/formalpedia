-- Prove2me | solution 1 for ExplicitSuperadd.lemma_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:47:50.522247+00:00
-- url     : https://prove2.me/submissions/2df0e435-9f99-43a5-a274-368621e6029c

import Definitions.hex_2d.hex_da.Def_SuperaddPerm_QuantumBasics
import Definitions.hex_c8.hex_93.Def_ExplicitSuperadd_Channels
import Definitions.hex_00.hex_78.Def_ExplicitSuperadd_MeasuredChannel

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open ExplicitSuperadd
open Matrix
open scoped ComplexOrder

namespace ES3

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- |⟨v, Y v⟩| ≤ ‖Y‖ ‖v‖². -/
lemma quad_le (Y : Matrix ι ι ℂ) (v : ι → ℂ) :
    ‖star v ⬝ᵥ (Y *ᵥ v)‖ ≤ SuperaddPerm.opNorm Y * ∑ l, ‖v l‖ ^ 2 := by
  set x : EuclideanSpace ℂ ι := WithLp.toLp 2 v with hx
  have h1 : star v ⬝ᵥ (Y *ᵥ v) = inner ℂ x (Matrix.toEuclideanCLM (𝕜 := ℂ) Y x) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toEuclideanCLM]
    simp [hx, dotProduct_comm]
  have h2 : ‖x‖ ^ 2 = ∑ l, ‖v l‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun i _ => by positivity))]
  rw [h1, ← h2]
  calc ‖inner ℂ x (Matrix.toEuclideanCLM (𝕜 := ℂ) Y x)‖
      ≤ ‖x‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Y x‖ := norm_inner_le_norm _ _
    _ ≤ ‖x‖ * (‖Matrix.toEuclideanCLM (𝕜 := ℂ) Y‖ * ‖x‖) := by
        gcongr
        exact ContinuousLinearMap.le_opNorm _ _
    _ = SuperaddPerm.opNorm Y * ‖x‖ ^ 2 := by
        rw [SuperaddPerm.opNorm]; ring

open scoped MatrixOrder Matrix.Norms.L2Operator in
lemma exists_sq (ρ : Matrix ι ι ℂ) (hρ : ρ.PosSemidef) : ∃ B : Matrix ι ι ℂ, ρ = star B * B :=
  CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hρ.nonneg

lemma trace_le (Y ρ : Matrix ι ι ℂ) (hρ : SuperaddPerm.IsDensity ρ) :
    ‖(Y * ρ).trace‖ ≤ SuperaddPerm.opNorm Y := by
  obtain ⟨B, hB⟩ := exists_sq ρ hρ.1
  have htr := hρ.2
  rw [hB] at htr ⊢
  set v : ι → ι → ℂ := fun i l => star (B i l) with hv
  have e1 : (Y * (star B * B)).trace = ∑ i, star (v i) ⬝ᵥ (Y *ᵥ v i) := by
    rw [Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.trace_mul_comm]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, dotProduct, mulVec, hv,
      Matrix.star_apply]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [Pi.star_apply, star_star, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun l _ => ?_))
    ring
  have e2 : ∑ i, ∑ l, ‖v i l‖ ^ 2 = 1 := by
    have h3 : (star B * B).trace = ∑ i, ∑ l, ((‖v i l‖ ^ 2 : ℝ) : ℂ) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.star_apply, hv, norm_star]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun l _ => ?_))
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [htr] at h3
    have h4 := congrArg Complex.re h3
    simp only [Complex.one_re, Complex.re_sum, Complex.ofReal_re] at h4
    linarith
  rw [e1]
  calc ‖∑ i, star (v i) ⬝ᵥ (Y *ᵥ v i)‖ ≤ ∑ i, ‖star (v i) ⬝ᵥ (Y *ᵥ v i)‖ := norm_sum_le _ _
    _ ≤ ∑ i, SuperaddPerm.opNorm Y * ∑ l, ‖v i l‖ ^ 2 :=
        Finset.sum_le_sum (fun i _ => quad_le Y (v i))
    _ = SuperaddPerm.opNorm Y := by rw [← Finset.mul_sum, e2, mul_one]

lemma tr_UHrhoHU (U : κ → Matrix ι ι ℂ) (hU : ∀ I, U I ∈ Matrix.unitaryGroup ι ℂ)
    (H ρ : Matrix ι ι ℂ) (I : κ) :
    (U I * H * ρ * H * (U I)ᴴ).trace = (H * H * ρ).trace := by
  have hUU : (U I)ᴴ * U I = 1 := (Matrix.mem_unitaryGroup_iff').mp (hU I)
  rw [Matrix.trace_mul_comm]
  simp only [← Matrix.mul_assoc, hUU, Matrix.one_mul]
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]

lemma phi_diag (U : κ → Matrix ι ι ℂ) (hU : ∀ I, U I ∈ Matrix.unitaryGroup ι ℂ)
    (H ρ : Matrix ι ι ℂ) (hρ : SuperaddPerm.IsDensity ρ) (I : κ) :
    chanPhi U H ρ I I = (Fintype.card κ : ℂ)⁻¹ := by
  simp only [chanPhi]
  rw [if_pos trivial, tr_UHrhoHU U hU, Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, hρ.2]
  ring

lemma X_entry (U : κ → Matrix ι ι ℂ) (hU : ∀ I, U I ∈ Matrix.unitaryGroup ι ℂ)
    (H ρ : Matrix ι ι ℂ) (hρ : SuperaddPerm.IsDensity ρ) (I J : κ) :
    (chanPhi U H ρ - (Fintype.card κ : ℂ)⁻¹ • (1 : Matrix κ κ ℂ)) I J =
      if I = J then 0 else (Fintype.card κ : ℂ)⁻¹ * (U I * H * ρ * H * (U J)ᴴ).trace := by
  by_cases h : I = J
  · subst h
    simp [Matrix.sub_apply, phi_diag U hU H ρ hρ]
  · simp [Matrix.sub_apply, h, chanPhi, Matrix.one_apply]

lemma X_star (U : κ → Matrix ι ι ℂ) (hU : ∀ I, U I ∈ Matrix.unitaryGroup ι ℂ)
    (H ρ : Matrix ι ι ℂ) (hH : H.IsHermitian) (hρ : SuperaddPerm.IsDensity ρ) (I J : κ) :
    star ((chanPhi U H ρ - (Fintype.card κ : ℂ)⁻¹ • (1 : Matrix κ κ ℂ)) I J) =
      (chanPhi U H ρ - (Fintype.card κ : ℂ)⁻¹ • (1 : Matrix κ κ ℂ)) J I := by
  rw [X_entry U hU H ρ hρ, X_entry U hU H ρ hρ]
  by_cases h : I = J
  · subst h; simp
  · have h' : J ≠ I := fun e => h e.symm
    rw [if_neg h, if_neg h', star_mul', ← Matrix.trace_conjTranspose]
    have hρH : ρᴴ = ρ := hρ.1.1.eq
    have hHH : Hᴴ = H := hH.eq
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hρH, hHH,
      Matrix.mul_assoc, star_inv₀, star_natCast]

lemma key_trace (U : κ → Matrix ι ι ℂ) (hU : ∀ I, U I ∈ Matrix.unitaryGroup ι ℂ)
    (H ρ : Matrix ι ι ℂ) (hρ : SuperaddPerm.IsDensity ρ) (hk : (Fintype.card κ : ℂ) ≠ 0) :
    let X := chanPhi U H ρ - (Fintype.card κ : ℂ)⁻¹ • (1 : Matrix κ κ ℂ)
    (H * opA U X * H * ρ).trace = (Fintype.card κ : ℂ) * ∑ I, ∑ J, X I J * X J I := by
  intro X
  have hA : opA U X = ∑ I, ∑ J, (if I = J then (0 : ℂ) else X I J) • ((U I)ᴴ * U J) := by
    unfold opA
    refine Finset.sum_congr rfl (fun I _ => Finset.sum_congr rfl (fun J _ => ?_))
    split_ifs <;> simp
  have hterm : ∀ I J, (if I = J then (0 : ℂ) else X I J) * (H * ((U I)ᴴ * U J) * H * ρ).trace =
      (Fintype.card κ : ℂ) * (X I J * X J I) := by
    intro I J
    by_cases h : I = J
    · subst h
      have h0 : X I I = 0 := by
        show (chanPhi U H ρ - (Fintype.card κ : ℂ)⁻¹ • (1 : Matrix κ κ ℂ)) I I = 0
        rw [X_entry U hU H ρ hρ]; simp
      rw [if_pos rfl, h0]; ring
    · rw [if_neg h]
      have hc : (H * ((U I)ᴴ * U J) * H * ρ).trace = (U J * H * ρ * H * (U I)ᴴ).trace := by
        rw [show H * ((U I)ᴴ * U J) * H * ρ = (H * (U I)ᴴ) * (U J * H * ρ) by
          simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
        simp only [Matrix.mul_assoc]
      have hX : X J I = (Fintype.card κ : ℂ)⁻¹ * (U J * H * ρ * H * (U I)ᴴ).trace := by
        show (chanPhi U H ρ - (Fintype.card κ : ℂ)⁻¹ • (1 : Matrix κ κ ℂ)) J I = _
        rw [X_entry U hU H ρ hρ, if_neg (fun e => h e.symm)]
      rw [hc, hX]
      field_simp
  rw [hA]
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.trace_smul, smul_eq_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun I _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun J _ => ?_)
  rw [← hterm I J]

lemma hs_sq {m : Type} [Fintype m] (X : Matrix m m ℂ) :
    hsNorm X ^ 2 = ∑ I, ∑ J, ‖X I J‖ ^ 2 := by
  rw [hsNorm, Real.sq_sqrt (Finset.sum_nonneg (fun I _ => Finset.sum_nonneg (fun J _ => by positivity)))]

lemma goal1 (hk2 : 2 ≤ Fintype.card κ)
    (U : κ → Matrix ι ι ℂ) (hU : ∀ I, U I ∈ Matrix.unitaryGroup ι ℂ)
    (H : Matrix ι ι ℂ) (hH : H.IsHermitian)
    (C γ : ℝ) (hC : 0 < C) (hγ0 : 0 < γ)
    (h26 : ∀ W : Matrix κ κ ℂ, IsZeroDiagHerm W →
      SuperaddPerm.opNorm (H * opA U W * H) ≤ C * γ * hsNorm W)
    (ρ : Matrix ι ι ℂ) (hρ : SuperaddPerm.IsDensity ρ) :
    hsNorm (chanPhi U H ρ - (Fintype.card κ : ℂ)⁻¹ • (1 : Matrix κ κ ℂ)) ≤
      C * γ / (Fintype.card κ : ℝ) := by
  set X := chanPhi U H ρ - (Fintype.card κ : ℂ)⁻¹ • (1 : Matrix κ κ ℂ) with hXdef
  have hkR : (0 : ℝ) < Fintype.card κ := by exact_mod_cast (show 0 < Fintype.card κ by omega)
  have hk : (Fintype.card κ : ℂ) ≠ 0 := by exact_mod_cast hkR.ne'
  have hXd : ∀ I, X I I = 0 := by
    intro I; rw [hXdef, X_entry U hU H ρ hρ]; simp
  have hXs : ∀ I J, star (X I J) = X J I := X_star U hU H ρ hH hρ
  have hXherm : X.IsHermitian := by
    ext I J
    rw [Matrix.conjTranspose_apply, hXs]
  have hZ : IsZeroDiagHerm X := ⟨hXherm, hXd⟩
  have h26' := h26 X hZ
  have hkey := key_trace U hU H ρ hρ hk
  have hsq : ∑ I, ∑ J, X I J * X J I = ((hsNorm X ^ 2 : ℝ) : ℂ) := by
    rw [hs_sq]
    push_cast
    refine Finset.sum_congr rfl (fun I _ => Finset.sum_congr rfl (fun J _ => ?_))
    rw [← hXs I J, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast; ring
  have htl := trace_le (H * opA U X * H) ρ hρ
  simp only at hkey
  rw [hkey, hsq] at htl
  have hn : ‖(Fintype.card κ : ℂ) * ((hsNorm X ^ 2 : ℝ) : ℂ)‖ = (Fintype.card κ : ℝ) * hsNorm X ^ 2 := by
    rw [norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [hn] at htl
  have hb : (Fintype.card κ : ℝ) * hsNorm X ^ 2 ≤ C * γ * hsNorm X := le_trans htl h26'
  have hX0 : 0 ≤ hsNorm X := Real.sqrt_nonneg _
  rw [le_div_iff₀ hkR]
  rcases hX0.lt_or_eq with hpos | hzero
  · nlinarith
  · rw [← hzero, zero_mul]; positivity

open scoped MatrixOrder Matrix.Norms.L2Operator in
lemma one_sub_sq_psd (H : Matrix ι ι ℂ) (hH0 : H.PosSemidef) (hH1 : (1 - H).PosSemidef) :
    (1 - H * H).PosSemidef := by
  have h0 : (0 : Matrix ι ι ℂ) ≤ H := hH0.nonneg
  have h1 : H ≤ 1 := by rw [Matrix.le_iff]; exact hH1
  have hn : ‖H‖ ≤ 1 := (CStarAlgebra.norm_le_one_iff_of_nonneg H h0).mpr h1
  have h2 := CStarAlgebra.star_mul_le_algebraMap_norm_sq (a := H)
  have hstar : star H = H := by rw [Matrix.star_eq_conjTranspose]; exact hH0.1.eq
  rw [hstar] at h2
  have h3 : algebraMap ℝ (Matrix ι ι ℂ) (‖H‖ ^ 2) ≤ 1 := by
    rw [Algebra.algebraMap_eq_smul_one, Matrix.le_iff]
    have e : (1 : Matrix ι ι ℂ) - (‖H‖ ^ 2) • (1 : Matrix ι ι ℂ) =
        ((1 - ‖H‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [Matrix.one_apply]
      · simp [Matrix.one_apply, hij]
    rw [e]
    exact Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr (by nlinarith [norm_nonneg H]))
  have h4 := le_trans h2 h3
  rw [Matrix.le_iff] at h4
  exact h4

lemma phi_psd (U : κ → Matrix ι ι ℂ) (H : Matrix ι ι ℂ) (hH0 : H.PosSemidef)
    (hH1 : (1 - H).PosSemidef) (ρ : Matrix ι ι ℂ) (hρ : SuperaddPerm.IsDensity ρ) :
    (chanPhi U H ρ).PosSemidef := by
  obtain ⟨B, hB⟩ := exists_sq ρ hρ.1
  have hHH : Hᴴ = H := hH0.1.eq
  set W : ι → Matrix κ ι ℂ := fun m => Matrix.of fun I l => (U I * H * Bᴴ) l m with hW
  have hG : (Matrix.of fun I J => (U I * H * ρ * H * (U J)ᴴ).trace : Matrix κ κ ℂ) =
      ∑ m, W m * (W m)ᴴ := by
    ext I J
    rw [Matrix.of_apply, Matrix.sum_apply, hB]
    have e : U I * H * (star B * B) * H * (U J)ᴴ = (U I * H * Bᴴ) * (U J * H * Bᴴ)ᴴ := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        hHH, Matrix.star_eq_conjTranspose]
      simp only [Matrix.mul_assoc]
    rw [e]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, hW,
      Matrix.of_apply]
    rw [Finset.sum_comm]
  have ht : (0 : ℂ) ≤ ((1 - H * H) * ρ).trace := by
    rw [hB, Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.trace_mul_comm,
      Matrix.star_eq_conjTranspose]
    exact ((one_sub_sq_psd H hH0 hH1).mul_mul_conjTranspose_same B).trace_nonneg
  have hk : (0 : ℂ) ≤ (Fintype.card κ : ℂ)⁻¹ := by
    have : ((Fintype.card κ : ℂ))⁻¹ = (((Fintype.card κ : ℝ))⁻¹ : ℝ) := by push_cast; rfl
    rw [this]; exact Complex.zero_le_real.mpr (by positivity)
  have e2 : chanPhi U H ρ = (Fintype.card κ : ℂ)⁻¹ •
      ((Matrix.of fun I J => (U I * H * ρ * H * (U J)ᴴ).trace : Matrix κ κ ℂ) +
        ((1 - H * H) * ρ).trace • (1 : Matrix κ κ ℂ)) := by
    ext I J
    simp only [chanPhi, Matrix.smul_apply, Matrix.add_apply, Matrix.of_apply, Matrix.one_apply,
      smul_eq_mul]
    split_ifs <;> ring
  rw [e2, hG]
  exact ((Matrix.posSemidef_sum _ (fun m _ => Matrix.posSemidef_self_mul_conjTranspose (W m))).add
    (Matrix.PosSemidef.one.smul ht)).smul hk

lemma trace_cfc_herm {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ)
    (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (cfc f A).trace = ∑ i, ((f (hA.eigenvalues i) : ℝ) : ℂ) := by
  rw [hA.cfc_eq f, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_comm,
    ← Matrix.mul_assoc]
  have hU : star (hA.eigenvectorUnitary : Matrix n n ℂ) * (hA.eigenvectorUnitary : Matrix n n ℂ) = 1 :=
    Unitary.star_mul_self_of_mem hA.eigenvectorUnitary.2
  rw [hU, Matrix.one_mul, Matrix.trace_diagonal]
  rfl

lemma scalar_ineq {n : Type} [Fintype n] (l : n → ℝ) (h0 : ∀ i, 0 ≤ l i) (h1 : ∑ i, l i = 1) :
    ∑ i, l i * Real.log (l i) ≤ Real.log (∑ i, l i ^ 2) := by
  set S := ∑ i, l i ^ 2 with hS
  have hSpos : 0 < S := by
    by_contra hcon
    have hcon' : S ≤ 0 := le_of_not_gt hcon
    have hz : ∀ i, l i = 0 := by
      intro i
      have h2 := Finset.single_le_sum (fun j _ => sq_nonneg (l j)) (Finset.mem_univ i)
      have h3 : l i ^ 2 ≤ 0 := le_trans h2 hcon'
      nlinarith [h0 i, sq_nonneg (l i)]
    rw [Finset.sum_congr rfl (fun i _ => hz i)] at h1
    simp at h1
  have key : ∀ i, l i * Real.log (l i) - l i * Real.log S ≤ l i ^ 2 / S - l i := by
    intro i
    rcases (h0 i).lt_or_eq with hpos | hzero
    · have h4 := Real.log_le_sub_one_of_pos (div_pos hpos hSpos)
      rw [Real.log_div hpos.ne' hSpos.ne'] at h4
      have h5 := mul_le_mul_of_nonneg_left h4 (h0 i)
      calc l i * Real.log (l i) - l i * Real.log S = l i * (Real.log (l i) - Real.log S) := by ring
        _ ≤ l i * (l i / S - 1) := h5
        _ = l i ^ 2 / S - l i := by field_simp
    · rw [← hzero]; simp
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => key i)
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, h1, ← Finset.sum_div,
    ← hS, div_self hSpos.ne'] at hsum
  linarith

lemma entropy_ge (σ : Matrix κ κ ℂ) (hσ : σ.PosSemidef) (htr : σ.trace = 1) :
    -Real.log ((σ * σ).trace.re) ≤ WolfAreaLaw.entropy σ := by
  have hH := hσ.1
  have hsum : ∑ i, hH.eigenvalues i = 1 := by
    have h := hH.trace_eq_sum_eigenvalues
    rw [htr] at h
    have h' : ((∑ j, hH.eigenvalues j : ℝ) : ℂ) = 1 := by
      rw [h, Complex.ofReal_sum]; rfl
    exact_mod_cast h'
  have e2 : (σ * σ).trace.re = ∑ i, hH.eigenvalues i ^ 2 := by
    have hsa : IsSelfAdjoint σ := hH
    have e : σ * σ = cfc (fun x : ℝ => x ^ 2) σ := by rw [cfc_pow_id σ 2 hsa, sq]
    rw [e, trace_cfc_herm σ hH, Complex.re_sum]
    simp only [Complex.ofReal_re]
  have hineq := scalar_ineq _ (fun i => hσ.eigenvalues_nonneg i) hsum
  unfold WolfAreaLaw.entropy
  rw [trace_cfc_herm σ hH, Complex.re_sum, e2]
  simp only [Complex.ofReal_re]
  linarith

end ES3

open ES3 in
theorem solution {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (hn : 2 ≤ Fintype.card ι) (hk : 2 ≤ Fintype.card κ)
    (U : κ → Matrix ι ι ℂ) (hU : ∀ I, U I ∈ Matrix.unitaryGroup ι ℂ)
    (H : Matrix ι ι ℂ) (hH0 : H.PosSemidef) (hH1 : (1 - H).PosSemidef)
    (C γ : ℝ) (hC : 0 < C) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (h26 : ∀ W : Matrix κ κ ℂ, IsZeroDiagHerm W →
      SuperaddPerm.opNorm (H * opA U W * H) ≤ C * γ * hsNorm W) :
    (∀ ρ : Matrix ι ι ℂ, SuperaddPerm.IsDensity ρ →
      hsNorm (chanPhi U H ρ - (Fintype.card κ : ℂ)⁻¹ • (1 : Matrix κ κ ℂ)) ^ 2 ≤
        C ^ 2 * γ ^ 2 / (Fintype.card κ : ℝ) ^ 2) ∧
    Real.log (Fintype.card κ) - Real.log (1 + C ^ 2 * γ ^ 2 / (Fintype.card κ : ℝ)) ≤
      hmin (chanPhi U H) := by
  have hH : H.IsHermitian := hH0.1
  have hkR : (0 : ℝ) < Fintype.card κ := by exact_mod_cast (show 0 < Fintype.card κ by omega)
  have hkC : (Fintype.card κ : ℂ) ≠ 0 := by exact_mod_cast hkR.ne'
  have hX2 : ∀ ρ : Matrix ι ι ℂ, SuperaddPerm.IsDensity ρ →
      hsNorm (chanPhi U H ρ - (Fintype.card κ : ℂ)⁻¹ • (1 : Matrix κ κ ℂ)) ^ 2 ≤
        C ^ 2 * γ ^ 2 / (Fintype.card κ : ℝ) ^ 2 := by
    intro ρ hρ
    have h := goal1 hk U hU H hH C γ hC hγ0 h26 ρ hρ
    have h0 : 0 ≤ hsNorm (chanPhi U H ρ - (Fintype.card κ : ℂ)⁻¹ • (1 : Matrix κ κ ℂ)) :=
      Real.sqrt_nonneg _
    calc hsNorm (chanPhi U H ρ - (Fintype.card κ : ℂ)⁻¹ • (1 : Matrix κ κ ℂ)) ^ 2
        ≤ (C * γ / (Fintype.card κ : ℝ)) ^ 2 := pow_le_pow_left₀ h0 h 2
      _ = C ^ 2 * γ ^ 2 / (Fintype.card κ : ℝ) ^ 2 := by ring
  refine ⟨hX2, ?_⟩
  apply le_csInf
  · have hιR : (0 : ℝ) < Fintype.card ι := by exact_mod_cast (show 0 < Fintype.card ι by omega)
    refine ⟨_, ⟨((Fintype.card ι : ℂ))⁻¹ • (1 : Matrix ι ι ℂ), ⟨?_, ?_⟩, rfl⟩⟩
    · refine Matrix.PosSemidef.one.smul ?_
      have : ((Fintype.card ι : ℂ))⁻¹ = (((Fintype.card ι : ℝ))⁻¹ : ℝ) := by push_cast; rfl
      rw [this]; exact Complex.zero_le_real.mpr (by positivity)
    · rw [Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
      have : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast hιR.ne'
      field_simp
  · rintro b ⟨ρ, hρ, rfl⟩
    set σ := chanPhi U H ρ with hσdef
    set X := chanPhi U H ρ - (Fintype.card κ : ℂ)⁻¹ • (1 : Matrix κ κ ℂ) with hXdef
    have hσpsd : σ.PosSemidef := phi_psd U H hH0 hH1 ρ hρ
    have hσtr : σ.trace = 1 := by
      simp only [Matrix.trace, Matrix.diag, hσdef, phi_diag U hU H ρ hρ, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
      field_simp
    have hent := entropy_ge σ hσpsd hσtr
    have hσs : ∀ I J, σ J I = star (σ I J) := by
      intro I J
      have h := congrFun (congrFun hσpsd.1.eq J) I
      rw [Matrix.conjTranspose_apply] at h
      exact h.symm
    have htr2 : (σ * σ).trace.re = hsNorm σ ^ 2 := by
      rw [hs_sq]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum]
      refine Finset.sum_congr rfl (fun I _ => Finset.sum_congr rfl (fun J _ => ?_))
      rw [hσs I J, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      norm_cast
    have hsplit : hsNorm σ ^ 2 = hsNorm X ^ 2 + 1 / (Fintype.card κ : ℝ) := by
      rw [hs_sq, hs_sq]
      have hent2 : ∀ I J, ‖σ I J‖ ^ 2 = ‖X I J‖ ^ 2 +
          (if I = J then ((Fintype.card κ : ℝ))⁻¹ ^ 2 else 0) := by
        intro I J
        have hX : X I J = if I = J then 0 else (Fintype.card κ : ℂ)⁻¹ *
            (U I * H * ρ * H * (U J)ᴴ).trace := X_entry U hU H ρ hρ I J
        by_cases h : I = J
        · subst h
          rw [hX, if_pos rfl, if_pos rfl, hσdef, phi_diag U hU H ρ hρ]
          simp
        · rw [if_neg h]
          have : σ I J = X I J := by
            rw [hXdef, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, if_neg h]
            simp [hσdef]
          rw [this]; ring
      simp_rw [hent2, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp
    have hXb := hX2 ρ hρ
    have hpos : 0 < (σ * σ).trace.re := by
      rw [htr2, hsplit]
      have : 0 ≤ hsNorm X ^ 2 := sq_nonneg _
      have : 0 < 1 / (Fintype.card κ : ℝ) := by positivity
      linarith
    have hle : (σ * σ).trace.re ≤ 1 / (Fintype.card κ : ℝ) *
        (1 + C ^ 2 * γ ^ 2 / (Fintype.card κ : ℝ)) := by
      rw [htr2, hsplit]
      have e : 1 / (Fintype.card κ : ℝ) * (1 + C ^ 2 * γ ^ 2 / (Fintype.card κ : ℝ)) =
          C ^ 2 * γ ^ 2 / (Fintype.card κ : ℝ) ^ 2 + 1 / (Fintype.card κ : ℝ) := by
        field_simp
        ring
      rw [e]
      linarith
    have hpos2 : 0 < 1 + C ^ 2 * γ ^ 2 / (Fintype.card κ : ℝ) := by positivity
    calc Real.log (Fintype.card κ) - Real.log (1 + C ^ 2 * γ ^ 2 / (Fintype.card κ : ℝ))
        = -Real.log (1 / (Fintype.card κ : ℝ) * (1 + C ^ 2 * γ ^ 2 / (Fintype.card κ : ℝ))) := by
          rw [Real.log_mul (by positivity) hpos2.ne', one_div, Real.log_inv]
          ring
      _ ≤ -Real.log ((σ * σ).trace.re) := by
          apply neg_le_neg
          exact Real.log_le_log hpos hle
      _ ≤ WolfAreaLaw.entropy σ := hent
