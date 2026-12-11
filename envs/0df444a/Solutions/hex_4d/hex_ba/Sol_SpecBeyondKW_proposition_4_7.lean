-- Prove2me | solution 1 for SpecBeyondKW.proposition_4_7
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-11T16:13:52.359171+00:00
-- url     : https://prove2.me/submissions/cbec9809-d5af-411c-9931-15f88c7d2566
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_46.hex_cf.Thm_SpecBeyondKW_proposition_4_1
import Theorems.hex_31.hex_da.Thm_HKOT23_BHH_local_haar_moments

noncomputable section
open Matrix MeasureTheory MixedCloning.Optimal InnerProductSpace Equiv ProbabilityTheory
open scoped Matrix Matrix.Norms.L2Operator Kronecker ComplexConjugate ComplexOrder ENNReal ProbabilityTheory
namespace SpecBeyondKW


private theorem trace_kron_ptrace {d r : ℕ} (O : Matrix (Fin d) (Fin d) ℂ)
    (A : Matrix (Fin d × Fin r) (Fin d × Fin r) ℂ) :
    rtr ((O ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ)) * A) = rtr (O * ptrace2 A) := by
  unfold rtr
  congr 1
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kronecker_apply, ptrace2]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_eq_single z]
  · simp
  · intro y _ hy
    simp [Matrix.one_apply_ne (Ne.symm hy)]
  · simp

private theorem rtr_kron_square {d r : ℕ} (O : Matrix (Fin d) (Fin d) ℂ) :
    let K := O ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ)
    rtr (K * K) = (r : ℝ) * rtr (O * O) := by
  dsimp only
  rw [← mul_kronecker_mul, Matrix.one_mul, rtr, trace_kronecker, trace_one, Fintype.card_fin,
    Complex.mul_re, Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero, mul_comm]
  rfl

private theorem trace_submatrix_equiv {a b : Type} [Fintype a] [Fintype b]
    (e : b ≃ a) (M : Matrix a a ℂ) : (M.submatrix e e).trace = M.trace := by
  unfold Matrix.trace Matrix.diag
  exact Equiv.sum_comp e (fun i => M i i)

private theorem reindex_gpsEst {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (e : b ≃ a) (n : ℕ) (v : a → ℂ) :
    (gpsEst n v).submatrix e e = gpsEst n (v ∘ e) := by
  ext i j
  simp only [gpsEst, Matrix.submatrix_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Fintype.card_congr e, Function.comp_apply, MixedCloning.Optimal.pure]
  simp only [Matrix.one_apply, e.injective.eq_iff]

private theorem opNorm_le_of_quad {a : Type} [Fintype a] [DecidableEq a] (A : Matrix a a ℂ)
    (hA : A.IsHermitian) (h : ∀ x : a → ℂ, |expect A x| ≤ ∑ i, ‖x i‖ ^ 2) :
    opNorm A ≤ 1 := by
  let L := (Matrix.toEuclideanCLM (n := a) (𝕜 := ℂ)) A
  have hL : L.toLinearMap.IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr hA
  change ‖L‖ ≤ 1
  rw [L.norm_eq_iSup_rayleighQuotient hL]
  refine ciSup_le fun x => ?_
  by_cases hx : x = 0
  · simp [hx]
  have he : L.reApplyInnerSelf x = expect A (WithLp.ofLp x) := by
    rw [ContinuousLinearMap.reApplyInnerSelf_apply, ← inner_conj_symm, RCLike.conj_re,
      EuclideanSpace.inner_eq_star_dotProduct, ofLp_toEuclideanCLM, dotProduct_comm]
    rfl
  have hb := h (WithLp.ofLp x)
  rw [← x.norm_sq_eq, ← he] at hb
  simp only [ContinuousLinearMap.rayleighQuotient, abs_div, abs_pow, abs_norm]
  exact (div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hx))).mpr (by simpa using hb)

private theorem quad_le_of_opNorm {a : Type} [Fintype a] [DecidableEq a] (A : Matrix a a ℂ)
    (hA : opNorm A ≤ 1) (x : a → ℂ) : |expect A x| ≤ ∑ i, ‖x i‖ ^ 2 := by
  let L := (Matrix.toEuclideanCLM (n := a) (𝕜 := ℂ)) A
  let X : EuclideanSpace ℂ a := WithLp.toLp 2 x
  have he : L.reApplyInnerSelf X = expect A x := by
    rw [ContinuousLinearMap.reApplyInnerSelf_apply, ← inner_conj_symm, RCLike.conj_re,
      EuclideanSpace.inner_eq_star_dotProduct, ofLp_toEuclideanCLM, dotProduct_comm]
    rfl
  have hn : ‖L‖ ≤ 1 := hA
  rw [← he, ← show ‖X‖ ^ 2 = ∑ i, ‖x i‖ ^ 2 from X.norm_sq_eq]
  calc
    _ ≤ ‖inner ℂ (L X) X‖ := RCLike.abs_re_le_norm _
    _ ≤ ‖L X‖ * ‖X‖ := norm_inner_le_norm _ _
    _ ≤ (‖L‖ * ‖X‖) * ‖X‖ := mul_le_mul_of_nonneg_right (L.le_opNorm X) (norm_nonneg _)
    _ ≤ _ := by rw [mul_assoc, ← sq]; exact mul_le_of_le_one_left (sq_nonneg _) hn

private theorem expect_kron_one {d r : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (w : Fin d × Fin r → ℂ) :
    expect (A ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ)) w = ∑ z : Fin r, expect A (fun i => w (i,z)) := by
  unfold expect
  rw [← Complex.re_sum]
  congr 1
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Matrix.kronecker_apply, Pi.star_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun i _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single z]
  · simp
  · intro y _ hy
    simp [Matrix.one_apply_ne (Ne.symm hy)]
  · simp

private theorem opNorm_kron_one_le {d r : ℕ} (O : Matrix (Fin d) (Fin d) ℂ)
    (hOh : O.IsHermitian) (hOn : opNorm O ≤ 1) :
    opNorm (O ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ)) ≤ 1 := by
  apply opNorm_le_of_quad
  · rw [Matrix.IsHermitian, conjTranspose_kronecker, hOh.eq, conjTranspose_one]
  · intro x
    rw [expect_kron_one, Fintype.sum_prod_type, Finset.sum_comm]
    exact (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun z _ =>
      quad_le_of_opNorm O hOn (fun i => x (i,z))

private theorem opNorm_submatrix_le {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (e : b ≃ a) (A : Matrix a a ℂ) (hA : A.IsHermitian) (hAn : opNorm A ≤ 1) :
    opNorm (A.submatrix e e) ≤ 1 := by
  apply opNorm_le_of_quad _ (hA.submatrix e)
  intro x
  let y := x ∘ e.symm
  have he : expect (A.submatrix e e) x = expect A y := by
    unfold expect
    have hv := Matrix.submatrix_mulVec_equiv A x e e
    rw [hv]
    congr 1
    simp only [dotProduct, Function.comp_apply, Pi.star_apply]
    simpa [y] using Equiv.sum_comp e (fun i => star (y i) * (A *ᵥ y) i)
  rw [he]
  exact (quad_le_of_opNorm A hAn y).trans_eq (Equiv.sum_comp e (fun j => ‖y j‖ ^ 2) |>.symm.trans
    (Finset.sum_congr rfl fun j _ => by simp [y]))





private theorem submatrix_posSemidef {a b : Type} [Fintype a] [Fintype b]
    (e : b ≃ a) (A : Matrix a a ℂ) (hA : A.PosSemidef) : (A.submatrix e e).PosSemidef := by
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hA.isHermitian.submatrix e, ?_⟩
  intro x
  let y := x ∘ e.symm
  rw [Matrix.submatrix_mulVec_equiv]
  have he : star x ⬝ᵥ ((A *ᵥ y) ∘ e) = star y ⬝ᵥ (A *ᵥ y) := by
    simp only [dotProduct, Function.comp_apply, Pi.star_apply]
    simpa [y] using Equiv.sum_comp e (fun i => star (y i) * (A *ᵥ y) i)
  rw [he]
  exact hA.dotProduct_mulVec_nonneg y

private theorem ptrace2_gps_reindex {d r : ℕ} (D n : ℕ) (e : Fin D ≃ Fin d × Fin r)
    (O : Matrix (Fin d) (Fin d) ℂ) (v : Fin d × Fin r → ℂ) :
    let K := O ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ)
    let A := K.submatrix e e
    rtr (A * gpsEst n (v ∘ e)) = rtr (O * mixEst n v) := by
  dsimp only
  rw [← reindex_gpsEst e, Matrix.submatrix_mul_equiv]
  unfold rtr
  rw [trace_submatrix_equiv e]
  exact trace_kron_ptrace _ _

private theorem rtr_square_purif_reindex {d r D : ℕ} (e : Fin D ≃ Fin d × Fin r)
    (O : Matrix (Fin d) (Fin d) ℂ) (u : Fin d × Fin r → ℂ)
    (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : IsPurification ρ u) :
    let K := O ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ)
    let A := K.submatrix e e
    rtr (A * A * MixedCloning.Optimal.pure (u ∘ e)) = rtr (O * O * ρ) := by
  dsimp only
  have hP : MixedCloning.Optimal.pure (u ∘ e) = (MixedCloning.Optimal.pure u).submatrix e e := rfl
  rw [hP, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  unfold rtr
  rw [trace_submatrix_equiv e, ← mul_kronecker_mul, Matrix.one_mul]
  change rtr ((((O * O) ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ))) * MixedCloning.Optimal.pure u) = _
  rw [trace_kron_ptrace, hρ]
  rfl





private theorem submatrix_commutes_rtr_square {a b : Type} [Fintype a] [Fintype b]
    (e : b ≃ a) (A : Matrix a a ℂ) : rtr (A.submatrix e e * A.submatrix e e) = rtr (A * A) := by
  unfold rtr
  rw [Matrix.submatrix_mul_equiv, trace_submatrix_equiv e]

private theorem continuous_relabel {a : Type} [Fintype a] :
    Continuous (fun v : a → ℂ => v ∘ (Fintype.equivFin a).symm) :=
  continuous_pi fun _ => continuous_apply _

private theorem dotProduct_relabel {a : Type} [Fintype a] (u v : a → ℂ) :
    star (v ∘ (Fintype.equivFin a).symm) ⬝ᵥ (u ∘ (Fintype.equivFin a).symm) = star v ⬝ᵥ u := by
  simp only [dotProduct, Pi.star_apply, Function.comp_apply]
  exact Equiv.sum_comp (Fintype.equivFin a).symm (fun i => star (v i) * u i)

private theorem haar_relabel_column {D : ℕ} (h : 0 < D) (σ : Equiv.Perm (Fin D)) :
    (haar D).map (fun (U : Matrix.unitaryGroup (Fin D) ℂ) x => (U : Matrix (Fin D) (Fin D) ℂ) (σ x) ⟨0,h⟩) =
      (haar D).map (fun (U : Matrix.unitaryGroup (Fin D) ℂ) x => (U : Matrix (Fin D) (Fin D) ℂ) x ⟨0,h⟩) := by
  let P : Matrix.unitaryGroup (Fin D) ℂ := ⟨σ.permMatrix ℂ, by
    constructor
    · rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul,
        mul_inv_cancel, Matrix.permMatrix_one]
    · rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul,
        inv_mul_cancel, Matrix.permMatrix_one]⟩
  let F (U : Matrix.unitaryGroup (Fin D) ℂ) : Fin D → ℂ :=
    fun x => (U : Matrix (Fin D) (Fin D) ℂ) x ⟨0,h⟩
  have hF : Measurable F := (continuous_pi fun _ => continuous_subtype_val.matrix_elem _ _).measurable
  have : Measure.IsMulLeftInvariant (haar D) := by unfold haar; infer_instance
  conv_rhs => rw [← map_mul_left_eq_self (haar D) P, Measure.map_map hF (measurable_const_mul P)]
  congr 1
  funext U i
  change (U : Matrix (Fin D) (Fin D) ℂ) (σ i) ⟨0,h⟩ =
    (σ.permMatrix ℂ * (U : Matrix (Fin D) (Fin D) ℂ)) i ⟨0,h⟩
  simp [Matrix.mul_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]

private theorem unifPure_fin_column {D : ℕ} (h : 0 < D) :
    unifPure (Fin D) = (haar D).map (fun (U : Matrix.unitaryGroup (Fin D) ℂ) x => (U : Matrix (Fin D) (Fin D) ℂ) x ⟨0,h⟩) := by
  have eh : Fintype.card (Fin D) = D := Fintype.card_fin D
  let K (k : ℕ) (e : Fin D ≃ Fin k) (hk : 0 < k) :=
    (haar k).map fun (U : Matrix.unitaryGroup (Fin k) ℂ) x => (U : Matrix (Fin k) (Fin k) ℂ) (e x) ⟨0,hk⟩
  have hs (k : ℕ) (hkD : k = D) (e : Fin D ≃ Fin k) (hk : 0 < k) :
      K k e hk = (haar D).map (fun (U : Matrix.unitaryGroup (Fin D) ℂ) x => (U : Matrix (Fin D) (Fin D) ℂ) x ⟨0,h⟩) := by
    subst k
    exact haar_relabel_column h e
  rw [unifPure, dif_pos (eh.symm ▸ h)]
  refine Eq.trans ?_ (hs _ eh (Fintype.equivFin (Fin D)) (eh.symm ▸ h))
  congr 1
  funext U x
  simp [Matrix.col]

private theorem unifPure_map_relabel {a : Type} [Fintype a] (h : 0 < Fintype.card a) :
    (unifPure a).map (fun v => v ∘ (Fintype.equivFin a).symm) = unifPure (Fin (Fintype.card a)) := by
  classical
  let D := Fintype.card a
  let f := fun v : a → ℂ => v ∘ (Fintype.equivFin a).symm
  let G (U : Matrix.unitaryGroup (Fin D) ℂ) : a → ℂ :=
    fun x => (U : Matrix (Fin D) (Fin D) ℂ) (Fintype.equivFin a x) ⟨0,h⟩
  have hG : Continuous G := continuous_pi fun _ => continuous_subtype_val.matrix_elem _ _
  have h0 : unifPure a = (haar D).map G := by
    rw [unifPure, dif_pos h]
    congr 1
    funext U x
    simp [G, Matrix.col]
  change (unifPure a).map f = _
  rw [h0, Measure.map_map continuous_relabel.measurable hG.measurable, unifPure_fin_column h]
  congr 1
  funext U x
  simp [Function.comp_def, G]





private theorem map_withDensity_comp {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) {f : α → β} (hf : Measurable f) {g : β → ℝ≥0∞} (hg : Measurable g) :
    (μ.withDensity (g ∘ f)).map f = (μ.map f).withDensity g := by
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply hf hs, withDensity_apply _ (hf hs), withDensity_apply _ hs]
  rw [← lintegral_indicator (hf hs), ← lintegral_indicator hs,
    lintegral_map (hg.indicator hs) hf]
  congr 1

private theorem hayashiLaw_map_relabel {a : Type} [Fintype a] (h : 0 < Fintype.card a)
    (n : ℕ) (u : a → ℂ) :
    (hayashiLaw n u).map (fun v => v ∘ (Fintype.equivFin a).symm) =
      hayashiLaw n (u ∘ (Fintype.equivFin a).symm) := by
  let f := fun v : a → ℂ => v ∘ (Fintype.equivFin a).symm
  let g := fun v : Fin (Fintype.card a) → ℂ =>
    ENNReal.ofReal (hayashiWeight n (f u) v)
  have hfg : (fun v => ENNReal.ofReal (hayashiWeight n u v)) = g ∘ f := by
    funext v
    simp only [g, Function.comp_apply, hayashiWeight, f, Fintype.card_fin, dotProduct_relabel]
  unfold hayashiLaw
  rw [hfg, map_withDensity_comp (unifPure a) continuous_relabel.measurable,
    unifPure_map_relabel h]
  apply Measurable.ennreal_ofReal
  unfold hayashiWeight
  exact measurable_const.mul (((continuous_id.star.dotProduct continuous_const).norm.pow _).measurable)





private theorem overlap_pow_expand {a : Type} [Fintype a] (n : ℕ) (u v : a → ℂ) :
    (↑(‖star v ⬝ᵥ u‖ ^ (2 * n)) : ℂ) =
      ∑ i : Fin n → a, ∑ j : Fin n → a,
        (∏ t, u (j t) * conj (u (i t))) * tensorPower n (MixedCloning.Optimal.pure v) i j := by
  have hnorm : (↑(‖star v ⬝ᵥ u‖ ^ (2 * n)) : ℂ) =
      ((star v ⬝ᵥ u) * conj (star v ⬝ᵥ u)) ^ n := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_pow, ← pow_mul]
  rw [hnorm, mul_pow]
  have T (f : a → ℂ) : (∑ x, f x) ^ n = ∑ i : Fin n → a, ∏ t, f (i t) := by
    simpa using (Fintype.prod_sum (fun (_ : Fin n) x => f x))
  simp only [dotProduct, Pi.star_apply, Complex.star_def, map_sum, map_mul, starRingEnd_self_apply]
  rw [T, T, Finset.sum_mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.prod_mul_distrib]
  change _ = (∏ t, u (j t) * conj (u (i t))) * ∏ t, v (i t) * conj (v (j t))
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun _ _ => by ring

private theorem column_perm_sum {a : Type} [Fintype a] [DecidableEq a]
    (n : ℕ) (u : a → ℂ) (hu : IsUnitVec u) (π : Equiv.Perm (Fin n)) :
    (∑ i : Fin n → a, ∑ j : Fin n → a,
      (∏ t, u (j t) * conj (u (i t))) * permMatrix n π i j) = 1 := by
  classical
  have hu' : ∑ x, u x * conj (u x) = 1 := by
    simp_rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_sum]
    exact_mod_cast hu
  have H (i : Fin n → a) :
      (∑ j : Fin n → a, (∏ t, u (j t) * conj (u (i t))) * permMatrix n π i j) =
        ∏ t, u (i t) * conj (u (i t)) := by
    rw [Finset.sum_eq_single (i ∘ π)]
    · have hπ : i = (i ∘ π) ∘ π.symm := by ext t; simp
      unfold permMatrix
      rw [if_pos hπ, mul_one]
      simp only [Function.comp_apply, Finset.prod_mul_distrib]
      rw [Equiv.prod_comp π (fun t => u (i t))]
    · intro j _ hj
      have h : i ≠ j ∘ π.symm := fun h => hj (by rw [h]; ext t; simp)
      simp [permMatrix, h]
    · simp
  simp_rw [H]
  rw [← Fintype.prod_sum (fun (_ : Fin n) x => u x * conj (u x)), hu', Finset.prod_const_one]

private theorem slot_perm_sum {a : Type} [Fintype a] [DecidableEq a]
    (n : ℕ) (u : a → ℂ) (hu : IsUnitVec u) (x y : a) (π : Equiv.Perm (Fin (n+1))) :
    (∑ i : Fin n → a, ∑ j : Fin n → a,
      (∏ t, u (j t) * conj (u (i t))) * permMatrix (n+1) π (Fin.cons (α := fun _ => a) x i) (Fin.cons (α := fun _ => a) y j)) =
    if π 0 = 0 then (if x = y then 1 else 0) else u x * conj (u y) := by
  classical
  let normalize (v : a) : ℂ := u v * conj (u v)
  have hnorm : ∑ v, normalize v = 1 := by
    simp_rw [normalize, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_sum]
    exact_mod_cast hu
  have hm (i : Fin n → a) :
      (∑ j : Fin n → a, (∏ t, u (j t) * conj (u (i t))) *
        permMatrix (n+1) π (Fin.cons (α := fun _ => a) x i) (Fin.cons (α := fun _ => a) y j)) =
      if y = Fin.cons (α := fun _ => a) x i (π 0) then
        ∏ t : Fin n, u (Fin.cons (α := fun _ => a) x i (π t.succ)) * conj (u (i t)) else 0 := by
    let j₀ (t : Fin n) := Fin.cons (α := fun _ => a) x i (π t.succ)
    have huv (j : Fin n → a) : Fin.cons (α := fun _ => a) x i = Fin.cons (α := fun _ => a) y j ∘ π.symm ↔
        y = Fin.cons (α := fun _ => a) x i (π 0) ∧ j = j₀ := by
      constructor
      · intro h
        constructor
        · have hh := congrFun h (π 0)
          simpa using hh.symm
        · ext t
          have hh := congrFun h (π t.succ)
          simpa [j₀] using hh.symm
      · intro ⟨hy, hj⟩
        ext t
        have ht : t = π (π.symm t) := (π.apply_symm_apply t).symm
        conv_lhs => rw [ht]
        simp only [Function.comp_apply]
        refine Fin.cases ?_ (fun k => ?_) (π.symm t)
        · simpa using hy.symm
        · rw [Fin.cons_succ, hj]
    rw [Finset.sum_eq_single j₀]
    · unfold permMatrix
      by_cases h : y = Fin.cons (α := fun _ => a) x i (π 0)
      · rw [if_pos ((huv j₀).mpr ⟨h, rfl⟩), if_pos h, mul_one]
      · rw [if_neg (fun H => h ((huv j₀).mp H).1), if_neg h, mul_zero]
    · intro j _ hj
      simp [permMatrix, huv, hj]
    · simp
  simp_rw [hm]
  let p := (Equiv.Perm.decomposeFin π).1
  let e := (Equiv.Perm.decomposeFin π).2
  have hπ : Equiv.Perm.decomposeFin.symm (p, e) = π := Equiv.symm_apply_apply _ _
  have hp₀ : π 0 = p := by rw [← hπ, Equiv.Perm.decomposeFin_symm_apply_zero]
  have hpS (t : Fin n) : π t.succ = Equiv.swap 0 p (e t).succ := by rw [← hπ, Equiv.Perm.decomposeFin_symm_apply_succ]
  have hpFormula : ∀ t : Fin n, π t.succ = Equiv.swap 0 p (e t).succ := hpS
  rw [hp₀]
  revert hpFormula
  refine Fin.cases ?_ (fun k => ?_) p
  · intro hperm
    by_cases hxy : x = y
    · subst y
      have he (i : Fin n → a) : (∏ t : Fin n, u (Fin.cons (α := fun _ => a) x i (π t.succ)) * conj (u (i t))) =
          ∏ t, normalize (i t) := by
        have hv : ∏ t : Fin n, u (Fin.cons (α := fun _ => a) x i (π t.succ)) = ∏ t, u (i t) := by
          simp only [hperm, Equiv.swap_self, Equiv.refl_apply, Fin.cons_succ]
          exact Equiv.prod_comp e (fun t => u (i t))
        simp only [Finset.prod_mul_distrib, normalize, hv]
      simp only [Fin.cons_zero, ↓reduceIte, he]
      rw [← Fintype.prod_sum, hnorm, Finset.prod_const_one]
    · simp [hxy, Ne.symm hxy]
  · intro hperm
    simp only [Fin.succ_ne_zero, if_false, Fin.cons_succ]
    cases n with
    | zero => exact Fin.elim0 k
    | succ m =>
      have hprod (i : Fin (m+1) → a) (hy : y = i k) :
          (∏ t : Fin (m+1), u ((Fin.cons (α := fun _ => a) x i) (π t.succ)) * conj (u (i t))) =
            u x * conj (u y) * ∏ t, normalize (i (k.succAbove t)) := by
        simp only [hperm, Finset.prod_mul_distrib]
        rw [Equiv.prod_comp e (fun t => u (Fin.cons (α := fun _ => a) x i (Equiv.swap 0 k.succ t.succ)))]
        have hg (t : Fin (m+1)) : Fin.cons (α := fun _ => a) x i (Equiv.swap 0 k.succ t.succ) = (Function.update i k x) t := by
          by_cases ht : t = k
          · subst t
            simp [Equiv.swap_apply_right]
          · rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (by simpa using ht), Fin.cons_succ,
              Function.update_of_ne ht]
        simp_rw [hg]
        rw [Fin.prod_univ_succAbove (fun t => u (Function.update i k x t)) k,
          Fin.prod_univ_succAbove (fun t => conj (u (i t))) k, Function.update_self, ← hy]
        simp only [Function.update_of_ne (Fin.succAbove_ne _ _), normalize, Finset.prod_mul_distrib]
        ring
      have hreplace (i : Fin (m+1) → a) :
          (if y = i k then ∏ t : Fin (m+1), u ((Fin.cons (α := fun _ => a) x i) (π t.succ)) * conj (u (i t)) else 0) =
            if y = i k then u x * conj (u y) * ∏ t, normalize (i (k.succAbove t)) else 0 := by
        split_ifs with hi
        · exact hprod i hi
        · rfl
      simp_rw [hreplace]
      let E := Fin.insertNthEquiv (fun _ : Fin (m+1) => a) k
      rw [← Equiv.sum_comp E (fun i => if y = i k then
        u x * conj (u y) * ∏ t, normalize (i (k.succAbove t)) else 0)]
      simp only [E, Fin.insertNthEquiv_apply, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove,
        Fintype.sum_prod_type]
      rw [Finset.sum_eq_single y]
      · simp only [↓reduceIte, ← Finset.mul_sum, ← Fintype.prod_sum, hnorm, Finset.prod_const_one, mul_one]
      · intro v _ hv
        simp [Ne.symm hv]
      · simp





private theorem perm_weight_sum (n : ℕ) (a b : ℂ) :
    (∑ π : Equiv.Perm (Fin (n+1)), if π 0 = 0 then a else b) =
      (n.factorial : ℂ) * (a + (n : ℂ) * b) := by
  classical
  rw [← Equiv.sum_comp Equiv.Perm.decomposeFin.symm (fun π => if π 0 = 0 then a else b)]
  simp only [Equiv.Perm.decomposeFin_symm_apply_zero, Fintype.sum_prod_type, Finset.sum_const,
    Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  rw [Fin.sum_univ_succ]
  simp only [if_true, Fin.succ_ne_zero, if_false, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring

private theorem weight_normalizer {d n : ℕ} (hd : 0 < d) :
    (symDimension d n : ℂ) * (1 / (∏ j : Fin n, (d + (j : ℕ) : ℂ))) * n.factorial = 1 := by
  have hprod : (∏ j : Fin n, (d + (j : ℕ) : ℂ)) = ↑(d.ascFactorial n) := by
    rw [Nat.ascFactorial_eq_prod_range, Nat.cast_prod]
    push_cast
    exact Fin.prod_univ_eq_prod_range (fun j : ℕ => (d : ℂ) + (j : ℂ)) n
  rw [hprod, Nat.ascFactorial_eq_factorial_mul_choose', Nat.cast_mul]
  simp only [symDimension, Nat.add_comm n d]
  have hchoose : 0 < (d + n - 1).choose n := Nat.choose_pos (by omega)
  have hcn : ((d + n - 1).choose n : ℂ) ≠ 0 := by exact_mod_cast hchoose.ne'
  have hn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  field_simp





private theorem moment_overlap_next {a : Type} [Fintype a] [DecidableEq a] {μ : Measure (a → ℂ)}
    (n : ℕ) (u : a → ℂ) (hu : IsUnitVec u) (x y : a)
    (hint : ∀ i j : Fin (n+1) → a,
      Integrable (fun v => tensorPower (n+1) (MixedCloning.Optimal.pure v) i j) μ)
    (hM : ∀ i j : Fin (n+1) → a,
      (∫ v, tensorPower (n+1) (MixedCloning.Optimal.pure v) i j ∂μ) =
        (1 / (∏ k : Fin (n+1), (Fintype.card a + (k : ℕ) : ℂ))) * ∑ π, permMatrix (n+1) π i j) :
    (∫ v, (↑(‖star v ⬝ᵥ u‖ ^ (2 * n)) : ℂ) * MixedCloning.Optimal.pure v x y ∂μ) =
      (1 / (∏ k : Fin (n+1), (Fintype.card a + (k : ℕ) : ℂ))) * n.factorial *
        ((if x = y then 1 else 0) + (n : ℂ) * MixedCloning.Optimal.pure u x y) := by
  classical
  let f (i j : Fin n → a) := ∏ t, u (j t) * conj (u (i t))
  let J (v : a → ℂ) (i j : Fin n → a) := tensorPower (n+1) (MixedCloning.Optimal.pure v)
    (Fin.cons (α := fun _ => a) x i) (Fin.cons (α := fun _ => a) y j)
  have h (v : a → ℂ) : (↑(‖star v ⬝ᵥ u‖ ^ (2 * n)) : ℂ) * MixedCloning.Optimal.pure v x y =
      ∑ i, ∑ j, f i j * J v i j := by
    rw [overlap_pow_expand n u v, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [J, f, tensorPower, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    ring
  have hi (i j : Fin n → a) : Integrable (fun v => f i j * J v i j) μ :=
    (hint _ _).const_mul _
  let c := 1 / (∏ k : Fin (n+1), (Fintype.card a + (k : ℕ) : ℂ))
  simp_rw [h, integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j)),
    integral_finsetSum _ (fun j _ => hi _ j), integral_const_mul, J, hM]
  change (∑ i, ∑ j, f i j * (c * ∑ π, permMatrix (n+1) π (Fin.cons (α := fun _ => a) x i)
    (Fin.cons (α := fun _ => a) y j))) = _
  let P (π : Equiv.Perm (Fin (n+1))) (i j : Fin n → a) :=
    permMatrix (n+1) π (Fin.cons (α := fun _ => a) x i) (Fin.cons (α := fun _ => a) y j)
  change (∑ i, ∑ j, f i j * (c * ∑ π, P π i j)) = _
  have hsum (i j : Fin n → a) : f i j * (c * ∑ π, P π i j) = c * ∑ π, f i j * P π i j := by
    rw [← Finset.mul_sum, mul_left_comm]
  calc
    _ = c * ∑ i, ∑ j, ∑ π, f i j * P π i j := by
      simp_rw [hsum]
      simp only [Finset.mul_sum]
    _ = c * ∑ π, ∑ i, ∑ j, f i j * P π i j := by
      congr 1
      trans ∑ i, ∑ π, ∑ j, f i j * P π i j
      · exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
      · exact Finset.sum_comm
    _ = _ := by
      have hsumπ (π : Equiv.Perm (Fin (n+1))) :
          (∑ i, ∑ j, f i j * P π i j) = if π 0 = 0 then (if x = y then 1 else 0) else u x * conj (u y) :=
        slot_perm_sum n u hu x y π
      simp_rw [hsumπ, perm_weight_sum n, MixedCloning.Optimal.pure]
      ring





private theorem moment_overlap {a : Type} [Fintype a] [DecidableEq a] {μ : Measure (a → ℂ)}
    (n : ℕ) (u : a → ℂ) (hu : IsUnitVec u)
    (hint : ∀ i j : Fin n → a,
      Integrable (fun v => tensorPower n (MixedCloning.Optimal.pure v) i j) μ)
    (hM : ∀ i j : Fin n → a,
      (∫ v, tensorPower n (MixedCloning.Optimal.pure v) i j ∂μ) =
        (1 / (∏ k : Fin n, (Fintype.card a + (k : ℕ) : ℂ))) * ∑ π, permMatrix n π i j) :
    (∫ v, (↑(‖star v ⬝ᵥ u‖ ^ (2 * n)) : ℂ) ∂μ) =
      (1 / (∏ k : Fin n, (Fintype.card a + (k : ℕ) : ℂ))) * n.factorial := by
  classical
  let c := 1 / (∏ k : Fin n, (Fintype.card a + (k : ℕ) : ℂ))
  let f (i j : Fin n → a) := ∏ t, u (j t) * conj (u (i t))
  have h (v : a → ℂ) : (↑(‖star v ⬝ᵥ u‖ ^ (2 * n)) : ℂ) =
      ∑ i, ∑ j, f i j * tensorPower n (MixedCloning.Optimal.pure v) i j := overlap_pow_expand n u v
  have hi (i j : Fin n → a) : Integrable
      (fun v => f i j * tensorPower n (MixedCloning.Optimal.pure v) i j) μ := (hint _ _).const_mul _
  simp_rw [h, integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j)),
    integral_finsetSum _ (fun j _ => hi _ j), integral_const_mul, hM]
  change (∑ i, ∑ j, f i j * (c * ∑ π, permMatrix n π i j)) = _
  have hsum (i j : Fin n → a) : f i j * (c * ∑ π, permMatrix n π i j) =
      c * ∑ π, f i j * permMatrix n π i j := by rw [← Finset.mul_sum, mul_left_comm]
  calc
    _ = c * ∑ i, ∑ j, ∑ π, f i j * permMatrix n π i j := by
      simp_rw [hsum]
      simp only [Finset.mul_sum]
    _ = c * ∑ π, ∑ i, ∑ j, f i j * permMatrix n π i j := by
      congr 1
      trans ∑ i, ∑ π, ∑ j, f i j * permMatrix n π i j
      · exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
      · exact Finset.sum_comm
    _ = _ := by
      have hsumπ (π : Equiv.Perm (Fin n)) : (∑ i, ∑ j, f i j * permMatrix n π i j) = 1 :=
        column_perm_sum n u hu π
      simp only [hsumπ, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
        nsmul_eq_mul, mul_one, c]

private theorem weighted_gps_mean {a : Type} [Fintype a] [DecidableEq a] {μ : Measure (a → ℂ)}
    (n : ℕ) (hn : 0 < n) (hd : 0 < Fintype.card a) (u : a → ℂ) (hu : IsUnitVec u) (x y : a)
    (hHint : ∀ m (i j : Fin m → a), Integrable
      (fun v => tensorPower m (MixedCloning.Optimal.pure v) i j) μ)
    (hHM : ∀ m (i j : Fin m → a),
      (∫ v, tensorPower m (MixedCloning.Optimal.pure v) i j ∂μ) =
        (1 / (∏ k : Fin m, (Fintype.card a + (k : ℕ) : ℂ))) * ∑ π, permMatrix m π i j) :
    ∫ v, (hayashiWeight n u v : ℂ) * gpsEst n v x y ∂μ = MixedCloning.Optimal.pure u x y := by
  let D := Fintype.card a
  let W := fun v : a → ℂ => (↑(‖star v ⬝ᵥ u‖ ^ (2 * n)) : ℂ)
  let P := fun v : a → ℂ => MixedCloning.Optimal.pure v x y
  let I := (1 : Matrix a a ℂ) x y
  let f (i j : Fin n → a) := ∏ t, u (j t) * conj (u (i t))
  have hW : Integrable W μ := by
    simp_rw [W, overlap_pow_expand]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (hHint _ i j).const_mul (f i j)
  have hWP : Integrable (fun v => W v * P v) μ := by
    have he (v : a → ℂ) : W v * P v = ∑ i, ∑ j, f i j * tensorPower (n+1)
        (MixedCloning.Optimal.pure v) (Fin.cons (α := fun _ => a) x i) (Fin.cons (α := fun _ => a) y j) := by
      dsimp only [W]
      rw [overlap_pow_expand, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [f, tensorPower, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, P]
      ring
    simp_rw [he]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hHint _ _ _).const_mul _
  have he (v : a → ℂ) : (hayashiWeight n u v : ℂ) * gpsEst n v x y =
      ((symDimension D n : ℂ) * ((D + n : ℂ) / n)) * (W v * P v) -
        ((symDimension D n : ℂ) * ((n : ℂ)⁻¹ * I)) * W v := by
    simp only [hayashiWeight, gpsEst, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.ofReal_mul, Complex.ofReal_natCast, P, W, D, I]
    ring
  simp_rw [he]
  rw [integral_sub (hWP.const_mul _) (hW.const_mul _), integral_const_mul, integral_const_mul]
  have H1 := moment_overlap n u hu (hHint n) (hHM n)
  have H2 := moment_overlap_next n u hu x y (hHint (n+1)) (hHM (n+1))
  change (∫ v, W v ∂μ) = _ at H1
  change (∫ v, W v * P v ∂μ) = _ at H2
  rw [H1, H2]
  have hprod : (∏ j : Fin (n+1), (D + (j : ℕ) : ℂ)) =
      (∏ j : Fin n, (D + (j : ℕ) : ℂ)) * (D + n : ℂ) := by
    rw [Fin.prod_univ_castSucc]
    simp
  change _ = MixedCloning.Optimal.pure u x y
  rw [show (if x = y then (1 : ℂ) else 0) = I from Matrix.one_apply.symm, hprod]
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hDn : (D + n : ℂ) ≠ 0 := by exact_mod_cast (show D + n ≠ 0 by omega)
  have hP : (∏ j : Fin n, (D + (j : ℕ) : ℂ)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro j _
    exact_mod_cast (show D + j.val ≠ 0 by omega)
  have hnormal := weight_normalizer (n := n) hd
  change (symDimension D n : ℂ) * (1 / (∏ j : Fin n, (D + (j : ℕ) : ℂ))) * n.factorial = 1 at hnormal
  let K : ℂ := ∏ j : Fin n, (D + (j : ℕ) : ℂ)
  change (symDimension D n : ℂ) * (1 / K) * n.factorial = 1 at hnormal
  change (symDimension D n : ℂ) * ((D + n : ℂ) / n) *
      (1 / (K * (D + n : ℂ)) * n.factorial * (I + (n : ℂ) * MixedCloning.Optimal.pure u x y)) -
      ((symDimension D n : ℂ) * ((n : ℂ)⁻¹ * I)) * (1 / K * n.factorial) = _
  have hfactor : ∀ J : ℂ,
      (symDimension D n : ℂ) * ((D + n : ℂ) / n) * (1 / (K * (D + n : ℂ)) * n.factorial * J) =
      ((symDimension D n : ℂ) * (1 / K) * n.factorial) * (J / n) := by
    intro J
    have : K ≠ 0 := hP
    field_simp
  rw [hfactor, hnormal, one_mul, show (symDimension D n : ℂ) * ((n : ℂ)⁻¹ * I) * (1 / K * n.factorial) =
    ((symDimension D n : ℂ) * (1 / K) * n.factorial) * (I / n) by ring, hnormal, one_mul]
  field_simp
  ring





private theorem purification_dims {d r : ℕ} {ρ : Matrix (Fin d) (Fin d) ℂ}
    {ψ : Fin d × Fin r → ℂ} (hρ : QAlgorithms.IsDensityMatrix ρ) (hψ : IsPurification ρ ψ) :
    0 < d ∧ 0 < r := by
  constructor
  · by_contra! hd
    have : d = 0 := by omega
    subst d
    simpa [Matrix.trace] using hρ.2
  · by_contra! hr
    have : r = 0 := by omega
    subst r
    have hzero : ρ = 0 := by
      rw [← hψ]
      ext i j
      simp [ptrace2]
    have htrace := hρ.2
    rw [hzero, Matrix.trace_zero] at htrace
    exact zero_ne_one htrace

private theorem ptrace2_rotPurif {d r : ℕ} (U : Matrix.unitaryGroup (Fin r) ℂ)
    (ψ : Fin d × Fin r → ℂ) :
    ptrace2 (MixedCloning.Optimal.pure (rotPurif U ψ)) =
      ptrace2 (MixedCloning.Optimal.pure ψ) := by
  let V : Matrix (Fin r) (Fin r) ℂ := U
  have hU : Vᴴ * V = 1 := Unitary.coe_star_mul_self U
  ext i j
  change (∑ z, (∑ k, V z k * ψ (i,k)) * conj (∑ l, V z l * ψ (j,l))) =
    ∑ k, ψ (i,k) * conj (ψ (j,k))
  have hentry (l k : Fin r) : (∑ z, conj (V z l) * V z k) = (1 : Matrix (Fin r) (Fin r) ℂ) l k := by
    change (Vᴴ * V) l k = _
    rw [hU]
  simp only [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  calc
    _ = ∑ l, ∑ k, (∑ z, conj (V z l) * V z k) * (ψ (i,k) * conj (ψ (j,l))) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun z _ => by ring
    _ = ∑ k, ∑ l, (∑ z, conj (V z l) * V z k) * (ψ (i,k) * conj (ψ (j,l))) := Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_eq_single k]
      · rw [hentry, Matrix.one_apply_eq, one_mul]
      · intro l _ hlk
        rw [hentry, Matrix.one_apply_ne hlk, zero_mul]
      · simp

private theorem purification_unit {d r : ℕ} {ρ : Matrix (Fin d) (Fin d) ℂ}
    {ψ : Fin d × Fin r → ℂ} (hρ : QAlgorithms.IsDensityMatrix ρ) (hψ : IsPurification ρ ψ) :
    IsUnitVec ψ := by
  have h := congrArg Complex.re hρ.2
  rw [← hψ] at h
  change (∑ i : Fin d, ∑ z : Fin r, ψ (i,z) * conj (ψ (i,z))).re = _ at h
  simp only [Complex.re_sum, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq,
    Complex.one_re] at h
  rw [IsUnitVec, Fintype.sum_prod_type]
  exact h





private def firstColumn {a : Type} [Fintype a] (h : 0 < Fintype.card a)
    (U : Matrix.unitaryGroup (Fin (Fintype.card a)) ℂ) : a → ℂ :=
  fun x => (U : Matrix (Fin (Fintype.card a)) (Fin (Fintype.card a)) ℂ) (Fintype.equivFin a x) ⟨0, h⟩

private theorem continuous_firstColumn {a : Type} [Fintype a] (h : 0 < Fintype.card a) :
    Continuous (firstColumn h) :=
  continuous_pi fun _ => continuous_subtype_val.matrix_elem _ _

private theorem unifPure_eq_map_firstColumn {a : Type} [Fintype a] (h : 0 < Fintype.card a) :
    unifPure a = (haar (Fintype.card a)).map (firstColumn h) := by
  rw [unifPure, dif_pos h]
  congr 1
  funext U x
  simp [firstColumn, Matrix.col]

private theorem continuous_hayashiWeight {X a : Type} [TopologicalSpace X] [Fintype a]
    (n : ℕ) {u v : X → a → ℂ} (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun x => hayashiWeight n (u x) (v x)) := by
  unfold hayashiWeight
  exact continuous_const.mul ((hv.star.dotProduct hu).norm.pow _)

private theorem continuous_rotPurif {d r : ℕ} (ψ : Fin d × Fin r → ℂ) :
    Continuous (fun U : Matrix.unitaryGroup (Fin r) ℂ => rotPurif U ψ) := by
  apply continuous_pi
  intro i
  unfold rotPurif
  exact continuous_finsetSum _ fun j _ => (continuous_subtype_val.matrix_elem _ _).mul continuous_const

private theorem continuous_gpsEst_entry {a : Type} [Fintype a] [DecidableEq a]
    (n : ℕ) (x y : a) : Continuous (fun v : a → ℂ => gpsEst n v x y) := by
  simp only [gpsEst, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, MixedCloning.Optimal.pure]
  fun_prop

private theorem continuous_mixEst_entry {d r : ℕ} (n : ℕ) (x y : Fin d) :
    Continuous (fun v : Fin d × Fin r → ℂ => mixEst n v x y) := by
  change Continuous (fun v : Fin d × Fin r → ℂ => ∑ z : Fin r, gpsEst n v (x,z) (y,z))
  exact continuous_finsetSum _ fun z _ => continuous_gpsEst_entry n (x,z) (y,z)

private theorem weighted_gps_integrable {a : Type} [Fintype a] [DecidableEq a]
    (h : 0 < Fintype.card a) (n : ℕ) (u : a → ℂ) (x y : a) :
    Integrable (fun v => (hayashiWeight n u v : ℂ) * gpsEst n v x y) (unifPure a) := by
  rw [unifPure_eq_map_firstColumn h]
  have hc := (Complex.continuous_ofReal.comp (continuous_hayashiWeight n (u := fun _ : a → ℂ => u) continuous_const continuous_id)).mul
    (continuous_gpsEst_entry n x y)
  apply (integrable_map_measure hc.aestronglyMeasurable (continuous_firstColumn h).measurable.aemeasurable).mpr
  exact (hc.comp (continuous_firstColumn h)).integrable_of_hasCompactSupport isClosed_closure.isCompact

private theorem unitary_measure_eq (d : ℕ) :
    MixedCloning.Optimal.unitaryMeasurable d = (Subtype.instMeasurableSpace :
      MeasurableSpace (Matrix.unitaryGroup (Fin d) ℂ)) := by
  let : MeasurableSpace (Matrix.unitaryGroup (Fin d) ℂ) := Subtype.instMeasurableSpace
  have hB : BorelSpace (Matrix.unitaryGroup (Fin d) ℂ) := Subtype.borelSpace _
  exact hB.measurable_eq.symm

private theorem cast_probability {G : Type} {s t : MeasurableSpace G} (h : s = t)
    (μ : @Measure G s) (hp : @IsProbabilityMeasure G s μ) :
    @IsProbabilityMeasure G t (cast (congrArg (fun m => @Measure G m) h) μ) := by
  subst t
  exact hp

private theorem cast_invariant {G : Type} [Mul G] {s t : MeasurableSpace G} (h : s = t)
    (μ : @Measure G s) (hi : @Measure.IsMulLeftInvariant G s _ μ) :
    @Measure.IsMulLeftInvariant G t _ (cast (congrArg (fun m => @Measure G m) h) μ) := by
  subst t
  exact hi

private theorem map_cast_measure {G H : Type} [MeasurableSpace H] {s t : MeasurableSpace G}
    (h : s = t) (μ : @Measure G s) (g : G → H) :
    @Measure.map G H t _ g (cast (congrArg (fun m => @Measure G m) h) μ) =
      @Measure.map G H s _ g μ := by
  subst t
  rfl

private def normalizedHaarBasis (d : ℕ) : IncoherentPurity.Adaptive.HaarBasis d where
  law := cast (congrArg (fun m => @Measure (Matrix.unitaryGroup (Fin d) ℂ) m)
    (unitary_measure_eq d)) (haar d)
  probability := cast_probability (unitary_measure_eq d) (haar d) (haarProbability d)
  invariant U := by
    have h : Measure.IsMulLeftInvariant (haar d) := by unfold haar; infer_instance
    let μ' := cast (congrArg (fun m => @Measure (Matrix.unitaryGroup (Fin d) ℂ) m)
      (unitary_measure_eq d)) (haar d)
    let : MeasurableSpace (Matrix.unitaryGroup (Fin d) ℂ) := Subtype.instMeasurableSpace
    have : Measure.IsMulLeftInvariant μ' := cast_invariant (unitary_measure_eq d) (haar d) h
    exact map_mul_left_eq_self μ' U

private theorem transportHaarMoments
    (hHaar : ∀ {d : ℕ} (_hd : 0 < d) (H : IncoherentPurity.Adaptive.HaarBasis d) (r : ℕ),
      (∀ i j, Integrable (fun v => IncoherentPurity.Adaptive.tensorPower
        (IncoherentPurity.Adaptive.outer v) r i j) (IncoherentPurity.Adaptive.pureHaar H)) ∧
      (Matrix.of fun i j => ∫ v, IncoherentPurity.Adaptive.tensorPower (IncoherentPurity.Adaptive.outer v) r i j
        ∂IncoherentPurity.Adaptive.pureHaar H) =
        (1/(∏ j : Fin r,((d:ℝ)+(j:ℕ)))) • ∑ π : Equiv.Perm (Fin r),
          IncoherentPurity.Adaptive.permutationOp d r π)
    {a : Type} [Fintype a] (hd : 0 < Fintype.card a) (m : ℕ) (i j : Fin m → a) :
      Integrable (fun v => tensorPower m (MixedCloning.Optimal.pure v) i j) (unifPure a) ∧
      (∫ v, tensorPower m (MixedCloning.Optimal.pure v) i j ∂unifPure a) =
        (1 / (∏ k : Fin m, (Fintype.card a + (k : ℕ) : ℂ))) * ∑ π, permMatrix m π i j := by
  classical
  let D := Fintype.card a
  let e := Fintype.equivFin a
  let vMap := fun v : Fin D → ℂ => fun x : a => v (e x)
  have hvMap : Measurable vMap := measurable_pi_lambda _ fun _ => measurable_pi_apply _
  let ν := IncoherentPurity.Adaptive.pureHaar (normalizedHaarBasis D)
  have hν : unifPure a = ν.map vMap := by
    unfold ν IncoherentPurity.Adaptive.pureHaar
    rw [dif_pos hd, unifPure, dif_pos hd]
    dsimp only [normalizedHaarBasis]
    rw [map_cast_measure (unitary_measure_eq D)]
    rw [Measure.map_map hvMap]
    · congr 1
      funext U x
      simp [vMap, e, Matrix.col]
    · exact (continuous_pi fun _ => continuous_subtype_val.matrix_elem _ _).measurable
  obtain ⟨hInt, hEq⟩ := hHaar hd (normalizedHaarBasis D) m
  have hf (v : Fin D → ℂ) : tensorPower m (MixedCloning.Optimal.pure (vMap v)) i j =
      IncoherentPurity.Adaptive.tensorPower (IncoherentPurity.Adaptive.outer v) m (e ∘ i) (e ∘ j) := rfl
  have hm : Measurable (fun v : a → ℂ => tensorPower m (MixedCloning.Optimal.pure v) i j) := by
    simp only [tensorPower, MixedCloning.Optimal.pure]
    fun_prop
  rw [hν]
  refine ⟨(integrable_map_measure hm.aestronglyMeasurable hvMap.aemeasurable).mpr ?_, ?_⟩
  · change Integrable (fun v => tensorPower m (MixedCloning.Optimal.pure (vMap v)) i j) ν
    simp_rw [hf]
    exact hInt (e ∘ i) (e ∘ j)
  · rw [integral_map hvMap.aemeasurable hm.aestronglyMeasurable]
    simp_rw [hf]
    have hentry := congrFun (congrFun hEq (e ∘ i)) (e ∘ j)
    simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.sum_apply, Complex.real_smul,
      Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_prod, Complex.ofReal_add,
      Complex.ofReal_natCast] at hentry
    rw [hentry]
    congr 1
    refine Finset.sum_congr rfl fun π _ => ?_
    have hperm : (e ∘ i) = (e ∘ j) ∘ π.symm ↔ i = j ∘ π.symm := by
      constructor
      · intro h
        funext t
        exact e.injective (congrFun h t)
      · rintro rfl
        rfl
    simp [IncoherentPurity.Adaptive.permutationOp, permMatrix, hperm]





private theorem isSubGamma_map_iff {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) {f : α → β} (hf : Measurable f) {X : β → ℝ} (hX : Measurable X) (v c : ℝ) :
    IsSubGamma (μ.map f) X v c ↔ IsSubGamma μ (X ∘ f) v c := by
  have hmean : (∫ x, X x ∂μ.map f) = ∫ x, (X ∘ f) x ∂μ :=
    integral_map hf.aemeasurable hX.aestronglyMeasurable
  unfold IsSubGamma
  rw [Measure.isProbabilityMeasure_map_iff hf.aemeasurable,
    integrable_map_measure hX.aestronglyMeasurable hf.aemeasurable, hmean]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply forall_congr'
  intro t
  apply imp_congr_right
  intro _
  have hm : Measurable (fun x => Real.exp (t * (X x - ∫ x, (X ∘ f) x ∂μ))) :=
    (measurable_const.mul (hX.sub measurable_const)).exp
  rw [integrable_map_measure hm.aestronglyMeasurable hf.aemeasurable,
    integral_map hf.aemeasurable hm.aestronglyMeasurable]
  rfl

private theorem isSubGamma_compProd {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [IsProbabilityMeasure μ] (κ : Kernel α β) [IsMarkovKernel κ]
    {X : β → ℝ} (hX : Measurable X) {v c m : ℝ}
    (hsub : ∀ a, IsSubGamma (κ a) X v c) (hmean : ∀ a, ∫ x, X x ∂κ a = m)
    (hInt : Integrable (fun p : α × β => X p.2) (μ ⊗ₘ κ)) :
    IsSubGamma (μ ⊗ₘ κ) (fun p => X p.2) v c := by
  refine ⟨inferInstance, hInt, fun t ht => ?_⟩
  have he : (∫ p, X p.2 ∂(μ ⊗ₘ κ)) = m := by
    rw [Measure.integral_compProd hInt]
    simp_rw [hmean, integral_const, probReal_univ, one_smul]
  rw [he]
  let g : β → ℝ := fun x => Real.exp (t * (X x - m))
  let B := Real.exp (v * t^2 / (2 * (1 - c * |t|)))
  have hg : Measurable g := (measurable_const.mul (hX.sub measurable_const)).exp
  have hbound (a : α) : Integrable g (κ a) ∧ (∫ x, g x ∂κ a) ≤ B := by
    have h := (hsub a).2.2 t ht
    rw [hmean a] at h
    exact h
  have hnorm (a : α) : (∫ x, ‖g x‖ ∂κ a) = ∫ x, g x ∂κ a := by
    simp only [g, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
  have hnon (a : α) : 0 ≤ ∫ x, ‖g x‖ ∂κ a := integral_nonneg fun _ => norm_nonneg _
  have hmeasNorm : Measurable (fun a => ∫ x, ‖g x‖ ∂κ a) := (hg.norm.stronglyMeasurable.integral_kernel).measurable
  have hcomp : Integrable (fun p : α × β => g p.2) (μ ⊗ₘ κ) := by
    apply (Measure.integrable_compProd_iff (hg.comp measurable_snd).aestronglyMeasurable).mpr
    refine ⟨Filter.Eventually.of_forall fun a => (hbound a).1, ?_⟩
    exact (integrable_const B).mono' hmeasNorm.aestronglyMeasurable <| Filter.Eventually.of_forall fun a => by
      change |∫ x, ‖g x‖ ∂κ a| ≤ B
      rw [abs_of_nonneg (hnon a), hnorm]
      exact (hbound a).2
  refine ⟨hcomp, ?_⟩
  change (∫ p, g p.2 ∂(μ ⊗ₘ κ)) ≤ B
  rw [Measure.integral_compProd hcomp]
  have hint : Integrable (fun a => ∫ x, g x ∂κ a) μ := hcomp.integral_compProd
  calc
    _ ≤ ∫ _a : α, B ∂μ := integral_mono hint (integrable_const _) fun a => (hbound a).2
    _ = _ := by simp [probReal_univ]



private theorem weighted_gps_unbiased {a : Type} [Fintype a] [DecidableEq a]
    (hD : 0 < Fintype.card a) (n : ℕ) (hn : 0 < n) (u : a → ℂ) (hu : IsUnitVec u) (x y : a) :
    (∫ v, (hayashiWeight n u v : ℂ) * gpsEst n v x y ∂unifPure a) =
      MixedCloning.Optimal.pure u x y := by
  have hM := transportHaarMoments @HKOT23.BHH.local_haar_moments hD
  exact weighted_gps_mean n hn hD u hu x y (fun m i j => (hM m i j).1) (fun m i j => (hM m i j).2)

private theorem hayashi_mean_rtr {a : Type} [Fintype a] [DecidableEq a]
    (hD : 0 < Fintype.card a) (n : ℕ) (hn : 0 < n) (u : a → ℂ) (hu : IsUnitVec u)
    (A : Matrix a a ℂ) :
    (∫ v, rtr (A * gpsEst n v) ∂hayashiLaw n u) = rtr (A * MixedCloning.Optimal.pure u) := by
  have hc : Continuous (fun v => hayashiWeight n u v) :=
    continuous_hayashiWeight n (u := fun _ : a → ℂ => u) continuous_const continuous_id
  have hpos (v) : 0 ≤ hayashiWeight n u v := by unfold hayashiWeight; positivity
  let μ := unifPure a
  let J : a → a → (a → ℂ) → ℂ := fun i j v =>
    A i j * ((hayashiWeight n u v : ℂ) * gpsEst n v j i)
  have hInt (i j) : Integrable (J i j) μ := (weighted_gps_integrable hD n u j i).const_mul _
  unfold hayashiLaw
  rw [integral_withDensity_eq_integral_toReal_smul hc.measurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (hpos _), smul_eq_mul]
  have htrace (v : a → ℂ) : hayashiWeight n u v * rtr (A * gpsEst n v) =
      RCLike.re (∑ i, ∑ j, J i j v) := by
    change _ = (∑ i, ∑ j, J i j v).re
    simp only [rtr, Matrix.trace, Matrix.diag, Matrix.mul_apply, J]
    rw [← show ((hayashiWeight n u v : ℂ) * (∑ i : a, ∑ j : a, A i j * gpsEst n v j i)).re =
      hayashiWeight n u v * (∑ i : a, ∑ j : a, A i j * gpsEst n v j i).re by
      simp [Complex.mul_re]]
    congr 1
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp_rw [htrace]
  change (∫ p, RCLike.re (∑ i, ∑ j, J i j p) ∂μ) = _
  rw [integral_re (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hInt i j),
    integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hInt i j)]
  apply congrArg Complex.re
  change (∑ i : a, ∫ p, ∑ j : a, J i j p ∂μ) = ∑ i : a, ∑ j : a, A i j * MixedCloning.Optimal.pure u j i
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hInt i j)]
  exact Finset.sum_congr rfl fun j _ => by
    change (∫ p, A i j * ((hayashiWeight n u p : ℂ) * gpsEst n p j i) ∂μ) = _
    rw [integral_const_mul, weighted_gps_unbiased hD n hn u hu]

private theorem conditional_subgamma {d r n : ℕ} (hn : 0 < n) (hD : 0 < Fintype.card (Fin d × Fin r))
    (O : Matrix (Fin d) (Fin d) ℂ) (hOh : O.IsHermitian) (hOn : opNorm O ≤ 1)
    (u : Fin d × Fin r → ℂ) (hu : IsUnitVec u) (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : IsPurification ρ u) :
    let X := fun v => rtr (O * mixEst n v)
    let p := (2 * r * rtr (O * O) + 4 * n * rtr (O * O * ρ)) / (n : ℝ)^2
    (O.PosSemidef → IsSubGamma (hayashiLaw n u) X p (1/n : ℝ)) ∧
    IsSubGamma (hayashiLaw n u) X (2 * p) (2 * (1/n : ℝ)) := by
  let a := Fin d × Fin r
  let D := Fintype.card a
  let e := (Fintype.equivFin a).symm
  let f := fun v : a → ℂ => v ∘ e
  let K := O ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ)
  let B := K.submatrix e e
  have hKh : K.IsHermitian := by
    unfold K Matrix.IsHermitian
    rw [conjTranspose_kronecker, hOh.eq, conjTranspose_one]
  have hBh : B.IsHermitian := hKh.submatrix e
  have hBn : opNorm B ≤ 1 := opNorm_submatrix_le e K hKh (opNorm_kron_one_le O hOh hOn)
  have hBu : IsUnitVec (f u) := by
    unfold IsUnitVec at hu ⊢
    exact (Equiv.sum_comp e (fun i => ‖u i‖ ^ 2)).trans hu
  let Y := fun v : Fin D → ℂ => rtr (B * gpsEst n v)
  have hY : Measurable Y := (Complex.continuous_re.comp
    ((continuous_const.matrix_mul (continuous_matrix fun i j => continuous_gpsEst_entry n i j)).matrix_trace)).measurable
  have hYX : Y ∘ f = fun v => rtr (O * mixEst n v) := by
    funext v
    exact ptrace2_gps_reindex D n e O v
  have hlaw : (hayashiLaw n u).map f = hayashiLaw n (f u) := hayashiLaw_map_relabel hD n u
  have htr : rtr (B * B) = (r : ℝ) * rtr (O * O) :=
    (submatrix_commutes_rtr_square e K).trans (rtr_kron_square O)
  have htρ : rtr (B * B * MixedCloning.Optimal.pure (f u)) = rtr (O * O * ρ) :=
    rtr_square_purif_reindex e O u ρ hρ
  have hv : (2 * rtr (B * B) + 4 * n * rtr (B * B * MixedCloning.Optimal.pure (f u))) / (n : ℝ)^2 =
      (2 * r * rtr (O * O) + 4 * n * rtr (O * O * ρ)) / (n : ℝ)^2 := by rw [htr, htρ]; ring
  have htransfer (v c : ℝ) (hh : IsSubGamma (hayashiLaw n (f u)) Y v c) :
      IsSubGamma (hayashiLaw n u) (fun v => rtr (O * mixEst n v)) v c := by
    rw [← hYX]
    apply (isSubGamma_map_iff _ continuous_relabel.measurable hY _ _).mp
    rw [hlaw]
    exact hh
  obtain ⟨hp, hh⟩ := proposition_4_1 D n hD hn (f u) hBu B hBn
  constructor
  · intro hO
    have hBp : B.PosSemidef := submatrix_posSemidef e K (hO.kronecker (Matrix.PosSemidef.one))
    exact htransfer _ _ (hv ▸ hp hBp)
  · exact htransfer _ _ (by rw [← hv]; exact hh hBh)

private theorem conditional_rtr_mean {d r n : ℕ} (hn : 0 < n)
    (hD : 0 < Fintype.card (Fin d × Fin r)) (O : Matrix (Fin d) (Fin d) ℂ)
    (u : Fin d × Fin r → ℂ) (hu : IsUnitVec u) (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : IsPurification ρ u) :
    (∫ v, rtr (O * mixEst n v) ∂hayashiLaw n u) = rtr (O * ρ) := by
  let K := O ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ)
  have h := hayashi_mean_rtr hD n hn u hu K
  have e (A : Matrix (Fin d × Fin r) (Fin d × Fin r) ℂ) :
      rtr (K * A) = rtr (O * ptrace2 A) := trace_kron_ptrace O A
  simp_rw [e] at h
  unfold mixEst
  rwa [hρ] at h

private theorem mixJoint_integrable_of_continuous {d r : ℕ} (n : ℕ)
    (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : QAlgorithms.IsDensityMatrix ρ)
    (ψ : Fin d × Fin r → ℂ) (hψ : IsPurification ρ ψ)
    (f : (Fin d × Fin r → ℂ) → ℝ) (hf : Continuous f) :
    Integrable (fun p => f p.2) (mixJoint d r n ψ) := by
  let a := Fin d × Fin r
  let c : Matrix.unitaryGroup (Fin r) ℂ × (a → ℂ) → ℝ :=
    fun p => hayashiWeight n (rotPurif p.1 ψ) p.2
  let μ := haar r
  let ν := unifPure a
  let F : Matrix.unitaryGroup (Fin r) ℂ × (a → ℂ) → ℝ := fun p => f p.2
  have hdim : 0 < Fintype.card a := by
    obtain ⟨hd, hr⟩ := purification_dims hρ hψ
    simp only [a, Fintype.card_prod, Fintype.card_fin]
    exact Nat.mul_pos hd hr
  have hc : Continuous c := continuous_hayashiWeight n ((continuous_rotPurif ψ).comp continuous_fst) continuous_snd
  have hF : Continuous F := hf.comp continuous_snd
  have hcpos (p) : 0 ≤ c p := by unfold c hayashiWeight; positivity
  change Integrable F ((μ.prod ν).withDensity fun p => ENNReal.ofReal (c p))
  have hc' : Measurable (fun p => ENNReal.ofReal (c p)) := hc.measurable.ennreal_ofReal
  rw [integrable_withDensity_iff_integrable_smul₀' hc'.aemeasurable
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (hcpos _), smul_eq_mul]
  have hF' : Continuous (fun p => c p * F p) := hc.mul hF
  have hprod : μ.prod ν = ((haar r).prod (haar (Fintype.card a))).map
      (Prod.map (id : Matrix.unitaryGroup (Fin r) ℂ → _) (firstColumn hdim)) := by
    rw [← Measure.map_prod_map _ _ measurable_id (continuous_firstColumn hdim).measurable,
      Measure.map_id, ← unifPure_eq_map_firstColumn hdim]
  rw [hprod]
  have hmap : Continuous (Prod.map (id : Matrix.unitaryGroup (Fin r) ℂ → _) (firstColumn hdim)) :=
    continuous_id.prodMap (continuous_firstColumn hdim)
  have hm : Measurable (Prod.map (id : Matrix.unitaryGroup (Fin r) ℂ → _) (firstColumn hdim)) :=
    measurable_id.prodMap (continuous_firstColumn hdim).measurable
  apply (integrable_map_measure hF'.aestronglyMeasurable hm.aemeasurable).mpr
  have hcont := (hF'.comp hmap).norm
  obtain ⟨B, hB⟩ := isCompact_univ.bddAbove_image hcont.continuousOn
  exact (integrable_const B).mono' (hF'.measurable.comp hm).aestronglyMeasurable <|
    Filter.Eventually.of_forall fun x => hB ⟨x, Set.mem_univ _, rfl⟩


end SpecBeyondKW

open SpecBeyondKW

set_option maxHeartbeats 500000 in
theorem solution (d r n : ℕ) (hn : 0 < n) (_hrd : r ≤ d) (ρ : Matrix (Fin d) (Fin d) ℂ)
    (hρ : QAlgorithms.IsDensityMatrix ρ) (ψ₀ : Fin d × Fin r → ℂ) (hψ₀ : IsPurification ρ ψ₀)
    (O : Matrix (Fin d) (Fin d) ℂ) (hOn : opNorm O ≤ 1) :
    let vpar : ℝ := (2 * r * rtr (O * O) + 4 * n * rtr (O * O * ρ)) / (n : ℝ)^2
    let c : ℝ := 1 / (n : ℝ)
    (O.PosSemidef → IsSubGamma (mixJoint d r n ψ₀) (fun p => rtr (O * mixEst n p.2)) vpar c) ∧
      (O.IsHermitian → IsSubGamma (mixJoint d r n ψ₀) (fun p => rtr (O * mixEst n p.2)) (2 * vpar) (2 * c)) := by
  let a := Fin d × Fin r
  let G := Matrix.unitaryGroup (Fin r) ℂ
  let ν := unifPure a
  let ϕ (U : G) (v : a → ℂ) := ENNReal.ofReal (hayashiWeight n (rotPurif U ψ₀) v)
  let κ : Kernel G (a → ℂ) := (Kernel.const G ν).withDensity ϕ
  let X := fun v : a → ℂ => rtr (O * mixEst n v)
  have hcontX : Continuous X := (Complex.continuous_re.comp
    ((continuous_const.matrix_mul (continuous_matrix fun i j => continuous_mixEst_entry n i j)).matrix_trace))
  have hϕ : Measurable (Function.uncurry ϕ) :=
    (continuous_hayashiWeight n ((continuous_rotPurif ψ₀).comp continuous_fst) continuous_snd).measurable.ennreal_ofReal
  have hκ (U : G) : κ U = hayashiLaw n (rotPurif U ψ₀) := by
    unfold κ hayashiLaw
    rw [Kernel.withDensity_apply _ hϕ, Kernel.const_apply]
  have hpdf (U : G) : IsPurification ρ (rotPurif U ψ₀) := (ptrace2_rotPurif U ψ₀).trans hψ₀
  have hD : 0 < Fintype.card a := by
    obtain ⟨hd, hr⟩ := purification_dims hρ hψ₀
    simp only [a, Fintype.card_prod, Fintype.card_fin]
    exact Nat.mul_pos hd hr
  have hcond (hOh : O.IsHermitian) (U : G) :=
    conditional_subgamma hn hD O hOh hOn _ (purification_unit hρ (hpdf U)) ρ (hpdf U)
  have hmean (U : G) : (∫ v, X v ∂κ U) = rtr (O * ρ) := by
    rw [hκ]
    exact conditional_rtr_mean hn hD O _ (purification_unit hρ (hpdf U)) ρ (hpdf U)
  have hInt : Integrable (fun p => X p.2) (mixJoint d r n ψ₀) :=
    mixJoint_integrable_of_continuous n ρ hρ ψ₀ hψ₀ X hcontX
  have htransfer (hOh : O.IsHermitian) (v c : ℝ) (hsub : ∀ U : G,
      IsSubGamma (hayashiLaw n (rotPurif U ψ₀)) X v c) :
      IsSubGamma (mixJoint d r n ψ₀) (fun p => X p.2) v c := by
    have : IsMarkovKernel κ := ⟨fun U => by rw [hκ]; exact (hcond hOh U).2.1⟩
    have hJoint : (haar r) ⊗ₘ κ = mixJoint d r n ψ₀ := by
      unfold κ
      rw [Measure.compProd_withDensity hϕ, Measure.compProd_const]
      rfl
    rw [← hJoint] at hInt ⊢
    apply isSubGamma_compProd (haar r) κ hcontX.measurable _ hmean hInt
    intro U
    rw [hκ]
    exact hsub U
  constructor
  · intro hOp
    exact htransfer hOp.isHermitian _ _ fun U => (hcond hOp.isHermitian U).1 hOp
  · intro hOh
    exact htransfer hOh _ _ fun U => (hcond hOh U).2
