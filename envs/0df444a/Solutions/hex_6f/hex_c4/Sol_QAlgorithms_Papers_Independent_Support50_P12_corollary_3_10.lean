-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Support50.P12.corollary_3_10
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T08:14:04.848485+00:00
-- url     : https://prove2.me/submissions/541165b5-dc28-4eae-88be-283798f294de

import Definitions.hex_f9.hex_f1.Def_QAlgorithms_Papers_Independent_Support50_P12

noncomputable section

open Filter Set
open QAlgorithms.Papers.Independent.Information100.P60 (Mat)
open QAlgorithms.Papers.Independent.Information100.P30 (MatrixMap)
open QAlgorithms.Papers.Independent.Dependency50.P21 (channelAdjoint)
open QAlgorithms.Papers.Independent.Dependency50.P28 renaming LE → MatrixLE
open QAlgorithms.Papers.Independent.Support50.P12
open scoped BigOperators Matrix ComplexConjugate ComplexOrder ENNReal Topology
  MatrixOrder Matrix.Norms.L2Operator

variable {I : Type} [Fintype I] [DecidableEq I]

private theorem cor310_unital (A : Alg I) (g : MatrixMap I I)
    (hc : AlgebraExtension A A g) (hg : SchwarzBound A g 1) (alpha : Mat I →ₗ[ℂ] ℂ)
    (ha : ∀ X ∈ A, X.PosSemidef → X ≠ 0 → 0 < (alpha X).re ∧ (alpha X).im = 0)
    (hinv : ∀ X ∈ A, alpha (g X) = alpha X) : g 1 = 1 := by
  have hp := hg.2.1 1 A.one_mem Matrix.PosSemidef.one
  have hsq : (g 1)ᴴ * g 1 ≤ g 1 := by
    simpa [MatrixLE, Matrix.le_iff] using hg.2.2 1 A.one_mem
  have hn := CStarAlgebra.norm_le_norm_of_nonneg_of_le
    (Matrix.posSemidef_conjTranspose_mul_self (g 1)).nonneg hsq
  rw [Matrix.l2_opNorm_conjTranspose_mul_self] at hn
  have hle : g 1 ≤ 1 := (CStarAlgebra.norm_le_one_iff_of_nonneg _ hp.nonneg).mp (by
    nlinarith [norm_nonneg (g (1 : Mat I))])
  suffices 1 - g 1 = 0 from (sub_eq_zero.mp this).symm
  by_contra hnz
  have h := (ha _ (A.sub_mem A.one_mem (hc.1 1)) (Matrix.le_iff.mp hle) hnz).1
  rw [map_sub, hinv _ A.one_mem, sub_self, Complex.zero_re] at h
  exact (lt_irrefl 0) h

private theorem cor310_norms [Nonempty I] (A : Alg I) (g : MatrixMap I I)
    (hg : SchwarzBound A g 1) (hu : g 1 = 1) : snorm A g = 1 ∧ pnorm g = 1 := by
  classical
  constructor
  · apply le_antisymm
    · exact sInf_le ⟨1, hg, ENNReal.ofReal_one.symm⟩
    · apply le_sInf
      rintro _ ⟨r, hr, rfl⟩
      rw [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff hr.1]
      have h : (((r - 1 : ℝ) : ℂ) • (1 : Mat I)).PosSemidef := by
        simpa [MatrixLE, hu, sub_smul] using hr.2.2 1 A.one_mem
      obtain ⟨i⟩ := ‹Nonempty I›
      have hi := h.diag_nonneg (i := i)
      exact_mod_cast (show (1 : ℂ) ≤ (r : ℂ) by simpa [Matrix.one_apply] using hi)
  · unfold pnorm
    rw [hu, Matrix.conjTranspose_one, one_mul]
    have hval (v : I → ℂ) :
        (∑ j, conj (v j) * ((1 : Mat I) *ᵥ v) j).re = ∑ j, ‖v j‖ ^ 2 := by
      simp only [Matrix.one_mulVec, Complex.re_sum, mul_comm (conj (_ : ℂ)), Complex.mul_conj,
        Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    simp_rw [hval]
    have hset : {x : ℝ | ∃ v : I → ℂ, ∑ j, ‖v j‖ ^ 2 = 1 ∧
        x = ∑ j, ‖v j‖ ^ 2} = {1} := by
      ext x
      simp only [mem_ofPred_eq, mem_singleton_iff]
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact hv
      · rintro rfl
        obtain ⟨i⟩ := ‹Nonempty I›
        have h : ∑ j, ‖(Pi.single i (1 : ℂ) : I → ℂ) j‖ ^ 2 = 1 := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hj
            simp [hj]
          · simp
        exact ⟨Pi.single i 1, h, h.symm⟩
    rw [hset, csSup_singleton, Real.sqrt_one]

private theorem cor310_mono (A : Alg I) (g : MatrixMap I I)
    (hp : PositiveOnConcreteAlgebra A g) {X Y : Mat I} (hx : X ∈ A) (hy : Y ∈ A)
    (h : X ≤ Y) : g X ≤ g Y := by
  rw [Matrix.le_iff, ← map_sub]
  exact hp _ (A.sub_mem hy hx) (Matrix.le_iff.mp h)

private theorem cor310_contract (A : Alg I) (g : MatrixMap I I)
    (hg : SchwarzBound A g 1) (hu : g 1 = 1) (X : Mat I) (hx : X ∈ A) : ‖g X‖ ≤ ‖X‖ := by
  have hxstar : Xᴴ * X ∈ A := A.mul_mem (A.star_mem' hx) hx
  have hs : (g X)ᴴ * g X ≤ g (Xᴴ * X) := by
    simpa [MatrixLE, Matrix.le_iff] using hg.2.2 X hx
  have hupper : Xᴴ * X ≤ (algebraMap ℝ (Mat I)) (‖X‖ ^ 2) :=
    CStarAlgebra.star_mul_le_algebraMap_norm_sq
  have hscalar (r : ℝ) : (algebraMap ℝ (Mat I)) r = (r : ℂ) • (1 : Mat I) := by
    rw [Algebra.algebraMap_eq_smul_one, Complex.coe_smul]
  rw [hscalar] at hupper
  have hle := hs.trans (cor310_mono A g hg.2.1 hxstar (A.smul_mem A.one_mem _) hupper)
  rw [map_smul, hu, ← hscalar] at hle
  have hnorm := (CStarAlgebra.norm_le_iff_le_algebraMap _ (sq_nonneg ‖X‖)
    (Matrix.posSemidef_conjTranspose_mul_self (g X)).nonneg).mpr hle
  rw [Matrix.l2_opNorm_conjTranspose_mul_self, ← sq] at hnorm
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hnorm

private theorem cor310_map_star (A : Alg I) (g : MatrixMap I I)
    (hp : PositiveOnConcreteAlgebra A g) (hu : g 1 = 1) (X : Mat I) (hx : X ∈ A) :
    g Xᴴ = (g X)ᴴ := by
  have hself (Y : Mat I) (hy : Y ∈ A) (hY : Yᴴ = Y) : (g Y)ᴴ = g Y := by
    let r : ℂ := (‖Y‖ : ℂ)
    have hr : star r = r := Complex.conj_ofReal _
    have hle := IsSelfAdjoint.neg_algebraMap_norm_le_self (A := Mat I) (a := Y) hY
    rw [Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul, neg_le_iff_add_nonneg', Matrix.le_iff, sub_zero] at hle
    have h := (hp (Y + r • 1) (A.add_mem hy (A.smul_mem A.one_mem r))
      (by simpa only [r, add_comm] using hle)).isHermitian.eq
    rw [map_add, map_smul, hu, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hr,
      Matrix.conjTranspose_one] at h
    exact add_right_cancel h
  have hplus := hself (X + Xᴴ) (A.add_mem hx (A.star_mem' hx)) (by
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm])
  have him := hself (Complex.I • (X - Xᴴ)) (A.smul_mem (A.sub_mem hx (A.star_mem' hx)) _) (by
    simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_conjTranspose, Complex.star_def, Complex.conj_I, neg_smul, ← smul_neg, neg_sub])
  simp only [map_add, Matrix.conjTranspose_add] at hplus
  simp only [map_smul, map_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
    Complex.star_def, Complex.conj_I, neg_smul, ← smul_neg, neg_sub] at him
  have hminus := smul_right_injective (Mat I) Complex.I_ne_zero him
  symm
  apply smul_right_injective (Mat I) (show (2 : ℂ) ≠ 0 by norm_num)
  calc
    (2 : ℂ) • (g X)ᴴ = ((g X)ᴴ + (g Xᴴ)ᴴ) - ((g Xᴴ)ᴴ - (g X)ᴴ) := by
      rw [two_smul]; abel
    _ = (2 : ℂ) • g Xᴴ := by rw [hplus, hminus, two_smul]; abel

private def cor310_defect (g : MatrixMap I I) (X Y : Mat I) : Mat I :=
  g (Xᴴ * Y) - (g X)ᴴ * g Y

private theorem cor310_defect_add_left (g : MatrixMap I I) (X Y Z : Mat I) :
    cor310_defect g (X + Y) Z = cor310_defect g X Z + cor310_defect g Y Z := by
  simp only [cor310_defect, Matrix.conjTranspose_add, add_mul, map_add]
  abel

private theorem cor310_defect_add_right (g : MatrixMap I I) (X Y Z : Mat I) :
    cor310_defect g X (Y + Z) = cor310_defect g X Y + cor310_defect g X Z := by
  simp only [cor310_defect, mul_add, map_add]
  abel

private theorem cor310_defect_smul_left (g : MatrixMap I I) (c : ℂ) (X Y : Mat I) :
    cor310_defect g (c • X) Y = star c • cor310_defect g X Y := by
  simp only [cor310_defect, map_smul, Matrix.conjTranspose_smul, smul_mul_assoc, smul_sub]

private theorem cor310_defect_smul_right (g : MatrixMap I I) (c : ℂ) (X Y : Mat I) :
    cor310_defect g X (c • Y) = c • cor310_defect g X Y := by
  simp only [cor310_defect, map_smul, mul_smul_comm, smul_sub]

/-- A zero diagonal of the Schwarz defect forces the corresponding mixed terms to vanish. -/
private theorem cor310_defect_eq_zero (A : Alg I) (g : MatrixMap I I)
    (hg : SchwarzBound A g 1) {X Y : Mat I} (hx : X ∈ A) (hy : Y ∈ A)
    (hxx : cor310_defect g X X = 0) : cor310_defect g X Y = 0 := by
  let D := cor310_defect g
  have hpos (W : Mat I) (hw : W ∈ A) : 0 ≤ D W W := by
    rw [Matrix.nonneg_iff_posSemidef]
    simpa only [D, cor310_defect, MatrixLE, Complex.ofReal_one, one_smul] using hg.2.2 W hw
  have hsum (Z : Mat I) (hz : Z ∈ A) : 0 ≤ D X Z + D Z X := by
    let f : ℝ → Mat I := fun t => (D X Z + D Z X) + t • D Z Z
    have hclosed : IsClosed (Ici (0 : Mat I)) := isClosed_Ici
    have hcont : Continuous f := by
      exact continuous_const.add (continuous_id.smul continuous_const)
    have htend : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (D X Z + D Z X)) := by
      simpa only [f, zero_smul, add_zero] using (hcont.continuousWithinAt.tendsto :
        Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (f 0)))
    apply hclosed.mem_of_tendsto htend
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    have hn := hpos (X + (t : ℂ) • Z) (A.add_mem hx (A.smul_mem hz _))
    have hexp : D (X + (t : ℂ) • Z) (X + (t : ℂ) • Z) = t • f t := by
      simp only [D, f, cor310_defect_add_left, cor310_defect_add_right, cor310_defect_smul_left,
        cor310_defect_smul_right, Complex.star_def, Complex.conj_ofReal, hxx, zero_add,
        smul_add]
      simp only [Complex.coe_smul]
      abel
    rw [hexp] at hn
    exact nonneg_of_smul_nonneg_of_pos_left hn ht'
  have hcross (Z : Mat I) (hz : Z ∈ A) : D X Z + D Z X = 0 := by
    apply le_antisymm _ (hsum Z hz)
    have h := hsum ((-1 : ℂ) • Z) (A.smul_mem hz _)
    change 0 ≤ cor310_defect g X ((-1 : ℂ) • Z) + cor310_defect g ((-1 : ℂ) • Z) X at h
    rw [cor310_defect_smul_left, cor310_defect_smul_right, star_neg, star_one,
      neg_one_smul, neg_one_smul, ← neg_add, neg_nonneg] at h
    exact h
  have heq : D X Y = D Y X := by
    have h := hcross (Complex.I • Y) (A.smul_mem hy _)
    have h' : Complex.I • (D X Y - D Y X) = 0 := by
      simpa only [D, cor310_defect_smul_left, cor310_defect_smul_right, Complex.star_def,
        Complex.conj_I, neg_smul, smul_sub, sub_eq_add_neg, smul_add, smul_neg] using h
    exact sub_eq_zero.mp ((smul_eq_zero.mp h').resolve_left Complex.I_ne_zero)
  have h := hcross Y hy
  rw [← heq, ← two_smul ℂ] at h
  exact (smul_eq_zero.mp h).resolve_left (by norm_num)

private def cor310_average {V : Type*} [AddCommGroup V] [Module ℂ V]
    (T : Module.End ℂ V) (n : ℕ) : Module.End ℂ V :=
  ((↑(n + 1 : ℕ) : ℂ)⁻¹) • ∑ k ∈ Finset.range (n + 1), T ^ (k + 1)

private theorem cor310_average_apply {V : Type*} [AddCommGroup V] [Module ℂ V]
    (T : Module.End ℂ V) (n : ℕ) (x : V) :
    cor310_average T n x = ((↑(n + 1 : ℕ) : ℂ)⁻¹) • ∑ k ∈ Finset.range (n + 1),
      (T : V → V)^[k + 1] x := by
  simp [cor310_average, LinearMap.sum_apply, Module.End.pow_apply]

/-- The finite-dimensional mean ergodic projection of a power-bounded endomorphism. -/
private theorem cor310_mean {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] (T : Module.End ℂ V)
    (hb : ∀ x : V, ∃ C : ℝ, ∀ n : ℕ, ‖(T : V → V)^[n] x‖ ≤ C) :
    ∃ E : Module.End ℂ V, (∀ x, T (E x) = E x) ∧ (∀ x, T x = x → E x = x) ∧
      (∀ x, E (T x) = E x) ∧ ∀ x, Tendsto (fun n => cor310_average T n x) atTop (𝓝 (E x)) := by
  let D : Module.End ℂ V := LinearMap.id - T
  have hD (x : V) : D x = x - T x := rfl
  have hker (x : V) : x ∈ LinearMap.ker D ↔ T x = x := by
    rw [LinearMap.mem_ker, hD, sub_eq_zero, eq_comm]
  have hfix (x : V) (hx : T x = x) (n : ℕ) : cor310_average T n x = x := by
    rw [cor310_average_apply]
    simp_rw [Function.iterate_fixed hx]
    rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
      inv_mul_cancel₀ (by exact_mod_cast Nat.succ_ne_zero n), one_smul]
  have hz (x : V) : Tendsto (fun n => cor310_average T n (D x)) atTop (𝓝 0) := by
    obtain ⟨C, hC⟩ := hb x
    have htel (n : ℕ) : cor310_average T n (D x) =
        ((↑(n + 1 : ℕ) : ℂ)⁻¹) • ((T x) - (T : V → V)^[n + 2] x) := by
      rw [cor310_average_apply, hD]
      congr 1
      simp_rw [← Module.End.pow_apply, map_sub, Module.End.pow_apply]
      simp_rw [← Function.iterate_succ_apply]
      exact Finset.sum_range_sub' (fun k => (T : V → V)^[k + 1] x) (n + 1)
    have hlim : Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℝ)⁻¹)) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) _ (by simpa using hlim.mul_const (‖T x‖ + C))
    intro n
    rw [htel, norm_smul, norm_inv, Complex.norm_natCast, Nat.cast_add, Nat.cast_one]
    have hbound : ‖T x - (T : V → V)^[n + 2] x‖ ≤ ‖T x‖ + C :=
      (norm_sub_le _ _).trans (by gcongr; exact hC (n + 2))
    exact mul_le_mul_of_nonneg_left hbound (by positivity)
  have hdis : Disjoint (LinearMap.ker D) (LinearMap.range D) := by
    rw [Submodule.disjoint_def]
    intro x hx hy
    obtain ⟨y, rfl⟩ := hy
    exact tendsto_nhds_unique (tendsto_const_nhds.congr (fun n => (hfix _ ((hker _).1 hx) n).symm)) (hz y)
  have hcompl : IsCompl (LinearMap.ker D) (LinearMap.range D) :=
    ⟨hdis, codisjoint_iff.mpr (Submodule.eq_top_of_disjoint _ _ (by
      rw [add_comm, D.finrank_range_add_finrank_ker]) hdis)⟩
  let E := (LinearMap.ker D).projection (LinearMap.range D) hcompl
  have hEfix {x : V} (hx : x ∈ LinearMap.ker D) : E x = x :=
    Submodule.projection_apply_of_mem_left hcompl hx
  have hErange (x : V) : E (D x) = 0 :=
    Submodule.projection_apply_of_mem_right hcompl ⟨x, rfl⟩
  refine ⟨E, fun x => (hker _).1 (Submodule.projection_apply_mem hcompl x),
    fun x hx => hEfix ((hker _).2 hx), ?_, ?_⟩
  · intro x
    exact (sub_eq_zero.mp (by simpa only [hD, map_sub] using hErange x)).symm
  · intro x
    have hx : x ∈ LinearMap.ker D ⊔ LinearMap.range D := by
      rw [hcompl.codisjoint.eq_top]
      trivial
    obtain ⟨u, hu, _, ⟨v, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add, hEfix hu, hErange, add_zero]
    simp_rw [map_add, hfix u ((hker _).1 hu)]
    simpa using tendsto_const_nhds.add (hz v)

private theorem cor310_adjoint_comp (E g : MatrixMap I I) (Y : Mat I) :
    channelAdjoint (E.comp g) Y = channelAdjoint g (channelAdjoint E Y) := by
  classical
  have hex (M : Mat I) : (∑ p, ∑ q, M p q • Matrix.single p q 1) = M := by
    ext i j
    simp [Matrix.sum_apply, Matrix.single_apply, Finset.sum_ite_eq', ite_and]
  have hentry (M : Mat I) (k l : I) :
      E M k l = ∑ p, ∑ q, M p q * E (Matrix.single p q 1) k l := by
    nth_rw 1 [← hex M]
    simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  ext i j
  let B := Matrix.single i j (1 : ℂ)
  change (∑ k, ∑ l, conj (E (g B) k l) * Y k l) =
    ∑ p, ∑ q, conj (g B p q) * (∑ k, ∑ l, conj (E (Matrix.single p q 1) k l) * Y k l)
  calc
    _ = ∑ k, ∑ l, ∑ p, ∑ q,
        conj (g B p q) * (conj (E (Matrix.single p q 1) k l) * Y k l) := by
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      rw [hentry]
      simp only [map_sum, map_mul, Finset.sum_mul, mul_assoc]
    _ = ∑ p, ∑ q, ∑ k, ∑ l,
        conj (g B p q) * (conj (E (Matrix.single p q 1) k l) * Y k l) := by
      let f (r s : I × I) :=
        conj (g B s.1 s.2) * (conj (E (Matrix.single s.1 s.2 1) r.1 r.2) * Y r.1 r.2)
      calc
        _ = ∑ r : I × I, ∑ s : I × I, f r s := by simp only [Fintype.sum_prod_type, f]
        _ = ∑ s : I × I, ∑ r : I × I, f r s := Finset.sum_comm
        _ = _ := by simp only [Fintype.sum_prod_type, f]
    _ = _ := by simp only [Finset.mul_sum]

/-- Corollary 3.10 for the concrete unital matrix algebra in the formal statement. -/
theorem solution [Nonempty I] (A : Alg I) (g : MatrixMap I I)
    (hc : AlgebraExtension A A g) (hg : SchwarzBound A g 1) (alpha : Mat I →ₗ[ℂ] ℂ)
    (ha : ∀ X ∈ A, X.PosSemidef → X ≠ 0 → 0 < (alpha X).re ∧ (alpha X).im = 0)
    (hinv : ∀ X ∈ A, alpha (g X) = alpha X) :
    let F := {X : Mat I | X ∈ A ∧ g X = X}
    snorm A g = 1 ∧ pnorm g = 1 ∧
    IsClosed F ∧ (0 : Mat I) ∈ F ∧
    (∀ X ∈ F, ∀ Y ∈ F, X + Y ∈ F ∧ X * Y ∈ F) ∧
    (∀ c : ℂ, ∀ X ∈ F, c • X ∈ F) ∧ (∀ X ∈ F, Xᴴ ∈ F) ∧
    (∃ P ∈ F, P ≠ 0 ∧ ∀ X ∈ F, P * X = X ∧ X * P = X) ∧
    (∀ X ∈ F, ∀ Y ∈ F, g (X * Y) = g X * g Y ∧ g (Xᴴ) = (g X)ᴴ) ∧
    ∃ E : MatrixMap I I, AlgebraExtension A A E ∧ PositiveOnConcreteAlgebra A E ∧
      (∀ X ∈ A, Tendsto
        (fun n : ℕ => (((n + 1 : ℕ) : ℂ)⁻¹) • ∑ k ∈ Finset.range (n + 1),
          (g : Mat I → Mat I)^[k + 1] X) atTop (𝓝 (E X))) ∧
      (∀ X ∈ A, E (E X) = E X ∧ alpha (E X) = alpha X ∧ E X ∈ F) ∧
      (∀ X ∈ F, E X = X) ∧
      (∀ X ∈ F, ∀ Y ∈ A, ∀ Z ∈ F, E (X * Y * Z) = X * E Y * Z) := by
  classical
  dsimp only
  let F : Set (Mat I) := {X | X ∈ A ∧ g X = X}
  have hu := cor310_unital A g hc hg alpha ha hinv
  have hstar (X : Mat I) (hx : X ∈ A) : g Xᴴ = (g X)ᴴ :=
    cor310_map_star A g hg.2.1 hu X hx
  have hFstar (X : Mat I) (hx : X ∈ F) : Xᴴ ∈ F :=
    ⟨A.star_mem' hx.1, by rw [hstar X hx.1, hx.2]⟩
  -- Faithfulness puts every fixed point in the multiplicative domain.
  have hdiag (X : Mat I) (hx : X ∈ F) : cor310_defect g X X = 0 := by
    by_contra hnz
    have hp : (cor310_defect g X X).PosSemidef := by
      simpa only [cor310_defect, MatrixLE,
        Complex.ofReal_one, one_smul] using hg.2.2 X hx.1
    have hA : cor310_defect g X X ∈ A :=
      A.sub_mem (hc.1 _) (A.mul_mem (A.star_mem' (hc.1 X)) (hc.1 X))
    have h := (ha _ hA hp hnz).1
    have hXX : Xᴴ * X ∈ A := A.mul_mem (A.star_mem' hx.1) hx.1
    rw [cor310_defect, hx.2, map_sub, hinv _ hXX, sub_self, Complex.zero_re] at h
    exact (lt_irrefl 0) h
  have hleft (X Y : Mat I) (hx : X ∈ F) (hy : Y ∈ A) : g (X * Y) = X * g Y := by
    have hx' := hFstar X hx
    have h := cor310_defect_eq_zero A g hg hx'.1 hy (hdiag Xᴴ hx')
    simpa only [cor310_defect, hx'.2, Matrix.conjTranspose_conjTranspose, sub_eq_zero] using h
  have hright (Y Z : Mat I) (hy : Y ∈ A) (hz : Z ∈ F) : g (Y * Z) = g Y * Z := by
    have hz' := hFstar Z hz
    have h := congrArg Matrix.conjTranspose (hleft Zᴴ Yᴴ hz' (A.star_mem' hy))
    have hZY : Zᴴ * Yᴴ ∈ A := A.mul_mem hz'.1 (A.star_mem' hy)
    rw [← hstar _ hZY, Matrix.conjTranspose_mul,
      hstar Y hy, Matrix.conjTranspose_mul] at h
    simpa only [Matrix.conjTranspose_conjTranspose] using h
  have hclosed : IsClosed F := by
    have heq : F = {X | g X = X} := by
      ext X
      exact ⟨fun h => h.2, fun h => ⟨h ▸ hc.1 X, h⟩⟩
    rw [heq]
    exact isClosed_eq g.continuous_of_finiteDimensional continuous_id
  obtain ⟨hsnorm, hpnorm⟩ := cor310_norms A g hg hu
  refine ⟨hsnorm, hpnorm, hclosed, ⟨A.zero_mem, map_zero g⟩, ?_, ?_, hFstar,
    ⟨1, ⟨A.one_mem, hu⟩, one_ne_zero, fun _ _ => ⟨one_mul _, mul_one _⟩⟩, ?_, ?_⟩
  · intro X hx Y hy
    exact ⟨⟨A.add_mem hx.1 hy.1, by rw [map_add, hx.2, hy.2]⟩,
      ⟨A.mul_mem hx.1 hy.1, by rw [hleft X Y hx hy.1, hy.2]⟩⟩
  · intro c X hx
    exact ⟨A.smul_mem hx.1 c, by rw [map_smul, hx.2]⟩
  · intro X hx Y hy
    rw [hleft X Y hx hy.1, hx.2]
    exact ⟨rfl, (hFstar X hx).2⟩
  have hmem (X : Mat I) (hX : X ∈ A) (n : ℕ) : (g : Mat I → Mat I)^[n] X ∈ A := by
    cases n with
    | zero => exact hX
    | succ k => rw [Function.iterate_succ_apply']; exact hc.1 _
  have hbound (X : Mat I) (hX : X ∈ A) (n : ℕ) : ‖(g : Mat I → Mat I)^[n] X‖ ≤ ‖X‖ := by
    induction n with
    | zero => exact le_rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact (cor310_contract A g hg hu _ (hmem X hX k)).trans ih
  have hbound' (X : Mat I) : ∃ C : ℝ, ∀ n : ℕ, ‖(g : Mat I → Mat I)^[n] X‖ ≤ C := by
    refine ⟨max ‖X‖ ‖g X‖, fun n => ?_⟩
    cases n with
    | zero => exact le_max_left ..
    | succ k =>
      rw [Function.iterate_succ_apply]
      exact (hbound (g X) (hc.1 X) k).trans (le_max_right ..)
  obtain ⟨E, hEf, hEid, hEg, hlim⟩ := cor310_mean g hbound'
  have hEF (X : Mat I) : E X ∈ F := ⟨hEf X ▸ hc.1 (E X), hEf X⟩
  have hEavg (X : Mat I) : Tendsto
      (fun n : ℕ => ((↑(n + 1 : ℕ) : ℂ)⁻¹) • ∑ k ∈ Finset.range (n + 1),
        (g : Mat I → Mat I)^[k + 1] X) atTop (𝓝 (E X)) := by
    simpa only [cor310_average_apply] using hlim X
  have hEext : AlgebraExtension A A E := by
    refine ⟨fun X => (hEF X).1, ?_⟩
    intro Y
    have hcomp : E.comp g = E := LinearMap.ext hEg
    rw [← hcomp, cor310_adjoint_comp]
    exact hc.2 _
  have hpos (X : Mat I) (hx : X ∈ A) (hp : X.PosSemidef) (n : ℕ) :
      ((g : Mat I → Mat I)^[n] X).PosSemidef := by
    induction n with
    | zero => exact hp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact hg.2.1 _ (hmem X hx k) ih
  have hEpos : PositiveOnConcreteAlgebra A E := by
    intro X hx hp
    rw [← Matrix.nonneg_iff_posSemidef]
    have hcone : IsClosed (Ici (0 : Mat I)) := isClosed_Ici
    apply hcone.mem_of_tendsto (hEavg X)
    apply Eventually.of_forall
    intro n
    change 0 ≤ ((↑(n + 1 : ℕ) : ℂ)⁻¹) • ∑ k ∈ Finset.range (n + 1),
      (g : Mat I → Mat I)^[k + 1] X
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.coe_smul]
    exact smul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun k _ => (hpos X hx hp (k + 1)).nonneg)
  have hAlpha (X : Mat I) (hx : X ∈ A) : alpha (E X) = alpha X := by
    have hi (n : ℕ) : alpha ((g : Mat I → Mat I)^[n] X) = alpha X := by
      induction n with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', hinv _ (hmem X hx k), ih]
    have haavg (n : ℕ) : alpha (cor310_average g n X) = alpha X := by
      rw [cor310_average_apply, map_smul, map_sum]
      simp_rw [hi]
      rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
        inv_mul_cancel₀ (by exact_mod_cast Nat.succ_ne_zero n), one_smul]
    apply tendsto_nhds_unique (alpha.continuous_of_finiteDimensional.continuousAt.tendsto.comp (hlim X))
    exact tendsto_const_nhds.congr fun n => (haavg n).symm
  refine ⟨E, hEext, hEpos, fun X _ => hEavg X,
    fun X hx => ⟨hEid _ (hEf X), hAlpha X hx, hEF X⟩, fun X hx => hEid X hx.2, ?_⟩
  intro X hx Y hy Z hz
  have hiter (n : ℕ) : (g : Mat I → Mat I)^[n] (X * Y * Z) =
      X * (g : Mat I → Mat I)^[n] Y * Z := by
    induction n with
    | zero => rfl
    | succ k ih =>
      simp only [Function.iterate_succ_apply', ih]
      rw [hright _ Z (A.mul_mem hx.1 (hmem Y hy k)) hz, hleft _ _ hx (hmem Y hy k)]
  have hmodule (n : ℕ) : cor310_average g n (X * Y * Z) = X * cor310_average g n Y * Z := by
    simp only [cor310_average_apply, hiter, Finset.mul_sum, Finset.sum_mul,
      mul_smul_comm, smul_mul_assoc]
  apply tendsto_nhds_unique (hlim (X * Y * Z))
  have ht : Tendsto (fun n => X * cor310_average g n Y * Z) atTop (𝓝 (X * E Y * Z)) :=
    (tendsto_const_nhds.mul (hlim Y)).mul tendsto_const_nhds
  exact ht.congr fun n => (hmodule n).symm

end
