-- Prove2me | solution 1 for ExactEmbezzlement.theorem_2_9
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T09:19:39.563901+00:00
-- url     : https://prove2.me/submissions/b0d0c598-1644-4b59-8eca-30b12b845bf4

import Mathlib
import Definitions.hex_22.hex_7a.Def_ExactEmbezzlement_Protocol
import Theorems.hex_7f.hex_50.Thm_ExactEmbezzlement_proposition_2_4
import Theorems.hex_84.hex_32.Thm_ExactEmbezzlement_proposition_2_5

set_option autoImplicit false

open scoped InnerProductSpace

namespace ExactEmbezzlement
namespace W54

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma blockOp_apply {d : ℕ} (R : BlockMat d H) (x : PiLp 2 (fun _ : Fin d => H)) (i : Fin d) :
    blockOp R x i = ∑ j, R i j (x j) := by
  simp [blockOp]

/-- a block column of a contraction -/
lemma col_sum_le {d : ℕ} (R : BlockMat d H) (hR : IsContraction R) (j : Fin d) (y : H) :
    ∑ i, ‖R i j y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
  classical
  set x : PiLp 2 (fun _ : Fin d => H) := WithLp.toLp 2 (Pi.single j y) with hxdef
  have hx : ‖x‖ = ‖y‖ := PiLp.norm_single 2 (fun _ : Fin d => H) j y
  have hbx : ∀ i, blockOp R x i = R i j y := by
    intro i
    rw [blockOp_apply, Finset.sum_eq_single j]
    · simp [x]
    · intro b _ hb; simp [x, hb]
    · intro h; exact absurd (Finset.mem_univ j) h
  have h1 : ‖blockOp R x‖ ≤ ‖x‖ := by
    calc ‖blockOp R x‖ ≤ ‖blockOp R‖ * ‖x‖ := (blockOp R).le_opNorm x
      _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hR (norm_nonneg _)
      _ = ‖x‖ := one_mul _
  have h2 : ‖blockOp R x‖ ^ 2 = ∑ i, ‖R i j y‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp_rw [hbx]
  rw [← h2, ← hx]
  exact pow_le_pow_left₀ (norm_nonneg _) h1 2

lemma block_norm_le {d : ℕ} (R : BlockMat d H) (hR : IsContraction R) (i j : Fin d) (y : H) :
    ‖R i j y‖ ≤ ‖y‖ := by
  have h := col_sum_le R hR j y
  have h2 : ‖R i j y‖ ^ 2 ≤ ∑ i, ‖R i j y‖ ^ 2 :=
    Finset.single_le_sum (f := fun i => ‖R i j y‖ ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ i)
  have := h2.trans h
  exact pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero |>.mp this

/-- `1 - Σ_i A_i^* A_i` is positive for a block column of a contraction -/
lemma col_pos {d : ℕ} (R : BlockMat d H) (hR : IsContraction R) (j : Fin d) :
    (1 - ∑ i, star (R i j) * R i j).IsPositive := by
  rw [ContinuousLinearMap.isPositive_def']
  constructor
  · rw [IsSelfAdjoint, star_sub, star_one, star_sum]
    simp only [star_mul, star_star]
  · intro x
    rw [ContinuousLinearMap.reApplyInnerSelf]
    have e : RCLike.re ⟪(1 - ∑ i, star (R i j) * R i j) x, x⟫_ℂ = ‖x‖ ^ 2 - ∑ i, ‖R i j x‖ ^ 2 := by
      simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply,
        ContinuousLinearMap.sum_apply, ContinuousLinearMap.mul_apply, inner_sub_left, sum_inner,
        map_sub, map_sum, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_left, inner_self_eq_norm_sq]
    rw [e]
    linarith [col_sum_le R hR j x]

lemma marginal_star_mul (A : H →L[ℂ] H) (ψ : H) :
    marginal ψ (star A * A) = ((‖A ψ‖ ^ 2 : ℝ) : ℂ) := by
  unfold marginal
  rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
  push_cast; rfl

/-- **(2) ⇒ (1)** -/
lemma bip_to_mono {d : ℕ} (φ : SchmidtState d) (M : VonNeumannAlgebra H) (R T : BlockMat d H)
    (ψ : H) (hbip : IsBipartite M φ R T ψ) : IsMonopartite M φ R ψ := by
  obtain ⟨hR, hT, hRc, hTc, hψ, heq⟩ := hbip
  have h25 := proposition_2_5 φ M R T ψ hR hT hRc hTc hψ
  have hRT := h25.2.mp (h25.1.mp ⟨hR, hT, hRc, hTc, hψ, heq⟩)
  set z := φ.zero
  -- the norms of `T_{k0} ψ`
  have hle : ∀ k, φ.α k ^ 2 ≤ ‖T k z ψ‖ ^ 2 := by
    intro k
    have h1 : ‖R k z (T k z ψ)‖ ≤ ‖T k z ψ‖ := block_norm_le R hRc k z _
    rw [hRT k k, if_pos rfl, norm_smul, Complex.norm_real, Real.norm_eq_abs, hψ, mul_one,
      abs_of_pos (φ.pos k)] at h1
    exact pow_le_pow_left₀ (φ.pos k).le h1 2
  have hsum : ∑ k, ‖T k z ψ‖ ^ 2 ≤ ∑ k, φ.α k ^ 2 := by
    rw [φ.sum_sq]
    have := col_sum_le T hTc z ψ
    rwa [hψ, one_pow] at this
  have heqs : ∀ k, φ.α k ^ 2 = ‖T k z ψ‖ ^ 2 :=
    (Finset.sum_eq_sum_iff_of_le (fun k _ => hle k)).mp
      (le_antisymm (Finset.sum_le_sum (fun k _ => hle k)) hsum) |> fun h k => h k (Finset.mem_univ k)
  have hval : ∀ k, marginal ψ (star (T k z) * T k z) = ((φ.α k ^ 2 : ℝ) : ℂ) := by
    intro k; rw [marginal_star_mul, heqs k]
  have h24 := proposition_2_4 φ ψ hψ (fun k => T k z) (col_pos T hTc z) hval
  refine ⟨hR, hRc, hψ, fun X hX i j => ?_⟩
  set Y := star (R i z) * X * R j z with hY
  have hYM : Y ∈ M := mul_mem (mul_mem (star_mem (hR i z)) hX) (hR j z)
  have hcomm : ∀ k, T k z (Y ψ) = Y (T k z ψ) := by
    intro k
    have := (VonNeumannAlgebra.mem_commutant_iff.mp (hT k z)) Y hYM
    exact (congrArg (fun F : H →L[ℂ] H => F ψ) this).symm
  unfold marginal
  calc ⟪ψ, Y ψ⟫_ℂ = ⟪(∑ k, star (T k z) * T k z) ψ, Y ψ⟫_ℂ := by rw [h24]
    _ = ∑ k, ⟪T k z ψ, T k z (Y ψ)⟫_ℂ := by
        rw [ContinuousLinearMap.sum_apply, sum_inner]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.star_eq_adjoint,
          ContinuousLinearMap.adjoint_inner_left]
    _ = ∑ k, ⟪R i z (T k z ψ), X (R j z (T k z ψ))⟫_ℂ := by
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [hcomm k, hY, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply,
          ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    _ = _ := by
        simp_rw [hRT]
        rw [Finset.sum_eq_single i]
        · by_cases hij : i = j
          · subst hij
            rw [if_pos rfl, if_pos rfl, ContinuousLinearMap.map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
            push_cast; ring
          · rw [if_pos rfl, if_neg (Ne.symm hij), if_neg hij, map_zero, inner_zero_right]
        · intro k _ hk
          rw [if_neg (Ne.symm hk), inner_zero_left]
        · intro h; exact absurd (Finset.mem_univ i) h

section Construct

variable {d : ℕ} (φ : SchmidtState d) (M : VonNeumannAlgebra H) (R : BlockMat d H) (ψ : H)

/-- `M` as a vector subspace of `B(H)` -/
noncomputable def Msub : Submodule ℂ (H →L[ℂ] H) := M.toStarSubalgebra.toSubalgebra.toSubmodule

lemma mem_Msub {X : H →L[ℂ] H} : X ∈ Msub M ↔ X ∈ M := Iff.rfl

/-- `M ψ` -/
noncomputable def Dsub : Submodule ℂ H := (Msub M).map (ContinuousLinearMap.apply ℂ H ψ).toLinearMap

/-- `K = closure (M ψ)` -/
noncomputable def Ksub : Submodule ℂ H := (Dsub M ψ).topologicalClosure

instance Ksub_complete : CompleteSpace (Ksub M ψ) := by
  unfold Ksub; infer_instance

lemma mem_Dsub {X : H →L[ℂ] H} (hX : X ∈ M) : X ψ ∈ Dsub M ψ := ⟨X, hX, rfl⟩

lemma mem_Ksub {X : H →L[ℂ] H} (hX : X ∈ M) : X ψ ∈ Ksub M ψ :=
  (Dsub M ψ).le_topologicalClosure (mem_Dsub M ψ hX)

/-- the dense map `X ↦ Xψ` into `K` -/
noncomputable def eK : Msub M →ₗ[ℂ] Ksub M ψ :=
  LinearMap.codRestrict (Ksub M ψ)
    ((ContinuousLinearMap.apply ℂ H ψ).toLinearMap.comp (Msub M).subtype)
    (fun X => mem_Ksub M ψ X.2)

lemma eK_apply (X : Msub M) : (eK M ψ X : H) = (X : H →L[ℂ] H) ψ := rfl

lemma eK_dense : DenseRange (eK M ψ) := by
  rw [DenseRange, Subtype.dense_iff]
  intro k hk
  have hk' : k ∈ closure (Dsub M ψ : Set H) := by
    rw [← Submodule.topologicalClosure_coe]; exact hk
  refine closure_mono ?_ hk'
  rintro _ ⟨X, hX, rfl⟩
  exact ⟨eK M ψ ⟨X, hX⟩, ⟨⟨X, hX⟩, rfl⟩, rfl⟩

/-- the map `X ↦ α_i⁻¹ X R_{i0} ψ` -/
noncomputable def fK (i : Fin d) : Msub M →ₗ[ℂ] H :=
  ((φ.α i : ℂ)⁻¹) • ((ContinuousLinearMap.apply ℂ H (R i φ.zero ψ)).toLinearMap.comp
    (Msub M).subtype)

lemma fK_apply (i : Fin d) (X : Msub M) :
    fK φ M R ψ i X = ((φ.α i : ℂ)⁻¹) • (X : H →L[ℂ] H) (R i φ.zero ψ) := rfl

lemma mono_inner (hmono : IsMonopartite M φ R ψ) {X Y : H →L[ℂ] H} (hX : X ∈ M) (hY : Y ∈ M)
    (i j : Fin d) :
    ⟪X (R i φ.zero ψ), Y (R j φ.zero ψ)⟫_ℂ =
      if i = j then ((φ.α i ^ 2 : ℝ) : ℂ) * ⟪X ψ, Y ψ⟫_ℂ else 0 := by
  have h := hmono.2.2.2 (star X * Y) (mul_mem (star_mem hX) hY) i j
  unfold marginal at h
  have e1 : ⟪ψ, (star (R i φ.zero) * (star X * Y) * R j φ.zero) ψ⟫_ℂ =
      ⟪X (R i φ.zero ψ), Y (R j φ.zero ψ)⟫_ℂ := by
    simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right]
  have e2 : ⟪ψ, (star X * Y) ψ⟫_ℂ = ⟪X ψ, Y ψ⟫_ℂ := by
    simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right]
  rw [e1, e2] at h
  exact h

lemma fK_inner (hmono : IsMonopartite M φ R ψ) (i j : Fin d) (X Y : Msub M) :
    ⟪fK φ M R ψ i X, fK φ M R ψ j Y⟫_ℂ = if i = j then ⟪eK M ψ X, eK M ψ Y⟫_ℂ else 0 := by
  rw [fK_apply, fK_apply, inner_smul_left, inner_smul_right, mono_inner φ M R ψ hmono X.2 Y.2,
    Submodule.coe_inner, eK_apply, eK_apply]
  split_ifs with hij
  · subst hij
    have hα : (φ.α i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (φ.pos i).ne'
    rw [map_inv₀, Complex.conj_ofReal]
    push_cast
    field_simp
  · simp

lemma fK_norm (hmono : IsMonopartite M φ R ψ) (i : Fin d) (X : Msub M) :
    ‖fK φ M R ψ i X‖ = ‖eK M ψ X‖ := by
  have h := fK_inner φ M R ψ hmono i i X X
  rw [if_pos rfl, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have h2 : ‖fK φ M R ψ i X‖ ^ 2 = ‖eK M ψ X‖ ^ 2 := by exact_mod_cast h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h2

/-- the continuous extension of `fK` to `K` -/
noncomputable def FK (i : Fin d) : Ksub M ψ →L[ℂ] H := (fK φ M R ψ i).extendOfNorm (eK M ψ)

lemma FK_eK (hmono : IsMonopartite M φ R ψ) (i : Fin d) (X : Msub M) :
    FK φ M R ψ i (eK M ψ X) = fK φ M R ψ i X :=
  LinearMap.extendOfNorm_eq (eK_dense M ψ)
    ⟨1, fun X => by rw [one_mul]; exact (fK_norm φ M R ψ hmono i X).le⟩ X

lemma FK_inner (hmono : IsMonopartite M φ R ψ) (i j : Fin d) (k k' : Ksub M ψ) :
    ⟪FK φ M R ψ i k, FK φ M R ψ j k'⟫_ℂ = if i = j then ⟪k, k'⟫_ℂ else 0 := by
  have hcl : IsClosed {q : Ksub M ψ × Ksub M ψ |
      ⟪FK φ M R ψ i q.1, FK φ M R ψ j q.2⟫_ℂ = if i = j then ⟪q.1, q.2⟫_ℂ else 0} := by
    apply isClosed_eq
    · exact continuous_inner.comp (((FK φ M R ψ i).continuous.comp continuous_fst).prodMk
        ((FK φ M R ψ j).continuous.comp continuous_snd))
    · split_ifs
      · exact continuous_inner
      · exact continuous_const
  exact DenseRange.induction_on₂ (eK_dense M ψ)
    (p := fun k k' => ⟪FK φ M R ψ i k, FK φ M R ψ j k'⟫_ℂ = if i = j then ⟪k, k'⟫_ℂ else 0)
    hcl (fun (X Y : Msub M) => by
      show ⟪FK φ M R ψ i (eK M ψ X), FK φ M R ψ j (eK M ψ Y)⟫_ℂ =
        if i = j then ⟪eK M ψ X, eK M ψ Y⟫_ℂ else 0
      rw [FK_eK φ M R ψ hmono, FK_eK φ M R ψ hmono, fK_inner φ M R ψ hmono]) k k'

/-- the isometries `W_i` -/
noncomputable def WK (i : Fin d) : H →L[ℂ] H :=
  (FK φ M R ψ i).comp (Ksub M ψ).orthogonalProjectionOnto

lemma proj_mem_eq {k : H} (hk : k ∈ Ksub M ψ) :
    (Ksub M ψ).orthogonalProjectionOnto k = ⟨k, hk⟩ :=
  Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (K := Ksub M ψ) ⟨k, hk⟩

lemma WK_eval (hmono : IsMonopartite M φ R ψ) (i : Fin d) {X : H →L[ℂ] H} (hX : X ∈ M) :
    WK φ M R ψ i (X ψ) = ((φ.α i : ℂ)⁻¹) • X (R i φ.zero ψ) := by
  unfold WK
  rw [ContinuousLinearMap.comp_apply, proj_mem_eq M ψ (mem_Ksub M ψ hX)]
  have : (⟨X ψ, mem_Ksub M ψ hX⟩ : Ksub M ψ) = eK M ψ ⟨X, hX⟩ := rfl
  rw [this, FK_eK φ M R ψ hmono, fK_apply]

lemma WK_inner (hmono : IsMonopartite M φ R ψ) (i j : Fin d) (u v : H) :
    ⟪WK φ M R ψ i u, WK φ M R ψ j v⟫_ℂ = if i = j then
      ⟪(Ksub M ψ).orthogonalProjectionOnto u, (Ksub M ψ).orthogonalProjectionOnto v⟫_ℂ else 0 := by
  unfold WK
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, FK_inner φ M R ψ hmono]

/-- `K` is invariant under `M` -/
lemma Ksub_inv {Z : H →L[ℂ] H} (hZ : Z ∈ M) {k : H} (hk : k ∈ Ksub M ψ) : Z k ∈ Ksub M ψ := by
  have hk' : k ∈ closure (Dsub M ψ : Set H) := by
    rw [← Submodule.topologicalClosure_coe]; exact hk
  have := map_mem_closure Z.continuous hk' (t := (Dsub M ψ : Set H)) (by
    rintro _ ⟨X, hX, rfl⟩
    exact ⟨Z * X, (mem_Msub M).mpr (mul_mem hZ ((mem_Msub M).mp hX)), rfl⟩)
  rw [← Submodule.topologicalClosure_coe] at this
  exact this

lemma proj_comm {Z : H →L[ℂ] H} (hZ : Z ∈ M) (u : H) :
    (Ksub M ψ).starProjection (Z u) = Z ((Ksub M ψ).starProjection u) := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact Ksub_inv M ψ hZ (Submodule.starProjection_apply_mem _ u)
  · intro w hw
    rw [← map_sub, ← ContinuousLinearMap.adjoint_inner_right]
    have hw' : (ContinuousLinearMap.adjoint Z) w ∈ Ksub M ψ := by
      have : star Z ∈ M := star_mem hZ
      exact Ksub_inv M ψ this hw
    exact Submodule.starProjection_inner_eq_zero u _ hw'

lemma FK_comm (hmono : IsMonopartite M φ R ψ) (i : Fin d) {Z : H →L[ℂ] H} (hZ : Z ∈ M)
    (k : Ksub M ψ) :
    FK φ M R ψ i ⟨Z k, Ksub_inv M ψ hZ k.2⟩ = Z (FK φ M R ψ i k) := by
  have hcont : Continuous (fun k : Ksub M ψ => (⟨Z k, Ksub_inv M ψ hZ k.2⟩ : Ksub M ψ)) :=
    (Z.continuous.comp continuous_subtype_val).subtype_mk _
  refine DenseRange.induction_on (eK_dense M ψ) k
    (p := fun k => FK φ M R ψ i ⟨Z k, Ksub_inv M ψ hZ k.2⟩ = Z (FK φ M R ψ i k))
    (isClosed_eq ((FK φ M R ψ i).continuous.comp hcont)
      (Z.continuous.comp (FK φ M R ψ i).continuous)) (fun X => ?_)
  show FK φ M R ψ i ⟨Z (eK M ψ X), _⟩ = Z (FK φ M R ψ i (eK M ψ X))
  have : (⟨Z (eK M ψ X), Ksub_inv M ψ hZ (eK M ψ X).2⟩ : Ksub M ψ) =
      eK M ψ ⟨Z * X, (mem_Msub M).mpr (mul_mem hZ ((mem_Msub M).mp X.2))⟩ := rfl
  rw [this, FK_eK φ M R ψ hmono, FK_eK φ M R ψ hmono, fK_apply, fK_apply, map_smul]
  rfl

/-- `W_i ∈ M'` -/
lemma WK_mem (hmono : IsMonopartite M φ R ψ) (i : Fin d) : WK φ M R ψ i ∈ M.commutant := by
  rw [VonNeumannAlgebra.mem_commutant_iff]
  intro Z hZ
  ext u
  rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply]
  unfold WK
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  have e : (Ksub M ψ).orthogonalProjectionOnto (Z u) =
      ⟨Z ((Ksub M ψ).orthogonalProjectionOnto u), Ksub_inv M ψ hZ
        ((Ksub M ψ).orthogonalProjectionOnto u).2⟩ := by
    ext
    rw [Submodule.coe_orthogonalProjectionOnto_apply, proj_comm M ψ hZ]
    rfl
  rw [e, FK_comm φ M R ψ hmono i hZ]

/-- the column `(W_i^*)_i` is a contraction -/
lemma col_bound (hmono : IsMonopartite M φ R ψ) (y : H) :
    ∑ i, ‖(star (WK φ M R ψ i)) y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
  set v : Fin d → H := fun i => (star (WK φ M R ψ i)) y with hv
  set S : H := ∑ i, WK φ M R ψ i (v i) with hSdef
  set P := (Ksub M ψ).orthogonalProjectionOnto
  have eSS : ⟪S, S⟫_ℂ = ∑ i, ⟪P (v i), P (v i)⟫_ℂ := by
    rw [hSdef, sum_inner]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [inner_sum]
    simp_rw [WK_inner φ M R ψ hmono]
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
  have hS : ‖S‖ ^ 2 ≤ ∑ i, ‖v i‖ ^ 2 := by
    have h1 : ‖S‖ ^ 2 = ∑ i, ‖P (v i)‖ ^ 2 := by
      rw [@norm_sq_eq_re_inner ℂ, eSS, map_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← @norm_sq_eq_re_inner ℂ]
    rw [h1]
    exact Finset.sum_le_sum (fun i _ => pow_le_pow_left₀ (norm_nonneg _)
      (Submodule.norm_orthogonalProjectionOnto_apply_le _ _) 2)
  have hs : ∑ i, ‖v i‖ ^ 2 = RCLike.re ⟪S, y⟫_ℂ := by
    rw [hSdef, sum_inner, map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [@norm_sq_eq_re_inner ℂ]
    congr 1
    rw [hv]
    simp only [ContinuousLinearMap.star_eq_adjoint]
    rw [ContinuousLinearMap.adjoint_inner_right]
  have h3 : RCLike.re ⟪S, y⟫_ℂ ≤ ‖S‖ * ‖y‖ := re_inner_le_norm S y
  have hn : 0 ≤ ‖S‖ := norm_nonneg _
  nlinarith [sq_nonneg (‖S‖ - ‖y‖), norm_nonneg y]

/-- Bob's protocol -/
noncomputable def Tmat : BlockMat d H := fun i j => if j = φ.zero then star (WK φ M R ψ i) else 0

lemma Tmat_mem (hmono : IsMonopartite M φ R ψ) (i j : Fin d) :
    Tmat φ M R ψ i j ∈ M.commutant := by
  unfold Tmat
  split_ifs
  · exact star_mem (WK_mem φ M R ψ hmono i)
  · exact zero_mem _

lemma Tmat_contr (hmono : IsMonopartite M φ R ψ) : IsContraction (Tmat φ M R ψ) := by
  unfold IsContraction
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => ?_)
  have happ : ∀ i, blockOp (Tmat φ M R ψ) x i = (star (WK φ M R ψ i)) (x φ.zero) := by
    intro i
    rw [blockOp_apply, Finset.sum_eq_single φ.zero]
    · simp [Tmat]
    · intro b _ hb; simp [Tmat, hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h1 : ‖blockOp (Tmat φ M R ψ) x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    simp_rw [happ]
    refine (col_bound φ M R ψ hmono (x φ.zero)).trans ?_
    exact Finset.single_le_sum (f := fun j => ‖x j‖ ^ 2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ _)
  rw [one_mul]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h1

lemma Tmat_marg (hmono : IsMonopartite M φ R ψ) (hψ : ‖ψ‖ = 1) (i j : Fin d) :
    marginal ψ (R i φ.zero * Tmat φ M R ψ j φ.zero) = if i = j then ((φ.α i : ℝ) : ℂ) else 0 := by
  have hRi : star (R i φ.zero) ∈ M := star_mem (hmono.1 i φ.zero)
  have hev := WK_eval φ M R ψ hmono j hRi
  have hm := hmono.2.2.2 1 (one_mem _) i j
  unfold marginal at hm ⊢
  rw [mul_one] at hm
  have hT : Tmat φ M R ψ j φ.zero = star (WK φ M R ψ j) := if_pos rfl
  rw [hT, ContinuousLinearMap.mul_apply, ← ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    ← ContinuousLinearMap.star_eq_adjoint, hev, inner_smul_left, map_inv₀, Complex.conj_ofReal,
    ← inner_conj_symm]
  have e1 : ⟪ψ, (star (R i φ.zero)) (R j φ.zero ψ)⟫_ℂ = ⟪ψ, (star (R i φ.zero) * R j φ.zero) ψ⟫_ℂ := rfl
  rw [e1, hm, ContinuousLinearMap.one_apply, inner_self_eq_norm_sq_to_K, hψ]
  split_ifs with hij
  · subst hij
    have hα : (φ.α i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (φ.pos i).ne'
    simp only [map_mul, Complex.conj_ofReal, map_one, one_pow, mul_one]
    push_cast
    field_simp
  · simp

end Construct

end W54
end ExactEmbezzlement

open ExactEmbezzlement

theorem solution {d : ℕ} (φ : SchmidtState d) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H)
    (R : BlockMat d H) (ψ : H) (hR : ∀ i j, R i j ∈ M) (hRc : IsContraction R) (hψ : ‖ψ‖ = 1) :
    IsMonopartite M φ R ψ ↔ ∃ T : BlockMat d H, IsBipartite M φ R T ψ := by
  constructor
  · intro hmono
    refine ⟨W54.Tmat φ M R ψ, ?_⟩
    have h25 := proposition_2_5 φ M R (W54.Tmat φ M R ψ) ψ hR (W54.Tmat_mem φ M R ψ hmono) hRc
      (W54.Tmat_contr φ M R ψ hmono) hψ
    exact h25.1.mpr (W54.Tmat_marg φ M R ψ hmono hψ)
  · rintro ⟨T, hT⟩
    exact W54.bip_to_mono φ M R T ψ hT
