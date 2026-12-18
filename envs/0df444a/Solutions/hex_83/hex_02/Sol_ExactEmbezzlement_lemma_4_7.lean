-- Prove2me | solution 1 for ExactEmbezzlement.lemma_4_7
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T11:19:47.832298+00:00
-- url     : https://prove2.me/submissions/081853ad-b083-45ab-bfc9-2f2262a7c46a

import Mathlib
import Definitions.hex_22.hex_7a.Def_ExactEmbezzlement_Protocol
import Definitions.hex_03.hex_1c.Def_ExactEmbezzlement_Support
import Theorems.hex_7f.hex_50.Thm_ExactEmbezzlement_proposition_2_4
import Theorems.hex_84.hex_32.Thm_ExactEmbezzlement_proposition_2_5
import Theorems.hex_7b.hex_e7.Thm_ExactEmbezzlement_lemma_3_1
import Definitions.hex_07.hex_02.Def_ExactEmbezzlement_Modular
import Definitions.hex_7a.hex_10.Def_ExactEmbezzlement_Classification

set_option autoImplicit false
set_option linter.deprecated false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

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

namespace ExactEmbezzlement
namespace W54

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- a block row of a contraction -/
lemma row_sum_le {d : ℕ} (A : BlockMat d H) (hA : IsContraction A) (i : Fin d) (y : H) :
    ∑ j, ‖(star (A i j)) y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
  set x : PiLp 2 (fun _ : Fin d => H) := WithLp.toLp 2 (fun j => (star (A i j)) y) with hx
  have hxj : ∀ j, x j = (star (A i j)) y := fun j => rfl
  set s := ∑ j, ‖(star (A i j)) y‖ ^ 2 with hs
  have hxn : ‖x‖ ^ 2 = s := by
    rw [PiLp.norm_sq_eq_of_L2]
  have e : ⟪y, blockOp A x i⟫_ℂ = (s : ℂ) := by
    rw [blockOp_apply, inner_sum, hs]
    push_cast
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [hxj, ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
      inner_self_eq_norm_sq_to_K]
    norm_cast
  have h1 : s ≤ ‖y‖ * ‖x‖ := by
    have hre : s = RCLike.re ⟪y, blockOp A x i⟫_ℂ := by rw [e]; simp
    rw [hre]
    calc RCLike.re ⟪y, blockOp A x i⟫_ℂ ≤ ‖y‖ * ‖blockOp A x i‖ := re_inner_le_norm _ _
      _ ≤ ‖y‖ * ‖blockOp A x‖ :=
          mul_le_mul_of_nonneg_left (PiLp.norm_apply_le _ i) (norm_nonneg _)
      _ ≤ ‖y‖ * ‖x‖ := by
          apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
          calc ‖blockOp A x‖ ≤ ‖blockOp A‖ * ‖x‖ := (blockOp A).le_opNorm x
            _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hA (norm_nonneg _)
            _ = ‖x‖ := one_mul _
  have hx0 := norm_nonneg x
  nlinarith [sq_nonneg (‖x‖ - ‖y‖), norm_nonneg y]

section OneSided

variable {d : ℕ} (φ : SchmidtState d) (N : VonNeumannAlgebra H) (A B : BlockMat d H) (ψ : H)

lemma bip_AB (hb : IsBipartite N φ A B ψ) (i j : Fin d) :
    A i φ.zero (B j φ.zero ψ) = if i = j then ((φ.α i : ℝ) : ℂ) • ψ else 0 := by
  obtain ⟨hA, hB, hAc, hBc, hψ, heq⟩ := hb
  have h25 := proposition_2_5 φ N A B ψ hA hB hAc hBc hψ
  exact h25.2.mp (h25.1.mp ⟨hA, hB, hAc, hBc, hψ, heq⟩) i j

lemma bip_normB (hb : IsBipartite N φ A B ψ) (k : Fin d) : ‖B k φ.zero ψ‖ = φ.α k := by
  have hAB := bip_AB φ N A B ψ hb
  obtain ⟨hA, hB, hAc, hBc, hψ, heq⟩ := hb
  set z := φ.zero
  have hle : ∀ k, φ.α k ^ 2 ≤ ‖B k z ψ‖ ^ 2 := by
    intro k
    have h1 : ‖A k z (B k z ψ)‖ ≤ ‖B k z ψ‖ := block_norm_le A hAc k z _
    rw [hAB k k, if_pos rfl, norm_smul, Complex.norm_real, Real.norm_eq_abs, hψ, mul_one,
      abs_of_pos (φ.pos k)] at h1
    exact pow_le_pow_left₀ (φ.pos k).le h1 2
  have hsum : ∑ k, ‖B k z ψ‖ ^ 2 ≤ ∑ k, φ.α k ^ 2 := by
    rw [φ.sum_sq]
    have := col_sum_le B hBc z ψ
    rwa [hψ, one_pow] at this
  have heqs : ∀ k, φ.α k ^ 2 = ‖B k z ψ‖ ^ 2 :=
    (Finset.sum_eq_sum_iff_of_le (fun k _ => hle k)).mp
      (le_antisymm (Finset.sum_le_sum (fun k _ => hle k)) hsum) |> fun h k => h k (Finset.mem_univ k)
  exact ((pow_left_inj₀ (norm_nonneg _) (φ.pos k).le two_ne_zero).mp (heqs k).symm)

lemma bip_sumB (hb : IsBipartite N φ A B ψ) :
    (∑ k, star (B k φ.zero) * B k φ.zero) ψ = ψ := by
  have hn := bip_normB φ N A B ψ hb
  obtain ⟨hA, hB, hAc, hBc, hψ, heq⟩ := hb
  refine proposition_2_4 φ ψ hψ (fun k => B k φ.zero) (col_pos B hBc φ.zero) (fun k => ?_)
  rw [marginal_star_mul, hn k]

lemma marginal_one (ψ : H) (hψ : ‖ψ‖ = 1) : marginal ψ 1 = 1 := by
  unfold marginal
  rw [ContinuousLinearMap.one_apply, inner_self_eq_norm_sq_to_K, hψ]; simp

lemma bip_valA (hb : IsBipartite N φ A B ψ) (k : Fin d) :
    marginal ψ (star (A k φ.zero) * A k φ.zero) = ((φ.α k ^ 2 : ℝ) : ℂ) := by
  have hm := bip_to_mono φ N A B ψ hb
  have h := hm.2.2.2 1 (one_mem _) k k
  rw [if_pos rfl, mul_one, marginal_one ψ hb.2.2.2.2.1, mul_one] at h
  exact h

lemma bip_normA (hb : IsBipartite N φ A B ψ) (k : Fin d) : ‖A k φ.zero ψ‖ = φ.α k := by
  have h := bip_valA φ N A B ψ hb k
  rw [marginal_star_mul] at h
  have h2 : ‖A k φ.zero ψ‖ ^ 2 = φ.α k ^ 2 := by exact_mod_cast h
  exact (pow_left_inj₀ (norm_nonneg _) (φ.pos k).le two_ne_zero).mp h2

lemma bip_sumA (hb : IsBipartite N φ A B ψ) :
    (∑ k, star (A k φ.zero) * A k φ.zero) ψ = ψ :=
  proposition_2_4 φ ψ hb.2.2.2.2.1 (fun k => A k φ.zero) (col_pos A hb.2.2.1 φ.zero)
    (bip_valA φ N A B ψ hb)

lemma comm_of (hb : IsBipartite N φ A B ψ) {g z : H →L[ℂ] H} (hg : g ∈ N) (hz : z ∈ N.commutant)
    (v : H) : g (z v) = z (g v) := by
  have := VonNeumannAlgebra.mem_commutant_iff.mp hz g hg
  exact congrArg (fun F : H →L[ℂ] H => F v) this

lemma bip_Aψ (hb : IsBipartite N φ A B ψ) (i : Fin d) :
    A i φ.zero ψ = ((φ.α i : ℝ) : ℂ) • (star (B i φ.zero)) ψ := by
  have hAB := bip_AB φ N A B ψ hb
  have hsB := bip_sumB φ N A B ψ hb
  have hAN : A i φ.zero ∈ N := hb.1 i φ.zero
  calc A i φ.zero ψ = A i φ.zero ((∑ k, star (B k φ.zero) * B k φ.zero) ψ) := by rw [hsB]
    _ = ∑ k, (star (B k φ.zero)) (A i φ.zero (B k φ.zero ψ)) := by
        rw [ContinuousLinearMap.sum_apply, map_sum]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [ContinuousLinearMap.mul_apply]
        exact comm_of φ N A B ψ hb hAN (star_mem (hb.2.1 k φ.zero)) _
    _ = _ := by
        simp_rw [hAB]
        rw [Finset.sum_eq_single i]
        · rw [if_pos rfl, map_smul]
        · intro k _ hk; rw [if_neg (Ne.symm hk), map_zero]
        · intro h; exact absurd (Finset.mem_univ i) h

lemma bip_Bψ (hb : IsBipartite N φ A B ψ) (j : Fin d) :
    B j φ.zero ψ = ((φ.α j : ℝ) : ℂ) • (star (A j φ.zero)) ψ := by
  have hAB := bip_AB φ N A B ψ hb
  have hsA := bip_sumA φ N A B ψ hb
  have hBN : B j φ.zero ∈ N.commutant := hb.2.1 j φ.zero
  calc B j φ.zero ψ = B j φ.zero ((∑ k, star (A k φ.zero) * A k φ.zero) ψ) := by rw [hsA]
    _ = ∑ k, (star (A k φ.zero)) (A k φ.zero (B j φ.zero ψ)) := by
        rw [ContinuousLinearMap.sum_apply, map_sum]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [ContinuousLinearMap.mul_apply,
          ← comm_of φ N A B ψ hb (star_mem (hb.1 k φ.zero)) hBN,
          comm_of φ N A B ψ hb (hb.1 k φ.zero) hBN]
    _ = _ := by
        simp_rw [hAB]
        rw [Finset.sum_eq_single j]
        · rw [if_pos rfl, map_smul]
        · intro k _ hk; rw [if_neg hk, map_zero]
        · intro h; exact absurd (Finset.mem_univ j) h

lemma bip_Astarψ (hb : IsBipartite N φ A B ψ) (i j : Fin d) :
    (star (A i j)) ψ = if j = φ.zero then ((φ.α i : ℝ) : ℂ)⁻¹ • B i φ.zero ψ else 0 := by
  have hα : ((φ.α i : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (φ.pos i).ne'
  have h0 : (star (A i φ.zero)) ψ = ((φ.α i : ℝ) : ℂ)⁻¹ • B i φ.zero ψ := by
    rw [bip_Bψ φ N A B ψ hb i, smul_smul, inv_mul_cancel₀ hα, one_smul]
  split_ifs with hj
  · subst hj; exact h0
  · have hrow := row_sum_le A hb.2.2.1 i ψ
    rw [hb.2.2.2.2.1, one_pow, ← Finset.add_sum_erase _ _ (Finset.mem_univ φ.zero), h0,
      norm_smul, bip_normB φ N A B ψ hb i, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (φ.pos i), inv_mul_cancel₀ (φ.pos i).ne', one_pow] at hrow
    have hrest : ∑ k ∈ Finset.univ.erase φ.zero, ‖(star (A i k)) ψ‖ ^ 2 ≤ 0 := by linarith
    have hk : ‖(star (A i j)) ψ‖ ^ 2 ≤ ∑ k ∈ Finset.univ.erase φ.zero, ‖(star (A i k)) ψ‖ ^ 2 :=
      Finset.single_le_sum (f := fun k => ‖(star (A i k)) ψ‖ ^ 2) (fun k _ => sq_nonneg _)
        (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
    have : ‖(star (A i j)) ψ‖ ^ 2 = 0 := le_antisymm (hk.trans hrest) (sq_nonneg _)
    exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this)

/-- equation (2.2), Alice's half -/
lemma bip_22 (hb : IsBipartite N φ A B ψ) {Y : H →L[ℂ] H} (hY : Y ∈ N.commutant) (i j : Fin d) :
    (star (A i j)) (Y ψ) =
      if j = φ.zero then ((φ.α i : ℝ) : ℂ)⁻¹ • Y (B i φ.zero ψ) else 0 := by
  rw [comm_of φ N A B ψ hb (star_mem (hb.1 i j)) hY, bip_Astarψ φ N A B ψ hb]
  split_ifs
  · rw [map_smul]
  · rw [map_zero]

end OneSided

section Support

variable {d : ℕ} (N : VonNeumannAlgebra H) (ψ : H)

lemma starProj_congr {K₁ K₂ : Submodule ℂ H} (h : K₁ = K₂) [K₁.HasOrthogonalProjection]
    [K₂.HasOrthogonalProjection] : K₁.starProjection = K₂.starProjection := by
  subst h; rfl

lemma proj_zero_of_marg {X : H →L[ℂ] H} (hX : IsStarProjection X) (h0 : marginal ψ X = 0) :
    X ψ = 0 := by
  have e : marginal ψ X = ((‖X ψ‖ ^ 2 : ℝ) : ℂ) := by
    have : X = star X * X := by rw [hX.isSelfAdjoint.star_eq, hX.isIdempotentElem.eq]
    rw [this, marginal_star_mul, ← this]
  rw [e] at h0
  have : ‖X ψ‖ ^ 2 = 0 := by exact_mod_cast h0
  exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this)

/-- the support of the vector state on `N` is `[N' ψ]` -/
lemma support_eq : supportSubspace (N : Set (H →L[ℂ] H)) ψ = Ksub N.commutant ψ := by
  set L := Ksub N.commutant ψ with hL
  have hnull : nullSubspace (N : Set (H →L[ℂ] H)) ψ ≤ (Dsub N.commutant ψ)ᗮ := by
    unfold nullSubspace
    refine iSup₂_le (fun X hX => ?_)
    rintro u ⟨w, rfl⟩
    rw [Submodule.mem_orthogonal]
    rintro v ⟨Y, hY, rfl⟩
    have hY' : Y ∈ N.commutant := (mem_Msub N.commutant).mp hY
    have hXψ := proj_zero_of_marg ψ hX.2.1 hX.2.2
    show ⟪Y ψ, X w⟫_ℂ = 0
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
      hX.2.1.isSelfAdjoint.star_eq]
    have hc := VonNeumannAlgebra.mem_commutant_iff.mp hY' X hX.1
    have : X (Y ψ) = Y (X ψ) := congrArg (fun F : H →L[ℂ] H => F ψ) hc
    rw [this, hXψ, map_zero, inner_zero_left]
  apply le_antisymm
  · -- `null⊥ ≤ L`
    have hLperp : Lᗮ ≤ nullSubspace (N : Set (H →L[ℂ] H)) ψ := by
      intro u hu
      set Q : H →L[ℂ] H := 1 - L.starProjection with hQ
      have hQu : Q u = u := by
        rw [hQ, ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply,
          (Submodule.starProjection_apply_eq_zero_iff L).mpr hu, sub_zero]
      have hQN : Q ∈ N := by
        rw [← VonNeumannAlgebra.commutant_commutant N, VonNeumannAlgebra.mem_commutant_iff]
        intro g hg
        ext v
        rw [hQ, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply,
          ContinuousLinearMap.sub_apply, ContinuousLinearMap.sub_apply,
          ContinuousLinearMap.one_apply, ContinuousLinearMap.one_apply, map_sub,
          proj_comm N.commutant ψ hg v]
      have hψL : ψ ∈ L := by
        have := mem_Ksub N.commutant ψ (one_mem N.commutant)
        rwa [ContinuousLinearMap.one_apply] at this
      have hQm : marginal ψ Q = 0 := by
        unfold marginal
        rw [hQ, ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply,
          (Submodule.starProjection_eq_self_iff (K := L)).mpr hψL, sub_self, inner_zero_right]
      have hQp : IsStarProjection Q := isStarProjection_one_sub_iff.mpr isStarProjection_starProjection
      unfold nullSubspace
      exact (le_iSup₂ (f := fun (X : H →L[ℂ] H)
        (_ : X ∈ (N : Set (H →L[ℂ] H)) ∧ IsStarProjection X ∧ marginal ψ X = 0) =>
          LinearMap.range (X : H →ₗ[ℂ] H)) Q ⟨hQN, hQp, hQm⟩) ⟨u, hQu⟩
    unfold supportSubspace
    calc (nullSubspace (N : Set (H →L[ℂ] H)) ψ)ᗮ ≤ Lᗮᗮ := Submodule.orthogonal_le hLperp
      _ = L := Submodule.orthogonal_orthogonal L
  · -- `L ≤ null⊥`
    unfold supportSubspace
    refine Submodule.topologicalClosure_minimal _ ?_ (Submodule.isClosed_orthogonal _)
    exact (Submodule.le_orthogonal_orthogonal _).trans (Submodule.orthogonal_le hnull)

lemma supportProj_eq : supportProj (N : Set (H →L[ℂ] H)) ψ = (Ksub N.commutant ψ).starProjection := by
  unfold supportProj
  exact starProj_congr (support_eq N ψ)

end Support

section OneSided2

variable {d : ℕ} (φ : SchmidtState d) (N : VonNeumannAlgebra H) (A B : BlockMat d H) (ψ : H)

lemma closure_ind {L : Submodule ℂ H} (hL : IsClosed (L : Set H))
    (h : ∀ Y ∈ N.commutant, Y ψ ∈ L) : Ksub N.commutant ψ ≤ L := by
  refine Submodule.topologicalClosure_minimal _ ?_ hL
  rintro _ ⟨Y, hY, rfl⟩
  exact h Y ((mem_Msub N.commutant).mp hY)

/-- uniqueness of Alice's first column on `[N'ψ]` -/
lemma bip_unique (hb : IsBipartite N φ A B ψ) (A' : BlockMat d H) (hb' : IsBipartite N φ A' B ψ)
    (i : Fin d) (x : H) (hx : x ∈ Ksub N.commutant ψ) : A' i φ.zero x = A i φ.zero x := by
  have h := closure_ind N ψ (L := LinearMap.ker ((A' i φ.zero - A i φ.zero : H →L[ℂ] H) : H →ₗ[ℂ] H))
    (ContinuousLinearMap.isClosed_ker _) (fun Y hY => by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.sub_apply, sub_eq_zero,
        comm_of φ N A' B ψ hb' (hb'.1 i φ.zero) hY, comm_of φ N A B ψ hb (hb.1 i φ.zero) hY,
        bip_Aψ φ N A' B ψ hb' i, bip_Aψ φ N A B ψ hb i]) hx
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.sub_apply, sub_eq_zero] at h
  exact h

lemma Ksub_closed : IsClosed (Ksub N.commutant ψ : Set H) := Submodule.isClosed_topologicalClosure _

/-- `[N'ψ]` reduces `A_{i0}` -/
lemma bip_reduce (hb : IsBipartite N φ A B ψ) (i : Fin d) (x : H) (hx : x ∈ Ksub N.commutant ψ) :
    A i φ.zero x ∈ Ksub N.commutant ψ ∧ (star (A i φ.zero)) x ∈ Ksub N.commutant ψ := by
  constructor
  · have h := closure_ind N ψ (L := (Ksub N.commutant ψ).comap ((A i φ.zero : H →L[ℂ] H) : H →ₗ[ℂ] H))
      ((Ksub_closed N ψ).preimage (A i φ.zero).continuous) (fun Y hY => by
        rw [Submodule.mem_comap, ContinuousLinearMap.coe_coe,
          comm_of φ N A B ψ hb (hb.1 i φ.zero) hY, bip_Aψ φ N A B ψ hb i, map_smul]
        refine Submodule.smul_mem _ _ ?_
        have := mem_Ksub N.commutant ψ (mul_mem hY (star_mem (hb.2.1 i φ.zero)))
        exact this) hx
    exact h
  · have h := closure_ind N ψ
      (L := (Ksub N.commutant ψ).comap (((star (A i φ.zero)) : H →L[ℂ] H) : H →ₗ[ℂ] H))
      ((Ksub_closed N ψ).preimage (star (A i φ.zero)).continuous) (fun Y hY => by
        rw [Submodule.mem_comap, ContinuousLinearMap.coe_coe, bip_22 φ N A B ψ hb hY, if_pos rfl]
        refine Submodule.smul_mem _ _ ?_
        exact mem_Ksub N.commutant ψ (mul_mem hY (hb.2.1 i φ.zero))) hx
    exact h

lemma bip_AAstar (hb : IsBipartite N φ A B ψ) (j : Fin d) (x : H) (hx : x ∈ Ksub N.commutant ψ) :
    A j φ.zero ((star (A j φ.zero)) x) = x := by
  have hα : ((φ.α j : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (φ.pos j).ne'
  have h := closure_ind N ψ
    (L := LinearMap.ker ((A j φ.zero * star (A j φ.zero) - 1 : H →L[ℂ] H) : H →ₗ[ℂ] H))
    (ContinuousLinearMap.isClosed_ker _) (fun Y hY => by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.mul_apply, ContinuousLinearMap.one_apply, sub_eq_zero,
        bip_22 φ N A B ψ hb hY, if_pos rfl, map_smul,
        comm_of φ N A B ψ hb (hb.1 j φ.zero) hY, bip_AB φ N A B ψ hb, if_pos rfl, map_smul,
        smul_smul, inv_mul_cancel₀ hα, one_smul]) hx
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.mul_apply, ContinuousLinearMap.one_apply, sub_eq_zero] at h
  exact h

lemma bip_sumAA (hb : IsBipartite N φ A B ψ) (x : H) (hx : x ∈ Ksub N.commutant ψ) :
    ∑ i, (star (A i φ.zero)) (A i φ.zero x) = x := by
  have h := closure_ind N ψ
    (L := LinearMap.ker ((∑ i, star (A i φ.zero) * A i φ.zero - 1 : H →L[ℂ] H) : H →ₗ[ℂ] H))
    (ContinuousLinearMap.isClosed_ker _) (fun Y hY => by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.one_apply, sub_eq_zero]
      have hsA := bip_sumA φ N A B ψ hb
      have hc : (∑ i, star (A i φ.zero) * A i φ.zero) (Y ψ) =
          Y ((∑ i, star (A i φ.zero) * A i φ.zero) ψ) := by
        have hmem : (∑ i, star (A i φ.zero) * A i φ.zero) ∈ N :=
          sum_mem (fun i _ => mul_mem (star_mem (hb.1 i φ.zero)) (hb.1 i φ.zero))
        exact comm_of φ N A B ψ hb hmem hY ψ
      rw [hc, hsA]) hx
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.one_apply, sub_eq_zero, ContinuousLinearMap.sum_apply] at h
  simpa only [ContinuousLinearMap.mul_apply] using h

lemma psi_mem (hb : IsBipartite N φ A B ψ) : ψ ∈ Ksub N.commutant ψ := by
  have := mem_Ksub N.commutant ψ (one_mem N.commutant)
  rwa [ContinuousLinearMap.one_apply] at this

/-- equation (2.3), one-sided -/
lemma bip_23 (hb : IsBipartite N φ A B ψ) {X : H →L[ℂ] H} (hX : X ∈ N) (i j : Fin d) :
    marginal ψ (star (A i φ.zero) * X * A j φ.zero) =
      marginal ψ ((Ksub N.commutant ψ).starProjection * star (A i φ.zero) *
        (Ksub N.commutant ψ).starProjection * X *
        star ((Ksub N.commutant ψ).starProjection * star (A i φ.zero) *
          (Ksub N.commutant ψ).starProjection |> fun _ =>
          (Ksub N.commutant ψ).starProjection * star (A j φ.zero) *
            (Ksub N.commutant ψ).starProjection)) := by
  set L := Ksub N.commutant ψ
  set P := L.starProjection with hPdef
  have hPs : star P = P := (isSelfAdjoint_starProjection L).star_eq
  have hstar : star (P * star (A j φ.zero) * P) = P * A j φ.zero * P := by
    rw [star_mul, star_mul, hPs, star_star, mul_assoc]
  show _ = marginal ψ (P * star (A i φ.zero) * P * X * star (P * star (A j φ.zero) * P))
  rw [hstar]
  have hψL := psi_mem φ N A B ψ hb
  have hPψ : P ψ = ψ := (Submodule.starProjection_eq_self_iff (K := L)).mpr hψL
  have hAjψ : P (A j φ.zero ψ) = A j φ.zero ψ :=
    (Submodule.starProjection_eq_self_iff (K := L)).mpr (bip_reduce φ N A B ψ hb j ψ hψL).1
  have hAiψ : P (A i φ.zero ψ) = A i φ.zero ψ :=
    (Submodule.starProjection_eq_self_iff (K := L)).mpr (bip_reduce φ N A B ψ hb i ψ hψL).1
  unfold marginal
  simp only [ContinuousLinearMap.mul_apply]
  rw [hPψ, hAjψ, ← Submodule.inner_starProjection_left_eq_right, hPψ,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.adjoint_inner_right, ← Submodule.inner_starProjection_left_eq_right,
    hAiψ]

lemma bip_cuntz1 (hb : IsBipartite N φ A B ψ) (j : Fin d) :
    star ((Ksub N.commutant ψ).starProjection * star (A j φ.zero) *
      (Ksub N.commutant ψ).starProjection) *
    ((Ksub N.commutant ψ).starProjection * star (A j φ.zero) *
      (Ksub N.commutant ψ).starProjection) = (Ksub N.commutant ψ).starProjection := by
  set L := Ksub N.commutant ψ
  set P := L.starProjection with hPdef
  have hPs : star P = P := (isSelfAdjoint_starProjection L).star_eq
  have hstar : star (P * star (A j φ.zero) * P) = P * A j φ.zero * P := by
    rw [star_mul, star_mul, hPs, star_star, mul_assoc]
  rw [hstar]
  ext x
  have hu : P x ∈ L := Submodule.starProjection_apply_mem L x
  have h1 := (bip_reduce φ N A B ψ hb j (P x) hu).2
  have hP1 : P ((star (A j φ.zero)) (P x)) = (star (A j φ.zero)) (P x) :=
    (Submodule.starProjection_eq_self_iff (K := L)).mpr h1
  have hAA := bip_AAstar φ N A B ψ hb j (P x) hu
  have hPP : P (P x) = P x := (Submodule.starProjection_eq_self_iff (K := L)).mpr hu
  simp only [ContinuousLinearMap.mul_apply]
  rw [hP1, hP1, hAA, hPP]

lemma bip_cuntz2 (hb : IsBipartite N φ A B ψ) :
    ∑ i, ((Ksub N.commutant ψ).starProjection * star (A i φ.zero) *
      (Ksub N.commutant ψ).starProjection) *
      star ((Ksub N.commutant ψ).starProjection * star (A i φ.zero) *
      (Ksub N.commutant ψ).starProjection) = (Ksub N.commutant ψ).starProjection := by
  set L := Ksub N.commutant ψ
  set P := L.starProjection with hPdef
  have hPs : star P = P := (isSelfAdjoint_starProjection L).star_eq
  have hstar : ∀ i, star (P * star (A i φ.zero) * P) = P * A i φ.zero * P := by
    intro i; rw [star_mul, star_mul, hPs, star_star, mul_assoc]
  simp_rw [hstar]
  ext x
  have hu : P x ∈ L := Submodule.starProjection_apply_mem L x
  have hPP : P (P x) = P x := (Submodule.starProjection_eq_self_iff (K := L)).mpr hu
  rw [ContinuousLinearMap.sum_apply]
  have hterm : ∀ i, (P * star (A i φ.zero) * P * (P * A i φ.zero * P)) x =
      (star (A i φ.zero)) (A i φ.zero (P x)) := by
    intro i
    have h1 := (bip_reduce φ N A B ψ hb i (P x) hu).1
    have hP1 : P (A i φ.zero (P x)) = A i φ.zero (P x) :=
      (Submodule.starProjection_eq_self_iff (K := L)).mpr h1
    have h2 := (bip_reduce φ N A B ψ hb i (A i φ.zero (P x)) h1).2
    have hP2 : P ((star (A i φ.zero)) (A i φ.zero (P x))) = (star (A i φ.zero)) (A i φ.zero (P x)) :=
      (Submodule.starProjection_eq_self_iff (K := L)).mpr h2
    simp only [ContinuousLinearMap.mul_apply]
    rw [hP1, hP1, hP2]
  simp_rw [hterm]
  exact bip_sumAA φ N A B ψ hb (P x) hu

/-- swapping the roles of Alice and Bob -/
lemma bip_flip (hb : IsBipartite N φ A B ψ) : IsBipartite N.commutant φ B A ψ := by
  have hAB := bip_AB φ N A B ψ hb
  obtain ⟨hA, hB, hAc, hBc, hψ, heq⟩ := hb
  have hA' : ∀ i j, A i j ∈ N.commutant.commutant := by
    intro i j; rw [VonNeumannAlgebra.commutant_commutant]; exact hA i j
  have h25 := proposition_2_5 φ N.commutant B A ψ hB hA' hBc hAc hψ
  refine h25.1.mpr (fun i j => ?_)
  unfold marginal
  rw [ContinuousLinearMap.mul_apply]
  have hc : B i φ.zero (A j φ.zero ψ) = A j φ.zero (B i φ.zero ψ) :=
    (comm_of φ N A B ψ ⟨hA, hB, hAc, hBc, hψ, heq⟩ (hA j φ.zero) (hB i φ.zero) ψ).symm
  rw [hc, hAB j i]
  split_ifs with h1 h2 h2
  · subst h1
    rw [inner_smul_right, inner_self_eq_norm_sq_to_K, hψ]; simp
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · exact inner_zero_right _

end OneSided2

end W54
end ExactEmbezzlement

namespace ExactEmbezzlement
namespace W54

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

section Corner

variable (A : VonNeumannAlgebra H) (L : Submodule ℂ H) [L.HasOrthogonalProjection] [CompleteSpace L]

lemma inner_compress (X : H →L[ℂ] H) (u v : L) :
    ⟪u, compress L X v⟫_ℂ = ⟪(u : H), X v⟫_ℂ := by
  unfold compress
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  rfl

lemma unitary_inner {U : L →L[ℂ] L} (hU : U ∈ unitary (L →L[ℂ] L)) (u v : L) :
    ⟪U u, U v⟫_ℂ = ⟪u, v⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.mul_apply,
    ← ContinuousLinearMap.star_eq_adjoint, Unitary.star_mul_self_of_mem hU,
    ContinuousLinearMap.one_apply]

/-- generic: a closed subspace reducing `g` commutes with `g` -/
lemma proj_comm_gen (K : Submodule ℂ H) [K.HasOrthogonalProjection] (g : H →L[ℂ] H)
    (hg : ∀ k ∈ K, g k ∈ K) (hg' : ∀ k ∈ K, (star g) k ∈ K) (u : H) :
    K.starProjection (g u) = g (K.starProjection u) := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact hg _ (Submodule.starProjection_apply_mem _ u)
  · intro w hw
    rw [← map_sub, ← ContinuousLinearMap.adjoint_inner_right]
    have hw' : (ContinuousLinearMap.adjoint g) w ∈ K := by
      rw [← ContinuousLinearMap.star_eq_adjoint]; exact hg' w hw
    exact Submodule.starProjection_inner_eq_zero u _ hw'

/-- the vectors `a y` -/
def vA : A × L → H := fun p => (p.1 : H →L[ℂ] H) (p.2 : H)

/-- the vectors `a (U y)` -/
def vU (U : L →L[ℂ] L) : A × L → H := fun p => (p.1 : H →L[ℂ] H) ((U p.2 : L) : H)

noncomputable def e0 : ((A × L) →₀ ℂ) →ₗ[ℂ] H := Finsupp.linearCombination ℂ (vA A L)

noncomputable def fU (U : L →L[ℂ] L) : ((A × L) →₀ ℂ) →ₗ[ℂ] H :=
  Finsupp.linearCombination ℂ (vU A L U)

noncomputable def KA : Submodule ℂ H := (LinearMap.range (e0 A L)).topologicalClosure

instance KA_complete : CompleteSpace (KA A L) := by unfold KA; infer_instance

lemma mem_KA (x : (A × L) →₀ ℂ) : e0 A L x ∈ KA A L :=
  (LinearMap.range (e0 A L)).le_topologicalClosure (LinearMap.mem_range_self _ x)

noncomputable def eA : ((A × L) →₀ ℂ) →ₗ[ℂ] KA A L :=
  LinearMap.codRestrict (KA A L) (e0 A L) (mem_KA A L)

lemma eA_dense : DenseRange (eA A L) := by
  rw [DenseRange, Subtype.dense_iff]
  intro k hk
  have hk' : k ∈ closure (LinearMap.range (e0 A L) : Set H) := by
    rw [← Submodule.topologicalClosure_coe]; exact hk
  refine closure_mono ?_ hk'
  rintro _ ⟨x, rfl⟩
  exact ⟨eA A L x, ⟨x, rfl⟩, rfl⟩

lemma vU_inner (U : L →L[ℂ] L) (hU : U ∈ unitary (L →L[ℂ] L))
    (hc : ∀ a ∈ A, compress L a * U = U * compress L a) (p p' : A × L) :
    ⟪vU A L U p, vU A L U p'⟫_ℂ = ⟪vA A L p, vA A L p'⟫_ℂ := by
  unfold vU vA
  have hm : star (p.1 : H →L[ℂ] H) * (p'.1 : H →L[ℂ] H) ∈ A := mul_mem (star_mem p.1.2) p'.1.2
  have h1 : ∀ u v : L, ⟪(p.1 : H →L[ℂ] H) (u : H), (p'.1 : H →L[ℂ] H) (v : H)⟫_ℂ =
      ⟪u, compress L (star (p.1 : H →L[ℂ] H) * (p'.1 : H →L[ℂ] H)) v⟫_ℂ := by
    intro u v
    rw [inner_compress, ContinuousLinearMap.mul_apply, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right]
  rw [h1, h1]
  have hcomm := congrArg (fun F : L →L[ℂ] L => F p'.2) (hc _ hm)
  simp only [ContinuousLinearMap.mul_apply] at hcomm
  rw [hcomm, unitary_inner L hU]

lemma fU_inner (U : L →L[ℂ] L) (hU : U ∈ unitary (L →L[ℂ] L))
    (hc : ∀ a ∈ A, compress L a * U = U * compress L a) (x x' : (A × L) →₀ ℂ) :
    ⟪fU A L U x, fU A L U x'⟫_ℂ = ⟪e0 A L x, e0 A L x'⟫_ℂ := by
  unfold fU e0
  rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
    Finsupp.linearCombination_apply, Finsupp.linearCombination_apply]
  simp only [Finsupp.sum, sum_inner, inner_sum, inner_smul_left, inner_smul_right]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  congr 1
  refine Finset.sum_congr rfl (fun p' _ => ?_)
  rw [vU_inner A L U hU hc p' p]

lemma fU_norm (U : L →L[ℂ] L) (hU : U ∈ unitary (L →L[ℂ] L))
    (hc : ∀ a ∈ A, compress L a * U = U * compress L a) (x : (A × L) →₀ ℂ) :
    ‖fU A L U x‖ = ‖eA A L x‖ := by
  have h := fU_inner A L U hU hc x x
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have h2 : ‖fU A L U x‖ ^ 2 = ‖e0 A L x‖ ^ 2 := by exact_mod_cast h
  rw [show ‖eA A L x‖ = ‖e0 A L x‖ from rfl]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h2

noncomputable def FU (U : L →L[ℂ] L) : KA A L →L[ℂ] H := (fU A L U).extendOfNorm (eA A L)

lemma FU_eA (U : L →L[ℂ] L) (hU : U ∈ unitary (L →L[ℂ] L))
    (hc : ∀ a ∈ A, compress L a * U = U * compress L a) (x : (A × L) →₀ ℂ) :
    FU A L U (eA A L x) = fU A L U x :=
  LinearMap.extendOfNorm_eq (eA_dense A L)
    ⟨1, fun x => by rw [one_mul]; exact (fU_norm A L U hU hc x).le⟩ x

noncomputable def XU (U : L →L[ℂ] L) : H →L[ℂ] H :=
  (FU A L U).comp (KA A L).orthogonalProjectionOnto

/-- left multiplication by `g ∈ A` on the index set -/
def mulIdx {g : H →L[ℂ] H} (hg : g ∈ A) : A × L → A × L :=
  fun p => (⟨g * (p.1 : H →L[ℂ] H), mul_mem hg p.1.2⟩, p.2)

lemma e0_map {g : H →L[ℂ] H} (hg : g ∈ A) (x : (A × L) →₀ ℂ) :
    e0 A L (Finsupp.mapDomain (mulIdx A L hg) x) = g (e0 A L x) := by
  unfold e0
  rw [Finsupp.linearCombination_mapDomain]
  have := Finsupp.apply_linearCombination ℂ (g : H →ₗ[ℂ] H) (vA A L) x
  rw [ContinuousLinearMap.coe_coe] at this
  rw [this]
  rfl

lemma fU_map (U : L →L[ℂ] L) {g : H →L[ℂ] H} (hg : g ∈ A) (x : (A × L) →₀ ℂ) :
    fU A L U (Finsupp.mapDomain (mulIdx A L hg) x) = g (fU A L U x) := by
  unfold fU
  rw [Finsupp.linearCombination_mapDomain]
  have := Finsupp.apply_linearCombination ℂ (g : H →ₗ[ℂ] H) (vU A L U) x
  rw [ContinuousLinearMap.coe_coe] at this
  rw [this]
  rfl

lemma KA_inv {g : H →L[ℂ] H} (hg : g ∈ A) {k : H} (hk : k ∈ KA A L) : g k ∈ KA A L := by
  have hk' : k ∈ closure (LinearMap.range (e0 A L) : Set H) := by
    rw [← Submodule.topologicalClosure_coe]; exact hk
  have := map_mem_closure g.continuous hk' (t := (LinearMap.range (e0 A L) : Set H)) (by
    rintro _ ⟨x, rfl⟩
    exact ⟨Finsupp.mapDomain (mulIdx A L hg) x, e0_map A L hg x⟩)
  rw [← Submodule.topologicalClosure_coe] at this
  exact this

lemma FU_comm (U : L →L[ℂ] L) (hU : U ∈ unitary (L →L[ℂ] L))
    (hc : ∀ a ∈ A, compress L a * U = U * compress L a) {g : H →L[ℂ] H} (hg : g ∈ A)
    (k : KA A L) : FU A L U ⟨g k, KA_inv A L hg k.2⟩ = g (FU A L U k) := by
  have hcont : Continuous (fun k : KA A L => (⟨g k, KA_inv A L hg k.2⟩ : KA A L)) :=
    (g.continuous.comp continuous_subtype_val).subtype_mk _
  refine DenseRange.induction_on (eA_dense A L) k
    (p := fun k => FU A L U ⟨g k, KA_inv A L hg k.2⟩ = g (FU A L U k))
    (isClosed_eq ((FU A L U).continuous.comp hcont)
      (g.continuous.comp (FU A L U).continuous)) (fun x => ?_)
  show FU A L U ⟨g (eA A L x), _⟩ = g (FU A L U (eA A L x))
  have : (⟨g (eA A L x), KA_inv A L hg (eA A L x).2⟩ : KA A L) =
      eA A L (Finsupp.mapDomain (mulIdx A L hg) x) := by
    ext; exact (e0_map A L hg x).symm
  rw [this, FU_eA A L U hU hc, FU_eA A L U hU hc, fU_map]

lemma XU_mem (U : L →L[ℂ] L) (hU : U ∈ unitary (L →L[ℂ] L))
    (hc : ∀ a ∈ A, compress L a * U = U * compress L a) : XU A L U ∈ A.commutant := by
  rw [VonNeumannAlgebra.mem_commutant_iff]
  intro g hg
  ext u
  rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply]
  unfold XU
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  have e : (KA A L).orthogonalProjectionOnto (g u) =
      ⟨g ((KA A L).orthogonalProjectionOnto u), KA_inv A L hg
        ((KA A L).orthogonalProjectionOnto u).2⟩ := by
    ext
    rw [Submodule.coe_orthogonalProjectionOnto_apply,
      proj_comm_gen (KA A L) g (fun k hk => KA_inv A L hg hk)
        (fun k hk => KA_inv A L (star_mem hg) hk) u]
    rfl
  rw [e, FU_comm A L U hU hc hg]

lemma XU_apply (U : L →L[ℂ] L) (hU : U ∈ unitary (L →L[ℂ] L))
    (hc : ∀ a ∈ A, compress L a * U = U * compress L a) (y : L) :
    XU A L U (y : H) = (U y : H) := by
  set p : A × L := (⟨1, one_mem A⟩, y)
  have he : e0 A L (Finsupp.single p 1) = (y : H) := by
    unfold e0; rw [Finsupp.linearCombination_single, one_smul]; rfl
  have hmem : (y : H) ∈ KA A L := he ▸ mem_KA A L _
  unfold XU
  rw [ContinuousLinearMap.comp_apply,
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (K := KA A L) ⟨(y : H), hmem⟩]
  have : (⟨(y : H), hmem⟩ : KA A L) = eA A L (Finsupp.single p 1) := by
    ext; exact he.symm
  rw [this, FU_eA A L U hU hc]
  unfold fU
  rw [Finsupp.linearCombination_single, one_smul]
  rfl

lemma compress_star (a : H →L[ℂ] H) : star (compress L a) = compress L (star a) := by
  ext1 u
  apply ext_inner_right ℂ
  intro v
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
    inner_compress, ← inner_conj_symm (compress L (star a) u) v, inner_compress,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right, inner_conj_symm]

/-- **commutant of a corner**: an operator on `L` commuting with all compressions of `A`
extends to an element of `A'` -/
lemma corner (T : L →L[ℂ] L) (hT : ∀ a ∈ A, compress L a * T = T * compress L a) :
    ∃ X ∈ A.commutant, ∀ y : L, X (y : H) = (T y : H) := by
  set S : Set (L →L[ℂ] L) := (compress L) '' (A : Set (H →L[ℂ] H)) with hS
  set C := StarSubalgebra.centralizer ℂ S with hC
  have hCcl : IsClosed (C : Set (L →L[ℂ] L)) := by
    rw [hC, StarSubalgebra.coe_centralizer]
    have e : (S ∪ star S).centralizer = ⋂ g ∈ S ∪ star S, {z : L →L[ℂ] L | g * z = z * g} := by
      ext z; simp only [Set.mem_centralizer_iff, Set.mem_iInter, Set.mem_setOf_eq]
    rw [e]
    exact isClosed_biInter (fun g _ => isClosed_eq
      ((ContinuousLinearMap.compL ℂ L L L g).continuous.congr (fun z => rfl))
      (((ContinuousLinearMap.compL ℂ L L L).flip g).continuous.congr (fun z => rfl)))
  have hmemC : ∀ Z : L →L[ℂ] L, (∀ a ∈ A, compress L a * Z = Z * compress L a) → Z ∈ C := by
    intro Z hZ
    rw [hC, StarSubalgebra.mem_centralizer_iff]
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨hZ a ha, by rw [compress_star]; exact hZ _ (star_mem ha)⟩
  obtain ⟨u, c, hsum, -⟩ := CStarAlgebra.exists_sum_four_unitary (⟨T, hmemC T hT⟩ : C)
  have hu : ∀ l, ((u l : C) : L →L[ℂ] L) ∈ unitary (L →L[ℂ] L) := by
    intro l
    rw [Unitary.mem_iff]
    have h1 := Unitary.star_mul_self_of_mem (u l).2
    have h2 := Unitary.mul_star_self_of_mem (u l).2
    exact ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩
  have hcu : ∀ l, ∀ a ∈ A, compress L a * ((u l : C) : L →L[ℂ] L) =
      ((u l : C) : L →L[ℂ] L) * compress L a := by
    intro l a ha
    exact ((StarSubalgebra.mem_centralizer_iff ℂ).mp (u l : C).2 _ ⟨a, ha, rfl⟩).1
  choose Xl hXl using fun l => (⟨XU A L ((u l : C) : L →L[ℂ] L), XU_mem A L _ (hu l) (hcu l),
    XU_apply A L _ (hu l) (hcu l)⟩ : ∃ X ∈ A.commutant, ∀ y : L, X (y : H) =
      (((u l : C) : L →L[ℂ] L) y : H))
  refine ⟨∑ l, c l • Xl l, sum_mem (fun l _ => A.commutant.toStarSubalgebra.smul_mem (hXl l).1 (c l)), fun y => ?_⟩
  have hT' : T = ∑ l, c l • ((u l : C) : L →L[ℂ] L) := by
    have := congrArg Subtype.val hsum
    simpa using this
  rw [hT', ContinuousLinearMap.sum_apply, ContinuousLinearMap.sum_apply, Submodule.coe_sum]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, (hXl l).2 y,
    Submodule.coe_smul]

end Corner

section Prop214

variable {d : ℕ} (φ : SchmidtState d) (M : VonNeumannAlgebra H) (R : BlockMat d H) (ψ : H)

lemma mono_bip (h : IsMonopartite M φ R ψ) : IsBipartite M φ R (Tmat φ M R ψ) ψ :=
  (proposition_2_5 φ M R (Tmat φ M R ψ) ψ h.1 (Tmat_mem φ M R ψ h) h.2.1
    (Tmat_contr φ M R ψ h) h.2.2.1).1.mpr (Tmat_marg φ M R ψ h h.2.2.1)

lemma memL_iff {x : H} :
    x ∈ supportSubspace (M : Set (H →L[ℂ] H)) ψ ↔ x ∈ Ksub M.commutant ψ := by
  rw [support_eq]

lemma red_L (h : IsMonopartite M φ R ψ) (i : Fin d) (x : H)
    (hx : x ∈ supportSubspace (M : Set (H →L[ℂ] H)) ψ) :
    R i φ.zero x ∈ supportSubspace (M : Set (H →L[ℂ] H)) ψ ∧
      (star (R i φ.zero)) x ∈ supportSubspace (M : Set (H →L[ℂ] H)) ψ := by
  rw [memL_iff] at hx ⊢
  rw [memL_iff]
  exact bip_reduce φ M R (Tmat φ M R ψ) ψ (mono_bip φ M R ψ h) i x hx

lemma P_commR (h : IsMonopartite M φ R ψ) (i : Fin d) :
    (supportSubspace (M : Set (H →L[ℂ] H)) ψ).starProjection * R i φ.zero =
      R i φ.zero * (supportSubspace (M : Set (H →L[ℂ] H)) ψ).starProjection := by
  ext u
  exact proj_comm_gen _ (R i φ.zero) (fun k hk => (red_L φ M R ψ h i k hk).1)
    (fun k hk => (red_L φ M R ψ h i k hk).2) u

lemma P_commRs (h : IsMonopartite M φ R ψ) (i : Fin d) :
    (supportSubspace (M : Set (H →L[ℂ] H)) ψ).starProjection * star (R i φ.zero) =
      star (R i φ.zero) * (supportSubspace (M : Set (H →L[ℂ] H)) ψ).starProjection := by
  ext u
  exact proj_comm_gen _ (star (R i φ.zero)) (fun k hk => (red_L φ M R ψ h i k hk).2)
    (fun k hk => by rw [star_star]; exact (red_L φ M R ψ h i k hk).1) u

lemma P_kill (h : IsMonopartite M φ R ψ) (i j : Fin d) (hj : j ≠ φ.zero) :
    (supportSubspace (M : Set (H →L[ℂ] H)) ψ).starProjection * R i j = 0 := by
  have hb := mono_bip φ M R ψ h
  have hvan : ∀ k ∈ supportSubspace (M : Set (H →L[ℂ] H)) ψ, (star (R i j)) k = 0 := by
    intro k hk
    rw [memL_iff] at hk
    have hc := closure_ind M ψ
      (L := LinearMap.ker (((star (R i j)) : H →L[ℂ] H) : H →ₗ[ℂ] H))
      (ContinuousLinearMap.isClosed_ker _) (fun Y hY => by
        rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
          bip_22 φ M R (Tmat φ M R ψ) ψ hb hY, if_neg hj]) hk
    rwa [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hc
  ext x
  rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.zero_apply,
    Submodule.starProjection_apply_eq_zero_iff]
  intro k hk
  rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
    hvan k hk, inner_zero_left]

/-- compression is multiplicative when `P` commutes with the right factor -/
lemma compress_mul_right (L : Submodule ℂ H) [L.HasOrthogonalProjection] (X Y : H →L[ℂ] H)
    (hY : L.starProjection * Y = Y * L.starProjection) :
    compress L X * compress L Y = compress L (X * Y) := by
  ext y
  simp only [compress, ContinuousLinearMap.mul_apply, ContinuousLinearMap.comp_apply,
    Submodule.subtypeL_apply]
  have : ((L.orthogonalProjectionOnto (Y y)) : H) = Y y := by
    rw [Submodule.coe_orthogonalProjectionOnto_apply]
    have := congrArg (fun F : H →L[ℂ] H => F y) hY
    simp only [ContinuousLinearMap.mul_apply] at this
    rw [this, (Submodule.starProjection_eq_self_iff (K := L)).mpr y.2]
  rw [this]

/-- compression is multiplicative when `P` commutes with the left factor -/
lemma compress_mul_left (L : Submodule ℂ H) [L.HasOrthogonalProjection] (X Y : H →L[ℂ] H)
    (hX : L.starProjection * X = X * L.starProjection) :
    compress L X * compress L Y = compress L (X * Y) := by
  ext y
  simp only [compress, ContinuousLinearMap.mul_apply, ContinuousLinearMap.comp_apply,
    Submodule.subtypeL_apply]
  have e1 : X ((L.orthogonalProjectionOnto (Y y)) : H) = L.starProjection (X (Y y)) := by
    rw [Submodule.coe_orthogonalProjectionOnto_apply]
    have := congrArg (fun F : H →L[ℂ] H => F (Y y)) hX
    simp only [ContinuousLinearMap.mul_apply] at this
    rw [this]
  rw [e1]
  rw [Submodule.coe_orthogonalProjectionOnto_apply, Submodule.coe_orthogonalProjectionOnto_apply,
    ← ContinuousLinearMap.mul_apply, (Submodule.isIdempotentElem_starProjection L).eq]

lemma compress_apply_comm (L : Submodule ℂ H) [L.HasOrthogonalProjection] (g : H →L[ℂ] H)
    (hg : L.starProjection * g = g * L.starProjection) (w : L) : (compress L g w : H) = g w := by
  simp only [compress, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
    Submodule.coe_orthogonalProjectionOnto_apply]
  have := congrArg (fun F : H →L[ℂ] H => F w) hg
  simp only [ContinuousLinearMap.mul_apply] at this
  rw [this, (Submodule.starProjection_eq_self_iff (K := L)).mpr w.2]

lemma proj_apply_comm (L : Submodule ℂ H) [L.HasOrthogonalProjection] (g : H →L[ℂ] H)
    (hg : L.starProjection * g = g * L.starProjection) (u : H) :
    L.orthogonalProjectionOnto (g u) = compress L g (L.orthogonalProjectionOnto u) := by
  ext1
  rw [compress_apply_comm L g hg, Submodule.coe_orthogonalProjectionOnto_apply,
    Submodule.coe_orthogonalProjectionOnto_apply]
  have := congrArg (fun F : H →L[ℂ] H => F u) hg
  simp only [ContinuousLinearMap.mul_apply] at this
  exact this

/-- the extension `ι Z π` of an operator on `L` commutes with `g` when `Z` commutes with `PgP` -/
lemma ext_comm (L : Submodule ℂ H) [L.HasOrthogonalProjection] (g : H →L[ℂ] H)
    (hg : L.starProjection * g = g * L.starProjection) (Z : L →L[ℂ] L)
    (hZ : compress L g * Z = Z * compress L g) :
    g * (L.subtypeL ∘L Z ∘L L.orthogonalProjectionOnto) =
      (L.subtypeL ∘L Z ∘L L.orthogonalProjectionOnto) * g := by
  ext u
  simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
  rw [proj_apply_comm L g hg u]
  have := congrArg (fun F : L →L[ℂ] L => F (L.orthogonalProjectionOnto u)) hZ
  simp only [ContinuousLinearMap.mul_apply] at this
  rw [← this, compress_apply_comm L g hg]

end Prop214

end W54
end ExactEmbezzlement

namespace ExactEmbezzlement
namespace W54

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

section SelfTest

variable {d : ℕ} (φ : SchmidtState d) (M : VonNeumannAlgebra H) (R T : BlockMat d H) (ψ : H)

lemma Ksub_maps (A : VonNeumannAlgebra H) (g : H →L[ℂ] H) (h : ∀ X ∈ A, g (X ψ) ∈ Ksub A ψ) :
    ∀ x ∈ Ksub A ψ, g x ∈ Ksub A ψ := by
  intro x hx
  have := Submodule.topologicalClosure_minimal (Dsub A ψ)
    (t := (Ksub A ψ).comap (g : H →ₗ[ℂ] H)) (by
      rintro _ ⟨X, hX, rfl⟩; exact h X ((mem_Msub A).mp hX))
    ((Submodule.isClosed_topologicalClosure _).preimage g.continuous) hx
  exact this

lemma Ksub_eq (A : VonNeumannAlgebra H) (f g : H →L[ℂ] H) (h : ∀ X ∈ A, f (X ψ) = g (X ψ)) :
    ∀ x ∈ Ksub A ψ, f x = g x := by
  intro x hx
  have := Submodule.topologicalClosure_minimal (Dsub A ψ)
    (t := LinearMap.ker ((f - g : H →L[ℂ] H) : H →ₗ[ℂ] H)) (by
      rintro _ ⟨X, hX, rfl⟩
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.sub_apply, sub_eq_zero]
      exact h X ((mem_Msub A).mp hX))
    (ContinuousLinearMap.isClosed_ker _) hx
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.sub_apply,
    sub_eq_zero] at this
  exact this

lemma psi_Ksub (A : VonNeumannAlgebra H) : ψ ∈ Ksub A ψ := by
  have := mem_Ksub A ψ (one_mem A)
  rwa [ContinuousLinearMap.one_apply] at this

lemma comm_apply {A : VonNeumannAlgebra H} {g z : H →L[ℂ] H} (hg : g ∈ A) (hz : z ∈ A.commutant)
    (v : H) : g (z v) = z (g v) :=
  congrArg (fun F : H →L[ℂ] H => F v) (VonNeumannAlgebra.mem_commutant_iff.mp hz g hg)

lemma R_mem_colAlg (i : Fin d) : R i φ.zero ∈ colAlg φ R := by
  show R i φ.zero ∈ (commutantVN _).commutant
  rw [VonNeumannAlgebra.mem_commutant_iff]
  intro g hg
  exact ((StarSubalgebra.mem_centralizer_iff ℂ).mp hg _ ⟨i, rfl⟩).1.symm

lemma colAlg_le (hR : ∀ i j, R i j ∈ M) {X : H →L[ℂ] H} (hX : X ∈ colAlg φ R) : X ∈ M := by
  rw [← VonNeumannAlgebra.commutant_commutant M, VonNeumannAlgebra.mem_commutant_iff]
  intro g hg
  have hgS : g ∈ commutantVN (Set.range fun i => R i φ.zero) := by
    show g ∈ StarSubalgebra.centralizer ℂ _
    rw [StarSubalgebra.mem_centralizer_iff]
    rintro _ ⟨i, rfl⟩
    exact ⟨VonNeumannAlgebra.mem_commutant_iff.mp hg _ (hR i φ.zero),
      VonNeumannAlgebra.mem_commutant_iff.mp hg _ (star_mem (hR i φ.zero))⟩
  exact VonNeumannAlgebra.mem_commutant_iff.mp hX g hgS

lemma comm_le (hR : ∀ i j, R i j ∈ M) {Y : H →L[ℂ] H} (hY : Y ∈ M.commutant) :
    Y ∈ (colAlg φ R).commutant := by
  rw [VonNeumannAlgebra.mem_commutant_iff]
  intro g hg
  exact VonNeumannAlgebra.mem_commutant_iff.mp hY g (colAlg_le φ M R hR hg)

lemma memQ_iff {x : H} : x ∈ qSubspace (colAlg φ R) ψ ↔
    x ∈ Ksub (colAlg φ R).commutant ψ ∧ x ∈ Ksub (colAlg φ R) ψ := by
  unfold qSubspace
  rw [Submodule.mem_inf, support_eq, support_eq, VonNeumannAlgebra.commutant_commutant]

lemma psi_Q : ψ ∈ qSubspace (colAlg φ R) ψ :=
  (memQ_iff φ R ψ).mpr ⟨psi_Ksub ψ _, psi_Ksub ψ _⟩

/-- `R_{i0}ψ = α_i T_{i0}^*ψ` and `R_{i0}^*ψ = α_i^{-1} T_{i0}ψ`, etc. -/
lemma starT_psi (hb : IsBipartite M φ R T ψ) (i : Fin d) :
    (star (T i φ.zero)) ψ = ((φ.α i : ℝ) : ℂ)⁻¹ • R i φ.zero ψ := by
  have hα : ((φ.α i : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (φ.pos i).ne'
  rw [bip_Aψ φ M R T ψ hb i, smul_smul, inv_mul_cancel₀ hα, one_smul]

lemma starR_psi (hb : IsBipartite M φ R T ψ) (i : Fin d) :
    (star (R i φ.zero)) ψ = ((φ.α i : ℝ) : ℂ)⁻¹ • T i φ.zero ψ := by
  have hα : ((φ.α i : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (φ.pos i).ne'
  rw [bip_Bψ φ M R T ψ hb i, smul_smul, inv_mul_cancel₀ hα, one_smul]

/-- the four families of operators preserving `Q` -/
lemma Q_inv (hb : IsBipartite M φ R T ψ) (g : H →L[ℂ] H)
    (hg : (∃ i, g = R i φ.zero) ∨ (∃ i, g = star (R i φ.zero)) ∨ (∃ i, g = T i φ.zero) ∨
      (∃ i, g = star (T i φ.zero))) (x : H) (hx : x ∈ qSubspace (colAlg φ R) ψ) :
    g x ∈ qSubspace (colAlg φ R) ψ := by
  set N := colAlg φ R
  have hR := hb.1
  have hTN : ∀ i, T i φ.zero ∈ N.commutant := fun i => comm_le φ M R hR (hb.2.1 i φ.zero)
  have hRN : ∀ i, R i φ.zero ∈ N := fun i => R_mem_colAlg φ R i
  rw [memQ_iff] at hx ⊢
  obtain ⟨h1, h2⟩ := hx
  constructor
  · refine Ksub_maps ψ N.commutant g (fun Y hY => ?_) x h1
    rcases hg with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
    · rw [comm_apply (hRN i) hY, bip_Aψ φ M R T ψ hb i, map_smul]
      exact Submodule.smul_mem _ _ (mem_Ksub N.commutant ψ (mul_mem hY (star_mem (hTN i))))
    · rw [comm_apply (star_mem (hRN i)) hY, starR_psi φ M R T ψ hb i, map_smul]
      exact Submodule.smul_mem _ _ (mem_Ksub N.commutant ψ (mul_mem hY (hTN i)))
    · exact mem_Ksub N.commutant ψ (mul_mem (hTN i) hY)
    · exact mem_Ksub N.commutant ψ (mul_mem (star_mem (hTN i)) hY)
  · refine Ksub_maps ψ N g (fun X hX => ?_) x h2
    rcases hg with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact mem_Ksub N ψ (mul_mem (hRN i) hX)
    · exact mem_Ksub N ψ (mul_mem (star_mem (hRN i)) hX)
    · rw [← comm_apply hX (hTN i), bip_Bψ φ M R T ψ hb i, map_smul]
      exact Submodule.smul_mem _ _ (mem_Ksub N ψ (mul_mem hX (star_mem (hRN i))))
    · rw [← comm_apply hX (star_mem (hTN i)), starT_psi φ M R T ψ hb i, map_smul]
      exact Submodule.smul_mem _ _ (mem_Ksub N ψ (mul_mem hX (hRN i)))

/-- Cuntz relations of `R` on `Q` -/
lemma cuntzR1 (hb : IsBipartite M φ R T ψ) (i j : Fin d) (x : H)
    (hx : x ∈ qSubspace (colAlg φ R) ψ) :
    R i φ.zero ((star (R j φ.zero)) x) = if i = j then x else 0 := by
  set N := colAlg φ R
  have hTN : ∀ i, T i φ.zero ∈ N.commutant := fun i => comm_le φ M R hb.1 (hb.2.1 i φ.zero)
  have hRN : ∀ i, R i φ.zero ∈ N := fun i => R_mem_colAlg φ R i
  have h1 := ((memQ_iff φ R ψ).mp hx).1
  have hα : ((φ.α j : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (φ.pos j).ne'
  have := Ksub_eq ψ N.commutant (R i φ.zero * star (R j φ.zero))
    (if i = j then (1 : H →L[ℂ] H) else 0) (fun Y hY => by
      rw [ContinuousLinearMap.mul_apply, comm_apply (star_mem (hRN j)) hY,
        comm_apply (hRN i) hY, starR_psi φ M R T ψ hb j, map_smul,
        bip_AB φ M R T ψ hb i j]
      split_ifs with hij
      · subst hij; rw [smul_smul, inv_mul_cancel₀ hα, one_smul, ContinuousLinearMap.one_apply]
      · rw [smul_zero, map_zero, ContinuousLinearMap.zero_apply]) x h1
  rw [ContinuousLinearMap.mul_apply] at this
  rw [this]
  split_ifs <;> simp

lemma cuntzR2 (hb : IsBipartite M φ R T ψ) (x : H) (hx : x ∈ qSubspace (colAlg φ R) ψ) :
    ∑ i, (star (R i φ.zero)) (R i φ.zero x) = x := by
  set N := colAlg φ R
  have hRN : ∀ i, R i φ.zero ∈ N := fun i => R_mem_colAlg φ R i
  have h1 := ((memQ_iff φ R ψ).mp hx).1
  have := Ksub_eq ψ N.commutant (∑ i, star (R i φ.zero) * R i φ.zero) 1 (fun Y hY => by
      have hmem : (∑ i, star (R i φ.zero) * R i φ.zero) ∈ N :=
        sum_mem (fun i _ => mul_mem (star_mem (hRN i)) (hRN i))
      rw [comm_apply hmem hY, bip_sumA φ M R T ψ hb, ContinuousLinearMap.one_apply]) x h1
  rw [ContinuousLinearMap.sum_apply, ContinuousLinearMap.one_apply] at this
  simpa only [ContinuousLinearMap.mul_apply] using this

/-- `V_μ = V_{μ_1} ⋯ V_{μ_m}` with `V_i = R_{i0}^*` -/
noncomputable def Vw (μ : List (Fin d)) : H →L[ℂ] H := wordProd (fun i => star (R i φ.zero)) μ

lemma Vw_nil : Vw φ R [] = 1 := rfl

lemma Vw_cons (i : Fin d) (μ : List (Fin d)) : Vw φ R (i :: μ) = star (R i φ.zero) * Vw φ R μ := by
  unfold Vw wordProd; rw [List.map_cons, List.prod_cons]

lemma Vw_append (μ ν : List (Fin d)) : Vw φ R (μ ++ ν) = Vw φ R μ * Vw φ R ν := by
  unfold Vw wordProd; rw [List.map_append, List.prod_append]

lemma star_Vw (μ : List (Fin d)) :
    star (Vw φ R μ) = wordProd (fun i => R i φ.zero) μ.reverse := by
  induction μ with
  | nil => simp [Vw, wordProd]
  | cons i μ ih =>
    rw [Vw_cons, star_mul, star_star, ih]
    unfold wordProd
    rw [List.reverse_cons, List.map_append, List.prod_append]
    simp

lemma Vw_mem (hR : ∀ i j, R i j ∈ M) (μ : List (Fin d)) : Vw φ R μ ∈ M := by
  induction μ with
  | nil => exact one_mem M
  | cons i μ ih => rw [Vw_cons]; exact mul_mem (star_mem (hR i φ.zero)) ih

lemma Vw_Q (hb : IsBipartite M φ R T ψ) (μ : List (Fin d)) (x : H)
    (hx : x ∈ qSubspace (colAlg φ R) ψ) : Vw φ R μ x ∈ qSubspace (colAlg φ R) ψ := by
  induction μ with
  | nil => rw [Vw_nil, ContinuousLinearMap.one_apply]; exact hx
  | cons i μ ih =>
    rw [Vw_cons, ContinuousLinearMap.mul_apply]
    exact Q_inv φ M R T ψ hb _ (Or.inr (Or.inl ⟨i, rfl⟩)) _ ih

lemma starVw_Q (hb : IsBipartite M φ R T ψ) (μ : List (Fin d)) (x : H)
    (hx : x ∈ qSubspace (colAlg φ R) ψ) : (star (Vw φ R μ)) x ∈ qSubspace (colAlg φ R) ψ := by
  induction μ generalizing x with
  | nil => rw [Vw_nil, star_one, ContinuousLinearMap.one_apply]; exact hx
  | cons i μ ih =>
    rw [Vw_cons, star_mul, star_star, ContinuousLinearMap.mul_apply]
    exact ih _ (Q_inv φ M R T ψ hb _ (Or.inl ⟨i, rfl⟩) _ hx)

/-- the protocol-independent quasi-free values `ω(V_α V_β^*)` -/
noncomputable def gq (α β : List (Fin d)) : ℂ :=
  if α = β then ((wordCoeff φ α ^ 2 : ℝ) : ℂ) else 0

lemma omega_VV (hb : IsBipartite M φ R T ψ) (α β : List (Fin d)) :
    ⟪ψ, Vw φ R α ((star (Vw φ R β)) ψ)⟫_ℂ = gq φ α β := by
  have hm := bip_to_mono φ M R T ψ hb
  have hψ := hb.2.2.2.2.1
  induction α generalizing β with
  | nil =>
    cases β with
    | nil =>
      rw [Vw_nil, star_one, ContinuousLinearMap.one_apply, ContinuousLinearMap.one_apply,
        inner_self_eq_norm_sq_to_K, hψ]
      simp [gq, wordCoeff]
    | cons j β =>
      rw [Vw_nil, ContinuousLinearMap.one_apply, star_Vw]
      have := lemma_3_1 φ M R ψ hm (j :: β).reverse (by simp)
      unfold marginal at this
      rw [this]
      simp [gq]
  | cons i α ih =>
    cases β with
    | nil =>
      rw [Vw_nil, star_one, ContinuousLinearMap.one_apply, ← inner_conj_symm,
        ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint, star_Vw]
      have := lemma_3_1 φ M R ψ hm (i :: α).reverse (by simp)
      unfold marginal at this
      rw [this]
      simp [gq]
    | cons j β =>
      have hX : Vw φ R α * star (Vw φ R β) ∈ M :=
        mul_mem (Vw_mem φ M R hb.1 α) (star_mem (Vw_mem φ M R hb.1 β))
      have hrel := hm.2.2.2 _ hX i j
      unfold marginal at hrel
      have e : Vw φ R (i :: α) ((star (Vw φ R (j :: β))) ψ) =
          (star (R i φ.zero) * (Vw φ R α * star (Vw φ R β)) * R j φ.zero) ψ := by
        rw [Vw_cons, Vw_cons, star_mul, star_star]
        simp only [ContinuousLinearMap.mul_apply]
      rw [e, hrel]
      have ih' := ih β
      rw [ContinuousLinearMap.mul_apply] at *
      split_ifs with hij
      · subst hij
        rw [ih']
        unfold gq wordCoeff
        simp only [List.cons.injEq, true_and, List.map_cons, List.prod_cons]
        split_ifs <;> push_cast <;> ring
      · unfold gq
        rw [if_neg (by intro h; exact hij (List.cons.inj h).1)]

/-- the protocol-independent Gram matrix of the word vectors -/
noncomputable def gr : List (Fin d) → List (Fin d) → List (Fin d) → List (Fin d) → ℂ
  | [], k, a, b => gq φ (a ++ k) b
  | (i :: m), [], a, b => gq φ a (b ++ i :: m)
  | (i :: m), (j :: k), a, b => if i = j then gr m k a b else 0

/-- word vectors `V_μ V_ν^* ψ` -/
noncomputable def wv (μ ν : List (Fin d)) : H := Vw φ R μ ((star (Vw φ R ν)) ψ)

lemma wv_Q (hb : IsBipartite M φ R T ψ) (μ ν : List (Fin d)) :
    wv φ R ψ μ ν ∈ qSubspace (colAlg φ R) ψ :=
  Vw_Q φ M R T ψ hb μ _ (starVw_Q φ M R T ψ hb ν ψ (psi_Q φ R ψ))

lemma inner_move (A : H →L[ℂ] H) (x y : H) : ⟪A x, y⟫_ℂ = ⟪x, (star A) y⟫_ℂ := by
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

lemma gram_eq (hb : IsBipartite M φ R T ψ) (μ κ a b : List (Fin d)) :
    ⟪wv φ R ψ μ a, wv φ R ψ κ b⟫_ℂ = gr φ μ κ a b := by
  induction μ generalizing κ with
  | nil =>
    show ⟪Vw φ R [] ((star (Vw φ R a)) ψ), Vw φ R κ ((star (Vw φ R b)) ψ)⟫_ℂ = gq φ (a ++ κ) b
    rw [Vw_nil, ContinuousLinearMap.one_apply, inner_move, star_star,
      ← ContinuousLinearMap.mul_apply, ← Vw_append, omega_VV φ M R T ψ hb]
  | cons i μ ih =>
    cases κ with
    | nil =>
      show ⟪Vw φ R (i :: μ) ((star (Vw φ R a)) ψ), Vw φ R [] ((star (Vw φ R b)) ψ)⟫_ℂ =
        gq φ a (b ++ i :: μ)
      rw [Vw_nil, ContinuousLinearMap.one_apply, inner_move, inner_move, star_star,
        ← ContinuousLinearMap.mul_apply (star (Vw φ R (i :: μ))), ← star_mul, ← Vw_append,
        omega_VV φ M R T ψ hb]
    | cons j κ =>
      show ⟪Vw φ R (i :: μ) ((star (Vw φ R a)) ψ), Vw φ R (j :: κ) ((star (Vw φ R b)) ψ)⟫_ℂ =
        if i = j then gr φ μ κ a b else 0
      rw [Vw_cons, Vw_cons, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply,
        inner_move, star_star]
      have hc := cuntzR1 φ M R T ψ hb i j _ (wv_Q φ M R T ψ hb κ b)
      unfold wv at hc
      rw [hc]
      split_ifs with hij
      · exact ih κ
      · exact inner_zero_right _

lemma starR_wv (i : Fin d) (μ ν : List (Fin d)) :
    (star (R i φ.zero)) (wv φ R ψ μ ν) = wv φ R ψ (i :: μ) ν := by
  unfold wv; rw [Vw_cons, ContinuousLinearMap.mul_apply]

lemma R_wv (hb : IsBipartite M φ R T ψ) (i : Fin d) (μ ν : List (Fin d)) :
    R i φ.zero (wv φ R ψ μ ν) =
      match μ with
      | [] => wv φ R ψ [] (ν ++ [i])
      | (j :: m) => if i = j then wv φ R ψ m ν else 0 := by
  cases μ with
  | nil =>
    unfold wv
    simp only [Vw_nil, ContinuousLinearMap.one_apply]
    rw [Vw_append, star_mul, Vw_cons, Vw_nil, mul_one, star_star, ContinuousLinearMap.mul_apply]
  | cons j m =>
    show R i φ.zero (Vw φ R (j :: m) ((star (Vw φ R ν)) ψ)) = _
    rw [Vw_cons, ContinuousLinearMap.mul_apply,
      cuntzR1 φ M R T ψ hb i j _ (Vw_Q φ M R T ψ hb m _ (starVw_Q φ M R T ψ hb ν ψ (psi_Q φ R ψ)))]
    rfl

/-- the closed span of the word vectors -/
noncomputable def KW : Submodule ℂ H :=
  (Submodule.span ℂ (Set.range fun p : List (Fin d) × List (Fin d) => wv φ R ψ p.1 p.2)).topologicalClosure

instance KW_complete : CompleteSpace (KW φ R ψ) := by unfold KW; infer_instance

lemma wv_KW (μ ν : List (Fin d)) : wv φ R ψ μ ν ∈ KW φ R ψ :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(μ, ν), rfl⟩)

lemma KW_inv (g : H →L[ℂ] H)
    (hg : ∀ μ ν, g (wv φ R ψ μ ν) ∈ Submodule.span ℂ
      (Set.range fun p : List (Fin d) × List (Fin d) => wv φ R ψ p.1 p.2)) :
    ∀ x ∈ KW φ R ψ, g x ∈ KW φ R ψ := by
  intro x hx
  have hspan : Submodule.span ℂ (Set.range fun p : List (Fin d) × List (Fin d) => wv φ R ψ p.1 p.2)
      ≤ (Submodule.span ℂ (Set.range fun p : List (Fin d) × List (Fin d) =>
        wv φ R ψ p.1 p.2)).comap (g : H →ₗ[ℂ] H) := by
    rw [Submodule.span_le]
    rintro _ ⟨p, rfl⟩
    exact hg p.1 p.2
  have hx' : x ∈ closure ((Submodule.span ℂ (Set.range fun p : List (Fin d) × List (Fin d) =>
      wv φ R ψ p.1 p.2) : Submodule ℂ H) : Set H) := by
    rw [← Submodule.topologicalClosure_coe]; exact hx
  have := map_mem_closure g.continuous hx' (t := ((Submodule.span ℂ (Set.range
    fun p : List (Fin d) × List (Fin d) => wv φ R ψ p.1 p.2) : Submodule ℂ H) : Set H))
    (fun y hy => hspan hy)
  unfold KW
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
  exact this

lemma Q_le_KW (hb : IsBipartite M φ R T ψ) : qSubspace (colAlg φ R) ψ ≤ KW φ R ψ := by
  set K := KW φ R ψ
  have hspan_mem : ∀ μ ν, wv φ R ψ μ ν ∈ Submodule.span ℂ
      (Set.range fun p : List (Fin d) × List (Fin d) => wv φ R ψ p.1 p.2) :=
    fun μ ν => Submodule.subset_span ⟨(μ, ν), rfl⟩
  have hinvR : ∀ i, ∀ x ∈ K, R i φ.zero x ∈ K := fun i => KW_inv φ R ψ _ (fun μ ν => by
    rw [R_wv φ M R T ψ hb]
    cases μ with
    | nil => exact hspan_mem _ _
    | cons j m =>
      simp only
      split_ifs
      · exact hspan_mem _ _
      · exact Submodule.zero_mem _)
  have hinvS : ∀ i, ∀ x ∈ K, (star (R i φ.zero)) x ∈ K := fun i => KW_inv φ R ψ _ (fun μ ν => by
    rw [starR_wv]; exact hspan_mem _ _)
  have hcomm : ∀ i, K.starProjection * R i φ.zero = R i φ.zero * K.starProjection := by
    intro i; ext u
    exact proj_comm_gen K _ (hinvR i) (fun x hx => hinvS i x hx) u
  have hcomms : ∀ i, K.starProjection * star (R i φ.zero) = star (R i φ.zero) * K.starProjection := by
    intro i; ext u
    exact proj_comm_gen K _ (hinvS i) (fun x hx => by rw [star_star]; exact hinvR i x hx) u
  have hPS : K.starProjection ∈ commutantVN (Set.range fun i => R i φ.zero) := by
    show _ ∈ StarSubalgebra.centralizer ℂ _
    rw [StarSubalgebra.mem_centralizer_iff]
    rintro _ ⟨i, rfl⟩
    exact ⟨(hcomm i).symm, (hcomms i).symm⟩
  have hψK : ψ ∈ K := by
    have := wv_KW φ R ψ [] []
    unfold wv at this
    rwa [Vw_nil, star_one, ContinuousLinearMap.one_apply, ContinuousLinearMap.one_apply] at this
  have hNK : Ksub (colAlg φ R) ψ ≤ K := by
    refine Submodule.topologicalClosure_minimal _ ?_ (Submodule.isClosed_topologicalClosure _)
    rintro _ ⟨X, hX, rfl⟩
    have hX' : X ∈ colAlg φ R := (mem_Msub _).mp hX
    have hc := VonNeumannAlgebra.mem_commutant_iff.mp hX' _ hPS
    have e : X ψ = K.starProjection (X ψ) := by
      have := congrArg (fun F : H →L[ℂ] H => F ψ) hc
      simp only [ContinuousLinearMap.mul_apply] at this
      rw [this, (Submodule.starProjection_eq_self_iff (K := K)).mpr hψK]
    show X ψ ∈ K
    rw [e]; exact Submodule.starProjection_apply_mem K _
  intro x hx
  exact hNK ((memQ_iff φ R ψ).mp hx).2

/-- the coordinate map on finitely supported families of word pairs -/
noncomputable def ew : ((List (Fin d) × List (Fin d)) →₀ ℂ) →ₗ[ℂ] H :=
  Finsupp.linearCombination ℂ (fun p : List (Fin d) × List (Fin d) => wv φ R ψ p.1 p.2)

lemma ew_Q (hb : IsBipartite M φ R T ψ) (x : (List (Fin d) × List (Fin d)) →₀ ℂ) :
    ew φ R ψ x ∈ qSubspace (colAlg φ R) ψ := by
  unfold ew
  rw [Finsupp.linearCombination_apply]
  exact Submodule.sum_mem _ (fun p _ => Submodule.smul_mem _ _ (wv_Q φ M R T ψ hb p.1 p.2))

noncomputable def eQ (hb : IsBipartite M φ R T ψ) :
    ((List (Fin d) × List (Fin d)) →₀ ℂ) →ₗ[ℂ] qSubspace (colAlg φ R) ψ :=
  LinearMap.codRestrict _ (ew φ R ψ) (ew_Q φ M R T ψ hb)

lemma eQ_coe (hb : IsBipartite M φ R T ψ) (x : (List (Fin d) × List (Fin d)) →₀ ℂ) :
    ((eQ φ M R T ψ hb x : qSubspace (colAlg φ R) ψ) : H) = ew φ R ψ x := rfl

lemma eQ_dense (hb : IsBipartite M φ R T ψ) : DenseRange (eQ φ M R T ψ hb) := by
  rw [DenseRange, Subtype.dense_iff]
  intro x hx
  have h1 : x ∈ KW φ R ψ := Q_le_KW φ M R T ψ hb hx
  have h2 : x ∈ closure (LinearMap.range (ew φ R ψ) : Set H) := by
    unfold ew
    rw [Finsupp.range_linearCombination]
    unfold KW at h1
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at h1
    exact h1
  refine closure_mono ?_ h2
  rintro _ ⟨y, rfl⟩
  exact ⟨eQ φ M R T ψ hb y, ⟨y, rfl⟩, rfl⟩

/-- protocol-independent Gram form on families -/
noncomputable def gramF (x y : (List (Fin d) × List (Fin d)) →₀ ℂ) : ℂ :=
  x.sum (fun p c => y.sum (fun q c' => (starRingEnd ℂ) c * c' * gr φ p.1 q.1 p.2 q.2))

lemma ew_inner (hb : IsBipartite M φ R T ψ) (x y : (List (Fin d) × List (Fin d)) →₀ ℂ) :
    ⟪ew φ R ψ x, ew φ R ψ y⟫_ℂ = gramF φ x y := by
  unfold ew gramF
  rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply]
  unfold Finsupp.sum
  rw [sum_inner]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [inner_smul_left, inner_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  rw [inner_smul_right, gram_eq φ M R T ψ hb]
  ring

lemma ew_shiftV (i : Fin d) (x : (List (Fin d) × List (Fin d)) →₀ ℂ) :
    (star (R i φ.zero)) (ew φ R ψ x) =
      ew φ R ψ (Finsupp.mapDomain (fun p : List (Fin d) × List (Fin d) => (i :: p.1, p.2)) x) := by
  unfold ew
  rw [Finsupp.linearCombination_mapDomain]
  have := Finsupp.apply_linearCombination ℂ ((star (R i φ.zero) : H →L[ℂ] H) : H →ₗ[ℂ] H)
    (fun p : List (Fin d) × List (Fin d) => wv φ R ψ p.1 p.2) x
  rw [ContinuousLinearMap.coe_coe] at this
  rw [this]
  congr 1

lemma starT_wv (hb : IsBipartite M φ R T ψ) (j : Fin d) (μ ν : List (Fin d)) :
    (star (T j φ.zero)) (wv φ R ψ μ ν) = ((φ.α j : ℝ) : ℂ)⁻¹ • wv φ R ψ μ (j :: ν) := by
  have hT : star (T j φ.zero) ∈ M.commutant := star_mem (hb.2.1 j φ.zero)
  unfold wv
  rw [← comm_apply (Vw_mem φ M R hb.1 μ) hT,
    ← comm_apply (star_mem (Vw_mem φ M R hb.1 ν)) hT, starT_psi φ M R T ψ hb j, map_smul,
    map_smul, Vw_cons, star_mul, star_star, ContinuousLinearMap.mul_apply]

lemma ew_shiftW (hb : IsBipartite M φ R T ψ) (j : Fin d) (x : (List (Fin d) × List (Fin d)) →₀ ℂ) :
    (star (T j φ.zero)) (ew φ R ψ x) = ((φ.α j : ℝ) : ℂ)⁻¹ •
      ew φ R ψ (Finsupp.mapDomain (fun p : List (Fin d) × List (Fin d) => (p.1, j :: p.2)) x) := by
  unfold ew
  rw [Finsupp.linearCombination_mapDomain, Finsupp.linearCombination_apply,
    Finsupp.linearCombination_apply, map_finsuppSum, Finsupp.smul_sum]
  refine Finsupp.sum_congr (fun p _ => ?_)
  rw [map_smul, starT_wv φ M R T ψ hb, smul_comm]
  rfl

lemma compress_eq_of_mem (L : Submodule ℂ H) [L.HasOrthogonalProjection] (g : H →L[ℂ] H) (k : L)
    (hk : g k ∈ L) : compress L g k = ⟨g k, hk⟩ := by
  ext
  simp only [compress, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
    Submodule.coe_orthogonalProjectionOnto_apply]
  exact (Submodule.starProjection_eq_self_iff (K := L)).mpr hk

lemma toSub_eQ (hb : IsBipartite M φ R T ψ) :
    toSub (qSubspace (colAlg φ R) ψ) ψ = eQ φ M R T ψ hb (Finsupp.single ([], []) 1) := by
  ext
  rw [eQ_coe]
  unfold toSub ew
  rw [Submodule.coe_orthogonalProjectionOnto_apply,
    (Submodule.starProjection_eq_self_iff (K := qSubspace (colAlg φ R) ψ)).mpr (psi_Q φ R ψ),
    Finsupp.linearCombination_single, one_smul]
  unfold wv
  rw [Vw_nil, star_one, ContinuousLinearMap.one_apply, ContinuousLinearMap.one_apply]

/-- `PNP = W^*(PSP)` for a projection commuting with the generators -/
lemma compressSet_colAlg (L : Submodule ℂ H) [L.HasOrthogonalProjection] [CompleteSpace L]
    (hcomm : ∀ i, L.starProjection * R i φ.zero = R i φ.zero * L.starProjection)
    (hcomms : ∀ i, L.starProjection * star (R i φ.zero) = star (R i φ.zero) * L.starProjection) :
    compressSet L (colAlg φ R) =
      ((generated (Set.range fun i => compress L (R i φ.zero)) : VonNeumannAlgebra _) : Set _) := by
  ext Y
  constructor
  · rintro ⟨X, hX, rfl⟩
    show compress L X ∈ (commutantVN _).commutant
    rw [VonNeumannAlgebra.mem_commutant_iff]
    intro Z hZ
    have hZc : ∀ i, compress L (R i φ.zero) * Z = Z * compress L (R i φ.zero) ∧
        star (compress L (R i φ.zero)) * Z = Z * star (compress L (R i φ.zero)) := by
      intro i; exact (StarSubalgebra.mem_centralizer_iff ℂ).mp hZ _ ⟨i, rfl⟩
    set Zt : H →L[ℂ] H := L.subtypeL ∘L Z ∘L L.orthogonalProjectionOnto with hZt
    have hZtA : Zt ∈ commutantVN (Set.range fun i => R i φ.zero) := by
      show Zt ∈ StarSubalgebra.centralizer ℂ _
      rw [StarSubalgebra.mem_centralizer_iff]
      rintro _ ⟨i, rfl⟩
      refine ⟨ext_comm L _ (hcomm i) Z (hZc i).1, ?_⟩
      refine ext_comm L _ (hcomms i) Z ?_
      rw [← compress_star]; exact (hZc i).2
    have hXZ := VonNeumannAlgebra.mem_commutant_iff.mp hX Zt hZtA
    ext1 y
    have hyy : L.orthogonalProjectionOnto (y : H) = y :=
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self y
    have e1 : Zt (y : H) = (Z y : H) := by
      rw [hZt, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hyy]; rfl
    have e2 := congrArg (fun F : H →L[ℂ] H => F (y : H)) hXZ
    simp only [ContinuousLinearMap.mul_apply] at e2
    rw [e1] at e2
    simp only [ContinuousLinearMap.mul_apply]
    show Z (L.orthogonalProjectionOnto (X y)) = L.orthogonalProjectionOnto (X (Z y))
    rw [← e2, hZt, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    exact (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self _).symm
  · intro hY
    obtain ⟨X, hXA, hXY⟩ := corner (commutantVN (Set.range fun i => R i φ.zero)) L Y
      (fun a ha => by
        have hca : compress L a ∈ commutantVN (Set.range fun i => compress L (R i φ.zero)) := by
          show _ ∈ StarSubalgebra.centralizer ℂ _
          rw [StarSubalgebra.mem_centralizer_iff]
          rintro _ ⟨i, rfl⟩
          have haR := (StarSubalgebra.mem_centralizer_iff ℂ).mp ha (R i φ.zero) ⟨i, rfl⟩
          constructor
          · rw [compress_mul_left L _ _ (hcomm i), compress_mul_right L _ _ (hcomm i), haR.1]
          · rw [compress_star, compress_mul_left L _ _ (hcomms i),
              compress_mul_right L _ _ (hcomms i), haR.2]
        exact VonNeumannAlgebra.mem_commutant_iff.mp hY _ hca)
    refine ⟨X, hXA, ?_⟩
    ext1 y
    show L.orthogonalProjectionOnto (X y) = Y y
    rw [hXY y]
    exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self _

lemma Q_commR (hb : IsBipartite M φ R T ψ) (i : Fin d) :
    (qSubspace (colAlg φ R) ψ).starProjection * R i φ.zero =
      R i φ.zero * (qSubspace (colAlg φ R) ψ).starProjection := by
  ext u
  exact proj_comm_gen _ _ (fun k hk => Q_inv φ M R T ψ hb _ (Or.inl ⟨i, rfl⟩) k hk)
    (fun k hk => Q_inv φ M R T ψ hb _ (Or.inr (Or.inl ⟨i, rfl⟩)) k hk) u

lemma Q_commRs (hb : IsBipartite M φ R T ψ) (i : Fin d) :
    (qSubspace (colAlg φ R) ψ).starProjection * star (R i φ.zero) =
      star (R i φ.zero) * (qSubspace (colAlg φ R) ψ).starProjection := by
  ext u
  exact proj_comm_gen _ _ (fun k hk => Q_inv φ M R T ψ hb _ (Or.inr (Or.inl ⟨i, rfl⟩)) k hk)
    (fun k hk => by rw [star_star]; exact Q_inv φ M R T ψ hb _ (Or.inl ⟨i, rfl⟩) k hk) u

/-- projection onto `Q` through an intermediate reducing projection -/
lemma projQ_via (L₁ : Submodule ℂ H) [L₁.HasOrthogonalProjection] (Q : Submodule ℂ H)
    [Q.HasOrthogonalProjection] (hQ : Q ≤ L₁) (v : H) :
    Q.starProjection (L₁.starProjection v) = Q.starProjection v := by
  have h0 : Q.starProjection (v - L₁.starProjection v) = 0 := by
    rw [Submodule.starProjection_apply_eq_zero_iff]
    intro q hq
    exact Submodule.starProjection_inner_eq_zero v q (hQ hq) |> fun h => by
      rw [inner_eq_zero_symm]; exact h
  rw [map_sub, sub_eq_zero] at h0
  exact h0.symm

/-- `(QNQ)' = QN'Q` -/
lemma compressSet_comm (hb : IsBipartite M φ R T ψ) :
    compressSet (qSubspace (colAlg φ R) ψ) ((colAlg φ R).commutant : Set (H →L[ℂ] H)) =
      Set.centralizer (compressSet (qSubspace (colAlg φ R) ψ) (colAlg φ R)) := by
  set N := colAlg φ R
  set Q := qSubspace N ψ
  set L₁ := Ksub N.commutant ψ
  set L₂ := Ksub N ψ
  have hQ1 : Q ≤ L₁ := fun x hx => ((memQ_iff φ R ψ).mp hx).1
  have hQ2 : Q ≤ L₂ := fun x hx => ((memQ_iff φ R ψ).mp hx).2
  -- `P₁` commutes with `N'`, `P₂` with `N`
  have hP1c : ∀ Y ∈ N.commutant, ∀ u, L₁.starProjection (Y u) = Y (L₁.starProjection u) :=
    fun Y hY u => proj_comm_gen L₁ Y (fun k hk => Ksub_inv N.commutant ψ hY hk)
      (fun k hk => Ksub_inv N.commutant ψ (star_mem hY) hk) u
  have hP2c : ∀ X ∈ N, ∀ u, L₂.starProjection (X u) = X (L₂.starProjection u) :=
    fun X hX u => proj_comm_gen L₂ X (fun k hk => Ksub_inv N ψ hX hk)
      (fun k hk => Ksub_inv N ψ (star_mem hX) hk) u
  have hP1N : L₁.starProjection ∈ N := by
    have h : L₁.starProjection ∈ N.commutant.commutant := by
      rw [VonNeumannAlgebra.mem_commutant_iff]
      intro g hg; ext u
      simp only [ContinuousLinearMap.mul_apply]
      exact (hP1c g hg u).symm
    exact (SetLike.ext_iff.mp (VonNeumannAlgebra.commutant_commutant N) _).mp h
  have hP2N : L₂.starProjection ∈ N.commutant := by
    rw [VonNeumannAlgebra.mem_commutant_iff]
    intro g hg; ext u
    simp only [ContinuousLinearMap.mul_apply]
    exact (hP2c g hg u).symm
  -- `P_Q (X q) = P₁ (X q)` for `X ∈ N`, and `P_Q (Y q) = P₂ (Y q)` for `Y ∈ N'`
  have hQX : ∀ X ∈ N, ∀ q ∈ Q, Q.starProjection (X q) = L₁.starProjection (X q) := by
    intro X hX q hq
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    · rw [memQ_iff]
      exact ⟨Submodule.starProjection_apply_mem _ _,
        Ksub_inv N ψ hP1N (Ksub_inv N ψ hX (hQ2 hq))⟩
    · intro w hw
      exact Submodule.starProjection_inner_eq_zero _ _ (hQ1 hw)
  have hQY : ∀ Y ∈ N.commutant, ∀ q ∈ Q, Q.starProjection (Y q) = L₂.starProjection (Y q) := by
    intro Y hY q hq
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    · rw [memQ_iff]
      exact ⟨Ksub_inv N.commutant ψ hP2N (Ksub_inv N.commutant ψ hY (hQ1 hq)),
        Submodule.starProjection_apply_mem _ _⟩
    · intro w hw
      exact Submodule.starProjection_inner_eq_zero _ _ (hQ2 hw)
  ext Z
  constructor
  · rintro ⟨Y, hY, rfl⟩
    rw [Set.mem_centralizer_iff]
    rintro _ ⟨X, hX, rfl⟩
    ext1 q
    apply Subtype.ext
    simp only [ContinuousLinearMap.mul_apply, compress, ContinuousLinearMap.comp_apply,
      Submodule.subtypeL_apply, Submodule.coe_orthogonalProjectionOnto_apply]
    have hq := q.2
    rw [hQY Y hY q hq, ← hP2c X hX, projQ_via L₂ Q hQ2,
      hQX X hX q hq, ← hP1c Y hY, projQ_via L₁ Q hQ1]
    have hc := VonNeumannAlgebra.mem_commutant_iff.mp hY X hX
    have := congrArg (fun F : H →L[ℂ] H => F q) hc
    simp only [ContinuousLinearMap.mul_apply] at this
    rw [this]
  · intro hZ
    obtain ⟨X, hXA, hXY⟩ := corner N Q Z (fun a ha => by
      rw [Set.mem_centralizer_iff] at hZ
      exact hZ _ ⟨a, ha, rfl⟩)
    refine ⟨X, hXA, ?_⟩
    ext1 y
    show Q.orthogonalProjectionOnto (X y) = Z y
    rw [hXY y]
    exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self _

end SelfTest

section ConjBy

variable {K₁ K₂ : Type*} [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁]
  [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂] (U : K₁ ≃ₗᵢ[ℂ] K₂)

lemma conjBy_apply (X : K₁ →L[ℂ] K₁) (y : K₂) : conjBy U X y = U (X (U.symm y)) := rfl

lemma conjBy_mul (X Y : K₁ →L[ℂ] K₁) : conjBy U (X * Y) = conjBy U X * conjBy U Y := by
  ext y
  simp only [conjBy_apply, ContinuousLinearMap.mul_apply, LinearIsometryEquiv.symm_apply_apply]

lemma conjBy_star (X : K₁ →L[ℂ] K₁) : conjBy U (star X) = star (conjBy U X) := by
  ext1 y
  apply ext_inner_right ℂ
  intro z
  calc ⟪(conjBy U (star X)) y, z⟫_ℂ = ⟪U ((star X) (U.symm y)), U (U.symm z)⟫_ℂ := by
        rw [conjBy_apply, LinearIsometryEquiv.apply_symm_apply]
    _ = ⟪(star X) (U.symm y), U.symm z⟫_ℂ := LinearIsometryEquiv.inner_map_map U _ _
    _ = ⟪U.symm y, X (U.symm z)⟫_ℂ := by
        rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
    _ = ⟪U (U.symm y), U (X (U.symm z))⟫_ℂ := (LinearIsometryEquiv.inner_map_map U _ _).symm
    _ = ⟪y, conjBy U X z⟫_ℂ := by rw [LinearIsometryEquiv.apply_symm_apply]; rfl
    _ = ⟪(star (conjBy U X)) y, z⟫_ℂ := by
        rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]

lemma conjBy_symm_conjBy (X : K₁ →L[ℂ] K₁) : conjBy U.symm (conjBy U X) = X := by
  ext y
  simp only [conjBy_apply, LinearIsometryEquiv.symm_symm, LinearIsometryEquiv.symm_apply_apply]

lemma conjBy_conjBy_symm (X : K₂ →L[ℂ] K₂) : conjBy U (conjBy U.symm X) = X := by
  ext y
  simp only [conjBy_apply, LinearIsometryEquiv.symm_symm, LinearIsometryEquiv.apply_symm_apply]

lemma conjBy_centralizer (S : Set (K₁ →L[ℂ] K₁)) :
    conjBy U '' Set.centralizer S = Set.centralizer (conjBy U '' S) := by
  ext Z
  constructor
  · rintro ⟨Z', hZ', rfl⟩
    rw [Set.mem_centralizer_iff] at hZ' ⊢
    rintro _ ⟨m, hm, rfl⟩
    rw [← conjBy_mul, ← conjBy_mul, hZ' m hm]
  · intro hZ
    refine ⟨conjBy U.symm Z, ?_, conjBy_conjBy_symm U Z⟩
    rw [Set.mem_centralizer_iff] at hZ ⊢
    intro m hm
    have h := hZ (conjBy U m) ⟨m, hm, rfl⟩
    have := congrArg (conjBy U.symm) h
    rw [conjBy_mul, conjBy_mul, conjBy_symm_conjBy] at this
    exact this

lemma conjBy_star_set (S : Set (K₁ →L[ℂ] K₁)) :
    conjBy U '' (S ∪ star S) = conjBy U '' S ∪ star (conjBy U '' S) := by
  rw [Set.image_union]
  congr 1
  ext Z
  constructor
  · rintro ⟨X, hX, rfl⟩
    show star (conjBy U X) ∈ conjBy U '' S
    exact ⟨star X, hX, conjBy_star U X⟩
  · intro hZ
    obtain ⟨Y, hY, hYZ⟩ := hZ
    refine ⟨star Y, by show star (star Y) ∈ S; rw [star_star]; exact hY, ?_⟩
    rw [conjBy_star, hYZ, star_star]

lemma coe_generated (S : Set (K₁ →L[ℂ] K₁)) :
    ((generated S : VonNeumannAlgebra K₁) : Set (K₁ →L[ℂ] K₁)) =
      Set.centralizer (Set.centralizer (S ∪ star S)) := by
  unfold generated
  rw [VonNeumannAlgebra.coe_commutant]
  rfl

lemma conjBy_generated (S : Set (K₁ →L[ℂ] K₁)) :
    conjBy U '' ((generated S : VonNeumannAlgebra K₁) : Set (K₁ →L[ℂ] K₁)) =
      ((generated (conjBy U '' S) : VonNeumannAlgebra K₂) : Set (K₂ →L[ℂ] K₂)) := by
  rw [coe_generated, coe_generated, conjBy_centralizer, conjBy_centralizer, conjBy_star_set]

end ConjBy

section TwoProt

variable {d : ℕ} (φ : SchmidtState d)
  {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  {H₂ : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
  (M₁ : VonNeumannAlgebra H₁) (R₁ T₁ : BlockMat d H₁) (ψ₁ : H₁)
  (M₂ : VonNeumannAlgebra H₂) (R₂ T₂ : BlockMat d H₂) (ψ₂ : H₂)
  (h₁ : IsBipartite M₁ φ R₁ T₁ ψ₁) (h₂ : IsBipartite M₂ φ R₂ T₂ ψ₂)

lemma eQ_norm_eq (x : (List (Fin d) × List (Fin d)) →₀ ℂ) :
    ‖eQ φ M₂ R₂ T₂ ψ₂ h₂ x‖ = ‖eQ φ M₁ R₁ T₁ ψ₁ h₁ x‖ := by
  have e1 := ew_inner φ M₁ R₁ T₁ ψ₁ h₁ x x
  have e2 := ew_inner φ M₂ R₂ T₂ ψ₂ h₂ x x
  rw [inner_self_eq_norm_sq_to_K] at e1 e2
  have h3 := e2.trans e1.symm
  have h : ‖ew φ R₂ ψ₂ x‖ ^ 2 = ‖ew φ R₁ ψ₁ x‖ ^ 2 := by exact_mod_cast h3
  show ‖ew φ R₂ ψ₂ x‖ = ‖ew φ R₁ ψ₁ x‖
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

noncomputable def U0 : qSubspace (colAlg φ R₁) ψ₁ →L[ℂ] qSubspace (colAlg φ R₂) ψ₂ :=
  (eQ φ M₂ R₂ T₂ ψ₂ h₂).extendOfNorm (eQ φ M₁ R₁ T₁ ψ₁ h₁)

lemma U0_eQ (x : (List (Fin d) × List (Fin d)) →₀ ℂ) :
    U0 φ M₁ R₁ T₁ ψ₁ M₂ R₂ T₂ ψ₂ h₁ h₂ (eQ φ M₁ R₁ T₁ ψ₁ h₁ x) = eQ φ M₂ R₂ T₂ ψ₂ h₂ x :=
  LinearMap.extendOfNorm_eq (eQ_dense φ M₁ R₁ T₁ ψ₁ h₁)
    ⟨1, fun x => by rw [one_mul, eQ_norm_eq φ M₁ R₁ T₁ ψ₁ M₂ R₂ T₂ ψ₂ h₁ h₂]⟩ x

lemma U0_norm (k : qSubspace (colAlg φ R₁) ψ₁) :
    ‖U0 φ M₁ R₁ T₁ ψ₁ M₂ R₂ T₂ ψ₂ h₁ h₂ k‖ = ‖k‖ := by
  refine DenseRange.induction_on (eQ_dense φ M₁ R₁ T₁ ψ₁ h₁) k
    (p := fun k => ‖U0 φ M₁ R₁ T₁ ψ₁ M₂ R₂ T₂ ψ₂ h₁ h₂ k‖ = ‖k‖)
    (isClosed_eq (continuous_norm.comp (U0 φ M₁ R₁ T₁ ψ₁ M₂ R₂ T₂ ψ₂ h₁ h₂).continuous)
      continuous_norm) (fun x => ?_)
  show ‖U0 φ M₁ R₁ T₁ ψ₁ M₂ R₂ T₂ ψ₂ h₁ h₂ (eQ φ M₁ R₁ T₁ ψ₁ h₁ x)‖ = ‖eQ φ M₁ R₁ T₁ ψ₁ h₁ x‖
  rw [U0_eQ, eQ_norm_eq φ M₁ R₁ T₁ ψ₁ M₂ R₂ T₂ ψ₂ h₁ h₂]

lemma U0_surj : Function.Surjective (U0 φ M₁ R₁ T₁ ψ₁ M₂ R₂ T₂ ψ₂ h₁ h₂) := by
  set f := U0 φ M₁ R₁ T₁ ψ₁ M₂ R₂ T₂ ψ₂ h₁ h₂
  have hiso : Isometry f := AddMonoidHomClass.isometry_of_norm f (U0_norm φ M₁ R₁ T₁ ψ₁ M₂ R₂ T₂ ψ₂ h₁ h₂)
  have hcl : IsClosed (Set.range f) :=
    ((completeSpace_iff_isComplete_range hiso.isUniformInducing).mp inferInstance).isClosed
  have hd : Dense (Set.range f) := by
    refine (eQ_dense φ M₂ R₂ T₂ ψ₂ h₂).mono ?_
    rintro _ ⟨x, rfl⟩
    exact ⟨eQ φ M₁ R₁ T₁ ψ₁ h₁ x, U0_eQ φ M₁ R₁ T₁ ψ₁ M₂ R₂ T₂ ψ₂ h₁ h₂ x⟩
  have : Set.range f = Set.univ := by rw [← hcl.closure_eq, hd.closure_eq]
  exact Set.range_eq_univ.mp this

noncomputable def Ueq : qSubspace (colAlg φ R₁) ψ₁ ≃ₗᵢ[ℂ] qSubspace (colAlg φ R₂) ψ₂ :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap := (U0 φ M₁ R₁ T₁ ψ₁ M₂ R₂ T₂ ψ₂ h₁ h₂).toLinearMap
      norm_map' := U0_norm φ M₁ R₁ T₁ ψ₁ M₂ R₂ T₂ ψ₂ h₁ h₂ }
    (U0_surj φ M₁ R₁ T₁ ψ₁ M₂ R₂ T₂ ψ₂ h₁ h₂)

lemma Ueq_apply (k : qSubspace (colAlg φ R₁) ψ₁) :
    Ueq φ M₁ R₁ T₁ ψ₁ M₂ R₂ T₂ ψ₂ h₁ h₂ k = U0 φ M₁ R₁ T₁ ψ₁ M₂ R₂ T₂ ψ₂ h₁ h₂ k := rfl

/-- intertwining on the dense set gives intertwining -/
lemma intertwine (g₁ : qSubspace (colAlg φ R₁) ψ₁ →L[ℂ] qSubspace (colAlg φ R₁) ψ₁)
    (g₂ : qSubspace (colAlg φ R₂) ψ₂ →L[ℂ] qSubspace (colAlg φ R₂) ψ₂)
    (F : ((List (Fin d) × List (Fin d)) →₀ ℂ) → ((List (Fin d) × List (Fin d)) →₀ ℂ))
    (h1 : ∀ x, g₁ (eQ φ M₁ R₁ T₁ ψ₁ h₁ x) = eQ φ M₁ R₁ T₁ ψ₁ h₁ (F x))
    (h2 : ∀ x, g₂ (eQ φ M₂ R₂ T₂ ψ₂ h₂ x) = eQ φ M₂ R₂ T₂ ψ₂ h₂ (F x)) :
    conjBy (Ueq φ M₁ R₁ T₁ ψ₁ M₂ R₂ T₂ ψ₂ h₁ h₂) g₁ = g₂ := by
  set U := Ueq φ M₁ R₁ T₁ ψ₁ M₂ R₂ T₂ ψ₂ h₁ h₂
  have key : ∀ k, U (g₁ k) = g₂ (U k) := by
    intro k
    refine DenseRange.induction_on (eQ_dense φ M₁ R₁ T₁ ψ₁ h₁) k
      (p := fun k => U (g₁ k) = g₂ (U k))
      (isClosed_eq (U.continuous.comp g₁.continuous) (g₂.continuous.comp U.continuous))
      (fun x => ?_)
    show U (g₁ (eQ φ M₁ R₁ T₁ ψ₁ h₁ x)) = g₂ (U (eQ φ M₁ R₁ T₁ ψ₁ h₁ x))
    rw [h1, Ueq_apply, Ueq_apply, U0_eQ, U0_eQ, h2]
  ext1 y
  rw [conjBy_apply, key, LinearIsometryEquiv.apply_symm_apply]

lemma compV_eQ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H) (R T : BlockMat d H) (ψ : H) (hb : IsBipartite M φ R T ψ)
    (i : Fin d) (x : (List (Fin d) × List (Fin d)) →₀ ℂ) :
    compress (qSubspace (colAlg φ R) ψ) (star (R i φ.zero)) (eQ φ M R T ψ hb x) =
      eQ φ M R T ψ hb (Finsupp.mapDomain (fun p : List (Fin d) × List (Fin d) => (i :: p.1, p.2)) x) := by
  apply Subtype.ext
  simp only [compress, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
    Submodule.coe_orthogonalProjectionOnto_apply, eQ_coe]
  rw [(Submodule.starProjection_eq_self_iff (K := qSubspace (colAlg φ R) ψ)).mpr
    (Q_inv φ M R T ψ hb _ (Or.inr (Or.inl ⟨i, rfl⟩)) _ (ew_Q φ M R T ψ hb x)), ew_shiftV]

lemma compW_eQ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H) (R T : BlockMat d H) (ψ : H) (hb : IsBipartite M φ R T ψ)
    (j : Fin d) (x : (List (Fin d) × List (Fin d)) →₀ ℂ) :
    compress (qSubspace (colAlg φ R) ψ) (star (T j φ.zero)) (eQ φ M R T ψ hb x) =
      eQ φ M R T ψ hb (((φ.α j : ℝ) : ℂ)⁻¹ •
        Finsupp.mapDomain (fun p : List (Fin d) × List (Fin d) => (p.1, j :: p.2)) x) := by
  apply Subtype.ext
  simp only [compress, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
    Submodule.coe_orthogonalProjectionOnto_apply, eQ_coe]
  rw [(Submodule.starProjection_eq_self_iff (K := qSubspace (colAlg φ R) ψ)).mpr
    (Q_inv φ M R T ψ hb _ (Or.inr (Or.inr (Or.inr ⟨j, rfl⟩))) _ (ew_Q φ M R T ψ hb x)),
    ew_shiftW φ M R T ψ hb, map_smul]

end TwoProt

end W54
end ExactEmbezzlement

namespace ExactEmbezzlement
namespace W54

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

section Prop41

open scoped ComplexConjugate

variable {d : ℕ} (φ : SchmidtState d) (M : VonNeumannAlgebra H) (R T : BlockMat d H) (ψ : H)

lemma om_left (hb : IsBipartite M φ R T ψ) {Z : H →L[ℂ] H} (hZ : Z ∈ M) (i : Fin d) :
    ⟪ψ, (star (R i φ.zero) * Z) ψ⟫_ℂ =
      ((φ.α i ^ 2 : ℝ) : ℂ) * ⟪ψ, (Z * star (R i φ.zero)) ψ⟫_ℂ := by
  have hm := bip_to_mono φ M R T ψ hb
  have hs := bip_sumA φ M R T ψ hb
  have e : (star (R i φ.zero) * Z) ψ =
      ∑ k, (star (R i φ.zero) * (Z * star (R k φ.zero)) * R k φ.zero) ψ := by
    conv_lhs => rw [← hs]
    rw [ContinuousLinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    simp only [ContinuousLinearMap.mul_apply]
  rw [e, inner_sum, Finset.sum_eq_single i]
  · have := hm.2.2.2 (Z * star (R i φ.zero)) (mul_mem hZ (star_mem (hb.1 i φ.zero))) i i
    unfold marginal at this
    rw [if_pos rfl] at this
    exact this
  · intro k _ hk
    have := hm.2.2.2 (Z * star (R k φ.zero)) (mul_mem hZ (star_mem (hb.1 k φ.zero))) i k
    unfold marginal at this
    rw [if_neg (Ne.symm hk)] at this
    exact this
  · intro h; exact absurd (Finset.mem_univ i) h

lemma om_right (hb : IsBipartite M φ R T ψ) {Z : H →L[ℂ] H} (hZ : Z ∈ M) (j : Fin d) :
    ⟪ψ, (Z * R j φ.zero) ψ⟫_ℂ = ((φ.α j ^ 2 : ℝ) : ℂ) * ⟪ψ, (R j φ.zero * Z) ψ⟫_ℂ := by
  have hm := bip_to_mono φ M R T ψ hb
  have hs := bip_sumA φ M R T ψ hb
  have e0 : ⟪ψ, (Z * R j φ.zero) ψ⟫_ℂ =
      ⟪(∑ k, star (R k φ.zero) * R k φ.zero) ψ, (Z * R j φ.zero) ψ⟫_ℂ := by rw [hs]
  have e : ⟪ψ, (Z * R j φ.zero) ψ⟫_ℂ =
      ∑ k, ⟪ψ, (star (R k φ.zero) * (R k φ.zero * Z) * R j φ.zero) ψ⟫_ℂ := by
    rw [e0, ContinuousLinearMap.sum_apply, sum_inner]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [inner_move, star_mul, star_star]
    simp only [ContinuousLinearMap.mul_apply]
  rw [e, Finset.sum_eq_single j]
  · have := hm.2.2.2 (R j φ.zero * Z) (mul_mem (hb.1 j φ.zero) hZ) j j
    unfold marginal at this
    rw [if_pos rfl] at this
    exact this
  · intro k _ hk
    have := hm.2.2.2 (R k φ.zero * Z) (mul_mem (hb.1 k φ.zero) hZ) k j
    unfold marginal at this
    rw [if_neg hk] at this
    exact this
  · intro h; exact absurd (Finset.mem_univ j) h

lemma wordCoeff_cons (i : Fin d) (μ : List (Fin d)) :
    wordCoeff φ (i :: μ) = φ.α i * wordCoeff φ μ := by
  simp [wordCoeff]

lemma om_Vw (hb : IsBipartite M φ R T ψ) (μ : List (Fin d)) {Z : H →L[ℂ] H} (hZ : Z ∈ M) :
    ⟪ψ, (Vw φ R μ * Z) ψ⟫_ℂ = ((wordCoeff φ μ ^ 2 : ℝ) : ℂ) * ⟪ψ, (Z * Vw φ R μ) ψ⟫_ℂ := by
  induction μ generalizing Z with
  | nil => simp [Vw_nil, wordCoeff]
  | cons i μ ih =>
    rw [Vw_cons, mul_assoc, om_left φ M R T ψ hb (mul_mem (Vw_mem φ M R hb.1 μ) hZ) i, mul_assoc,
      ih (mul_mem hZ (star_mem (hb.1 i φ.zero))), wordCoeff_cons, mul_pow, Complex.ofReal_mul,
      mul_assoc Z]
    ring

lemma om_sVw (hb : IsBipartite M φ R T ψ) (ν : List (Fin d)) {Z : H →L[ℂ] H} (hZ : Z ∈ M) :
    ⟪ψ, (Z * star (Vw φ R ν)) ψ⟫_ℂ =
      ((wordCoeff φ ν ^ 2 : ℝ) : ℂ) * ⟪ψ, (star (Vw φ R ν) * Z) ψ⟫_ℂ := by
  induction ν generalizing Z with
  | nil => simp [Vw_nil, wordCoeff]
  | cons j ν ih =>
    rw [Vw_cons, star_mul, star_star, ← mul_assoc,
      om_right φ M R T ψ hb (mul_mem hZ (star_mem (Vw_mem φ M R hb.1 ν))) j, ← mul_assoc,
      ih (mul_mem (hb.1 j φ.zero) hZ), wordCoeff_cons, mul_pow, Complex.ofReal_mul,
      mul_assoc (star (Vw φ R ν))]
    ring

/-- the twisted trace property for words -/
lemma twist_words (hb : IsBipartite M φ R T ψ) (μ ν : List (Fin d)) {Y : H →L[ℂ] H}
    (hY : Y ∈ M) :
    ((wordCoeff φ ν ^ 2 : ℝ) : ℂ) * ⟪ψ, (Vw φ R μ * star (Vw φ R ν) * Y) ψ⟫_ℂ =
      ((wordCoeff φ μ ^ 2 : ℝ) : ℂ) * ⟪ψ, (Y * (Vw φ R μ * star (Vw φ R ν))) ψ⟫_ℂ := by
  have hVμ := Vw_mem φ M R hb.1 μ
  have hVν := star_mem (Vw_mem φ M R hb.1 ν)
  rw [mul_assoc (Vw φ R μ), om_Vw φ M R T ψ hb μ (mul_mem hVν hY), ← mul_assoc Y,
    om_sVw φ M R T ψ hb ν (mul_mem hY hVμ), mul_assoc (star (Vw φ R ν))]
  ring

/-- **(4.1)**: word vectors are eigenvectors of `Δ_ψ` -/
lemma part1 (hb : IsBipartite M φ R T ψ) (μ ν : List (Fin d)) :
    ((Vw φ R μ * star (Vw φ R ν)) ψ,
      (((wordCoeff φ μ / wordCoeff φ ν) ^ 2 : ℝ) : ℂ) • (Vw φ R μ * star (Vw φ R ν)) ψ)
      ∈ deltaGraph (M : Set (H →L[ℂ] H)) ψ := by
  set X0 : H →L[ℂ] H := Vw φ R μ * star (Vw φ R ν) with hX0
  have hX0M : X0 ∈ M := mul_mem (Vw_mem φ M R hb.1 μ) (star_mem (Vw_mem φ M R hb.1 ν))
  have hcν : 0 < wordCoeff φ ν := by
    unfold wordCoeff
    exact List.prod_pos (fun a ha => by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
      exact φ.pos i)
  refine ⟨(star X0) ψ, subset_closure ⟨X0, hX0M, rfl⟩, ?_⟩
  intro p hp
  have hcl : IsClosed {p : H × H | ⟪(star X0) ψ, p.2⟫_ℂ =
      ⟪p.1, (((wordCoeff φ μ / wordCoeff φ ν) ^ 2 : ℝ) : ℂ) • X0 ψ⟫_ℂ} :=
    isClosed_eq (continuous_const.inner continuous_snd) (continuous_fst.inner continuous_const)
  have hgen : {p : H × H | ∃ Z ∈ (M : Set (H →L[ℂ] H)), p = (Z ψ, (star Z) ψ)} ⊆
      {p : H × H | ⟪(star X0) ψ, p.2⟫_ℂ =
        ⟪p.1, (((wordCoeff φ μ / wordCoeff φ ν) ^ 2 : ℝ) : ℂ) • X0 ψ⟫_ℂ} := by
    rintro _ ⟨Z, hZ, rfl⟩
    show ⟪(star X0) ψ, (star Z) ψ⟫_ℂ =
      ⟪Z ψ, (((wordCoeff φ μ / wordCoeff φ ν) ^ 2 : ℝ) : ℂ) • X0 ψ⟫_ℂ
    have hL : ⟪(star X0) ψ, (star Z) ψ⟫_ℂ = ⟪ψ, (X0 * star Z) ψ⟫_ℂ := by
      rw [← inner_move Z, ← ContinuousLinearMap.mul_apply, inner_move, star_mul, star_star]
    have hR : ⟪Z ψ, X0 ψ⟫_ℂ = ⟪ψ, (star Z * X0) ψ⟫_ℂ := by
      rw [inner_move, ContinuousLinearMap.mul_apply]
      simp only [hX0, ContinuousLinearMap.mul_apply]
    have htw := twist_words φ M R T ψ hb μ ν (star_mem hZ)
    rw [← hX0] at htw
    have hj : ((wordCoeff φ ν ^ 2 : ℝ) : ℂ) ≠ 0 := by
      have := pow_pos hcν 2
      exact_mod_cast this.ne'
    rw [inner_smul_right, hL, hR]
    calc ⟪ψ, (X0 * star Z) ψ⟫_ℂ
        = (((wordCoeff φ ν ^ 2 : ℝ) : ℂ))⁻¹ *
            ((((wordCoeff φ ν ^ 2 : ℝ) : ℂ)) * ⟪ψ, (X0 * star Z) ψ⟫_ℂ) := by field_simp
      _ = (((wordCoeff φ ν ^ 2 : ℝ) : ℂ))⁻¹ *
            ((((wordCoeff φ μ ^ 2 : ℝ) : ℂ)) * ⟪ψ, (star Z * X0) ψ⟫_ℂ) := by rw [htw]
      _ = _ := by push_cast; field_simp
  exact closure_minimal hgen hcl hp

/-- Bob's words `W_μ` -/
noncomputable def Ww (μ : List (Fin d)) : H →L[ℂ] H := wordProd (fun j => star (T j φ.zero)) μ

lemma Ww_cons (i : Fin d) (μ : List (Fin d)) : Ww φ T (i :: μ) = star (T i φ.zero) * Ww φ T μ := by
  unfold Ww wordProd; rw [List.map_cons, List.prod_cons]

lemma Ww_comm (hb : IsBipartite M φ R T ψ) (μ : List (Fin d)) : Ww φ T μ ∈ M.commutant := by
  induction μ with
  | nil => exact one_mem _
  | cons i μ ih => rw [Ww_cons]; exact mul_mem (star_mem (hb.2.1 i φ.zero)) ih

lemma wc_pos (μ : List (Fin d)) : 0 < wordCoeff φ μ := by
  unfold wordCoeff
  exact List.prod_pos (fun a ha => by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
    exact φ.pos i)

lemma L1 (hb : IsBipartite M φ R T ψ) (μ : List (Fin d)) :
    (star (Vw φ R μ)) ψ = ((wordCoeff φ μ : ℝ) : ℂ) • Ww φ T μ ψ := by
  induction μ with
  | nil => simp [Vw_nil, Ww, wordProd, wordCoeff]
  | cons i μ ih =>
    rw [Vw_cons, star_mul, star_star, ContinuousLinearMap.mul_apply, bip_Aψ φ M R T ψ hb i,
      map_smul, comm_apply (star_mem (Vw_mem φ M R hb.1 μ)) (star_mem (hb.2.1 i φ.zero)), ih,
      map_smul, smul_smul, Ww_cons, ContinuousLinearMap.mul_apply, wordCoeff_cons,
      Complex.ofReal_mul]

lemma L2 (hb : IsBipartite M φ R T ψ) (ν : List (Fin d)) :
    Vw φ R ν ψ = ((wordCoeff φ ν : ℝ) : ℂ)⁻¹ • (star (Ww φ T ν)) ψ := by
  induction ν with
  | nil => simp [Vw_nil, Ww, wordProd, wordCoeff]
  | cons j ν ih =>
    rw [Vw_cons, ContinuousLinearMap.mul_apply, ih, map_smul,
      comm_apply (star_mem (hb.1 j φ.zero)) (star_mem (Ww_comm φ M R T ψ hb ν)),
      starR_psi φ M R T ψ hb j, map_smul, smul_smul, Ww_cons, star_mul, star_star,
      ContinuousLinearMap.mul_apply, wordCoeff_cons, Complex.ofReal_mul, mul_inv, mul_comm]

lemma L3 (hb : IsBipartite M φ R T ψ) (μ ν : List (Fin d)) :
    (Vw φ R ν * star (Vw φ R μ)) ψ =
      ((wordCoeff φ μ / wordCoeff φ ν : ℝ) : ℂ) • (Ww φ T μ * star (Ww φ T ν)) ψ := by
  rw [ContinuousLinearMap.mul_apply, L1 φ M R T ψ hb μ, map_smul,
    comm_apply (Vw_mem φ M R hb.1 ν) (Ww_comm φ M R T ψ hb μ), L2 φ M R T ψ hb ν, map_smul,
    smul_smul, ContinuousLinearMap.mul_apply, Complex.ofReal_div, div_eq_mul_inv]

/-- **(4.2)**: the modular conjugation on word vectors -/
lemma part2 (hb : IsBipartite M φ R T ψ) (J : H → H)
    (hJ : IsModularConjugation (M : Set (H →L[ℂ] H)) ψ J) (μ ν : List (Fin d)) :
    J ((Vw φ R μ * star (Vw φ R ν)) ψ) = (Ww φ T μ * star (Ww φ T ν)) ψ := by
  obtain ⟨hJadd, hJsmul, hJiso, hJinv, G, hGpos, hGG, hS⟩ := hJ
  set X0 : H →L[ℂ] H := Vw φ R μ * star (Vw φ R ν) with hX0
  set x := X0 ψ with hx
  set r : ℝ := wordCoeff φ μ / wordCoeff φ ν with hr
  have hr0 : 0 < r := div_pos (wc_pos φ μ) (wc_pos φ ν)
  have h1 := part1 φ M R T ψ hb μ ν
  rw [← hGG] at h1
  obtain ⟨y, hxy, hycx⟩ := h1
  -- `G` is a linear subspace
  have hlin : ∀ q ∈ G, ∀ q' ∈ G, ∀ s : ℂ, (q.1 - s • q'.1, q.2 - s • q'.2) ∈ G := by
    intro q hq q' hq' s
    have hq1 : q ∈ linAdjointGraph G := by rw [hGpos.2.2.1]; exact hq
    have hq1' : q' ∈ linAdjointGraph G := by rw [hGpos.2.2.1]; exact hq'
    rw [← hGpos.2.2.1]
    intro p hp
    simp only
    rw [inner_sub_left, inner_sub_left, inner_smul_left, inner_smul_left, hq1 p hp, hq1' p hp]
  have hv := hlin (y, ((r ^ 2 : ℝ) : ℂ) • x) hycx (x, y) hxy ((r : ℝ) : ℂ)
  simp only at hv
  set v := y - ((r : ℝ) : ℂ) • x with hvdef
  have hv2 : ((r ^ 2 : ℝ) : ℂ) • x - ((r : ℝ) : ℂ) • y = (-(r : ℂ)) • v := by
    rw [hvdef, smul_sub, smul_smul]; push_cast; ring_nf; module
  rw [hv2] at hv
  have hpos := hGpos.2.2.2 _ hv
  simp only at hpos
  have hvz : v = 0 := by
    have e : (-(r : ℂ)) • v = ((-r : ℝ) : ℂ) • v := by push_cast; rfl
    rw [e, inner_smul_right, Complex.re_ofReal_mul] at hpos
    have hvv : (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := @inner_self_eq_norm_sq ℂ H _ _ _ v
    rw [hvv] at hpos
    have h1 : ‖v‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖v‖]
    have h2 : ‖v‖ = 0 := by nlinarith [norm_nonneg v]
    exact norm_eq_zero.mp h2
  have hy : y = ((r : ℝ) : ℂ) • x := by rw [← sub_eq_zero]; exact hvz
  -- use the polar decomposition
  have hmem : (x, (star X0) ψ) ∈ sGraph (M : Set (H →L[ℂ] H)) ψ :=
    subset_closure ⟨X0, mul_mem (Vw_mem φ M R hb.1 μ) (star_mem (Vw_mem φ M R hb.1 ν)), rfl⟩
  rw [hS] at hmem
  obtain ⟨y', hxy', hJy'⟩ := hmem
  have hyy : y' = y := hGpos.2.1 (x, y') hxy' (x, y) hxy rfl
  simp only at hJy'
  rw [hyy, hy, hJsmul, Complex.conj_ofReal] at hJy'
  have hstar : (star X0) ψ = ((r : ℝ) : ℂ) • (Ww φ T μ * star (Ww φ T ν)) ψ := by
    rw [hX0, star_mul, star_star, L3 φ M R T ψ hb μ ν]
  rw [hstar] at hJy'
  have hr' : ((r : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
  have := congrArg (fun z : H => ((r : ℝ) : ℂ)⁻¹ • z) hJy'
  simp only [smul_smul, inv_mul_cancel₀ hr', one_smul] at this
  exact this.symm

lemma delta_symm' (A : Set (H →L[ℂ] H)) (ξ : H) {x u x' u' : H} (h : (x, u) ∈ deltaGraph A ξ)
    (h' : (x', u') ∈ deltaGraph A ξ) : ⟪x', u⟫_ℂ = conj ⟪x, u'⟫_ℂ := by
  obtain ⟨y, hy1, hy2⟩ := h
  obtain ⟨y', hy1', hy2'⟩ := h'
  have e1 : ⟪y, y'⟫_ℂ = ⟪x', u⟫_ℂ := hy2 (x', y') hy1'
  have e2 : ⟪y', y⟫_ℂ = ⟪x, u'⟫_ℂ := hy2' (x, y) hy1
  rw [← e1, ← e2, inner_conj_symm]

lemma eig_orth' (A : Set (H →L[ℂ] H)) (ξ : H) {c c' : ℝ} (hcc : c ≠ c') {x x' : H}
    (hx : (x, (c : ℂ) • x) ∈ deltaGraph A ξ) (hx' : (x', (c' : ℂ) • x') ∈ deltaGraph A ξ) :
    ⟪x', x⟫_ℂ = 0 := by
  have h := delta_symm' A ξ hx hx'
  rw [inner_smul_right, inner_smul_right, map_mul, Complex.conj_ofReal, inner_conj_symm] at h
  have h2 : ((c : ℂ) - c') * ⟪x', x⟫_ℂ = 0 := by rw [sub_mul, h, sub_self]
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact absurd (by exact_mod_cast sub_eq_zero.mp h3) hcc
  · exact h3

/-- the eigenspace of `Δ` for `c`, as a set -/
def eigSp (A : Set (H →L[ℂ] H)) (ξ : H) (c : ℝ) : Set H := {x | (x, (c : ℂ) • x) ∈ deltaGraph A ξ}

lemma sGraph_add (A : StarSubalgebra ℂ (H →L[ℂ] H)) (ξ : H) {p q : H × H}
    (hp : p ∈ sGraph (A : Set (H →L[ℂ] H)) ξ) (hq : q ∈ sGraph (A : Set (H →L[ℂ] H)) ξ) :
    p + q ∈ sGraph (A : Set (H →L[ℂ] H)) ξ := by
  have := map_mem_closure₂ (f := fun a b : H × H => a + b) continuous_add hp hq (u :=
    {p | ∃ X ∈ (A : Set (H →L[ℂ] H)), p = (X ξ, star X ξ)}) (by
      rintro _ ⟨X, hX, rfl⟩ _ ⟨Y, hY, rfl⟩
      exact ⟨X + Y, add_mem hX hY, by simp [star_add]⟩)
  exact this

lemma sGraph_smul (A : StarSubalgebra ℂ (H →L[ℂ] H)) (ξ : H) (t : ℂ) {p : H × H}
    (hp : p ∈ sGraph (A : Set (H →L[ℂ] H)) ξ) :
    (t • p.1, conj t • p.2) ∈ sGraph (A : Set (H →L[ℂ] H)) ξ := by
  have hc : Continuous (fun a : H × H => (t • a.1, conj t • a.2)) :=
    (continuous_const.smul continuous_fst).prodMk (continuous_const.smul continuous_snd)
  have := map_mem_closure hc hp (t := {p | ∃ X ∈ (A : Set (H →L[ℂ] H)), p = (X ξ, star X ξ)}) (by
    rintro _ ⟨X, hX, rfl⟩
    refine ⟨t • X, A.smul_mem hX t, ?_⟩
    simp [star_smul, Complex.star_def])
  exact this

lemma eigSp_add (A : StarSubalgebra ℂ (H →L[ℂ] H)) (ξ : H) (c : ℝ) {x x' : H}
    (hx : x ∈ eigSp (A : Set (H →L[ℂ] H)) ξ c) (hx' : x' ∈ eigSp (A : Set (H →L[ℂ] H)) ξ c) :
    x + x' ∈ eigSp (A : Set (H →L[ℂ] H)) ξ c := by
  obtain ⟨y, hy1, hy2⟩ := hx
  obtain ⟨y', hy1', hy2'⟩ := hx'
  refine ⟨y + y', sGraph_add A ξ hy1 hy1', ?_⟩
  intro p hp
  have e1 := hy2 p hp
  have e2 := hy2' p hp
  simp only at e1 e2 ⊢
  rw [inner_add_left, e1, e2, smul_add, inner_add_right]

lemma eigSp_smul (A : StarSubalgebra ℂ (H →L[ℂ] H)) (ξ : H) (c : ℝ) (t : ℂ) {x : H}
    (hx : x ∈ eigSp (A : Set (H →L[ℂ] H)) ξ c) : t • x ∈ eigSp (A : Set (H →L[ℂ] H)) ξ c := by
  obtain ⟨y, hy1, hy2⟩ := hx
  refine ⟨conj t • y, sGraph_smul A ξ t hy1, ?_⟩
  intro p hp
  have e1 := hy2 p hp
  simp only at e1 ⊢
  rw [inner_smul_left, Complex.conj_conj, e1]
  simp only [inner_smul_right]
  ring

lemma eigSp_zero (A : StarSubalgebra ℂ (H →L[ℂ] H)) (ξ : H) (c : ℝ) :
    (0 : H) ∈ eigSp (A : Set (H →L[ℂ] H)) ξ c := by
  refine ⟨0, subset_closure ⟨0, zero_mem A, by simp⟩, ?_⟩
  intro p hp
  simp

lemma eigSp_closed (A : StarSubalgebra ℂ (H →L[ℂ] H)) (ξ : H) (c : ℝ) (hc : 0 ≤ c) :
    IsClosed (eigSp (A : Set (H →L[ℂ] H)) ξ c) := by
  refine isClosed_of_closure_subset (fun x hx => ?_)
  obtain ⟨xs, hxs, hlim⟩ := mem_closure_iff_seq_limit.mp hx
  choose ys hys1 hys2 using hxs
  -- `‖y_n - y_m‖² = c ‖x_n - x_m‖²`
  have hdist : ∀ n m, ‖ys n - ys m‖ ^ 2 = c * ‖xs n - xs m‖ ^ 2 := by
    intro n m
    have hS : (xs n - xs m, ys n - ys m) ∈ sGraph (A : Set (H →L[ℂ] H)) ξ := by
      have := sGraph_add A ξ (hys1 n) (sGraph_smul A ξ (-1) (hys1 m))
      convert this using 1
      simp [sub_eq_add_neg]
    have e := hys2 n (xs n - xs m, ys n - ys m) hS
    have e' := hys2 m (xs n - xs m, ys n - ys m) hS
    simp only at e e'
    have : ⟪ys n - ys m, ys n - ys m⟫_ℂ = ⟪xs n - xs m, (c : ℂ) • (xs n - xs m)⟫_ℂ := by
      rw [inner_sub_left, e, e', ← inner_sub_right, smul_sub]
    have h4 := congrArg Complex.re this
    rw [inner_smul_right, Complex.re_ofReal_mul] at h4
    have hvv : ∀ v : H, (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := fun v => @inner_self_eq_norm_sq ℂ H _ _ _ v
    rw [hvv, hvv] at h4
    exact h4
  have hcau : CauchySeq ys := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hxc := hlim.cauchySeq
    rw [Metric.cauchySeq_iff] at hxc
    obtain ⟨N, hN⟩ := hxc (ε / (Real.sqrt c + 1)) (by positivity)
    refine ⟨N, fun n hn m hm => ?_⟩
    have h1 := hN n hn m hm
    rw [dist_eq_norm] at h1 ⊢
    have h2 : ‖ys n - ys m‖ = Real.sqrt c * ‖xs n - xs m‖ := by
      rw [← Real.sqrt_sq (norm_nonneg (ys n - ys m)), hdist, Real.sqrt_mul hc,
        Real.sqrt_sq (norm_nonneg _)]
    rw [h2]
    have hs := Real.sqrt_nonneg c
    calc Real.sqrt c * ‖xs n - xs m‖ ≤ (Real.sqrt c + 1) * ‖xs n - xs m‖ := by
          gcongr; linarith
      _ < (Real.sqrt c + 1) * (ε / (Real.sqrt c + 1)) := by gcongr
      _ = ε := by field_simp
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcau
  refine ⟨y, ?_, ?_⟩
  · have hS : IsClosed (sGraph (A : Set (H →L[ℂ] H)) ξ) := isClosed_closure
    exact hS.mem_of_tendsto (hlim.prodMk_nhds hy) (Filter.Eventually.of_forall hys1)
  · intro p hp
    have e : ∀ n, ⟪ys n, p.2⟫_ℂ = ⟪p.1, (c : ℂ) • xs n⟫_ℂ := fun n => hys2 n p hp
    have h1 : Filter.Tendsto (fun n => ⟪ys n, p.2⟫_ℂ) Filter.atTop (nhds ⟪y, p.2⟫_ℂ) :=
      hy.inner tendsto_const_nhds
    have h2 : Filter.Tendsto (fun n => ⟪p.1, (c : ℂ) • xs n⟫_ℂ) Filter.atTop
        (nhds ⟪p.1, (c : ℂ) • x⟫_ℂ) :=
      tendsto_const_nhds.inner (hlim.const_smul _)
    simp only [e] at h1
    exact tendsto_nhds_unique h1 h2

lemma KW_invR (hb : IsBipartite M φ R T ψ) (i : Fin d) :
    ∀ x ∈ KW φ R ψ, R i φ.zero x ∈ KW φ R ψ := by
  have hspan_mem : ∀ μ ν, wv φ R ψ μ ν ∈ Submodule.span ℂ
      (Set.range fun p : List (Fin d) × List (Fin d) => wv φ R ψ p.1 p.2) :=
    fun μ ν => Submodule.subset_span ⟨(μ, ν), rfl⟩
  exact KW_inv φ R ψ _ (fun μ ν => by
    rw [R_wv φ M R T ψ hb]
    cases μ with
    | nil => exact hspan_mem _ _
    | cons j m =>
      simp only
      split_ifs
      · exact hspan_mem _ _
      · exact Submodule.zero_mem _)

lemma KW_invS (i : Fin d) : ∀ x ∈ KW φ R ψ, (star (R i φ.zero)) x ∈ KW φ R ψ :=
  KW_inv φ R ψ _ (fun μ ν => by rw [starR_wv]; exact Submodule.subset_span ⟨(i :: μ, ν), rfl⟩)

/-- operators preserving `KW` together with their adjoints -/
noncomputable def presKW : StarSubalgebra ℂ (H →L[ℂ] H) where
  carrier := {a | (∀ x ∈ KW φ R ψ, a x ∈ KW φ R ψ) ∧ (∀ x ∈ KW φ R ψ, (star a) x ∈ KW φ R ψ)}
  mul_mem' := by
    intro a b ha hb
    refine ⟨fun x hx => ha.1 _ (hb.1 x hx), fun x hx => ?_⟩
    rw [star_mul, ContinuousLinearMap.mul_apply]
    exact hb.2 _ (ha.2 x hx)
  one_mem' := ⟨fun x hx => hx, fun x hx => by rw [star_one]; exact hx⟩
  add_mem' := by
    intro a b ha hb
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · rw [ContinuousLinearMap.add_apply]; exact Submodule.add_mem _ (ha.1 x hx) (hb.1 x hx)
    · rw [star_add, ContinuousLinearMap.add_apply]; exact Submodule.add_mem _ (ha.2 x hx) (hb.2 x hx)
  zero_mem' := ⟨fun x hx => by simp, fun x hx => by simp⟩
  algebraMap_mem' := by
    intro r
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · rw [Algebra.algebraMap_eq_smul_one, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.one_apply]
      exact Submodule.smul_mem _ _ hx
    · rw [Algebra.algebraMap_eq_smul_one, star_smul, star_one, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.one_apply]
      exact Submodule.smul_mem _ _ hx
  star_mem' := by
    intro a ha
    exact ⟨ha.2, fun x hx => by rw [star_star]; exact ha.1 x hx⟩

lemma psi_KW : ψ ∈ KW φ R ψ := by
  have := wv_KW φ R ψ [] []
  unfold wv at this
  rwa [Vw_nil, star_one, ContinuousLinearMap.one_apply, ContinuousLinearMap.one_apply] at this

lemma Vw_adjoin (μ : List (Fin d)) :
    Vw φ R μ ∈ StarAlgebra.adjoin ℂ (Set.range fun j => star (R j φ.zero)) := by
  induction μ with
  | nil => exact one_mem _
  | cons i μ ih =>
    rw [Vw_cons]
    exact mul_mem (StarAlgebra.subset_adjoin ℂ _ ⟨i, rfl⟩) ih

lemma K0_eq (hb : IsBipartite M φ R T ψ) :
    (Submodule.span ℂ ((fun x : H →L[ℂ] H => x ψ) ''
      (StarAlgebra.adjoin ℂ (Set.range fun j => star (R j φ.zero)) : Set (H →L[ℂ] H)))).topologicalClosure
      = KW φ R ψ := by
  apply le_antisymm
  · refine Submodule.topologicalClosure_minimal _ ?_ (Submodule.isClosed_topologicalClosure _)
    rw [Submodule.span_le]
    rintro _ ⟨a, ha, rfl⟩
    have hle : StarAlgebra.adjoin ℂ (Set.range fun j => star (R j φ.zero)) ≤ presKW φ R ψ := by
      apply StarAlgebra.adjoin_le
      rintro _ ⟨j, rfl⟩
      exact ⟨KW_invS φ R ψ j, fun x hx => by rw [star_star]; exact KW_invR φ M R T ψ hb j x hx⟩
    exact (hle ha).1 ψ (psi_KW φ R ψ)
  · unfold KW
    apply Submodule.topologicalClosure_mono
    rw [Submodule.span_le]
    rintro _ ⟨p, rfl⟩
    apply Submodule.subset_span
    refine ⟨Vw φ R p.1 * star (Vw φ R p.2), mul_mem (Vw_adjoin φ R p.1) (star_mem (Vw_adjoin φ R p.2)), ?_⟩
    rfl

/-- the eigenvalue of a word pair -/
noncomputable def eigW (p : List (Fin d) × List (Fin d)) : ℝ :=
  (wordCoeff φ p.1 / wordCoeff φ p.2) ^ 2

/-- the eigensubmodule spanned by word vectors with eigenvalue `c` -/
noncomputable def Ec (c : ℝ) : Submodule ℂ H :=
  (Submodule.span ℂ {x | ∃ p : List (Fin d) × List (Fin d), eigW φ p = c ∧ x = wv φ R ψ p.1 p.2}).topologicalClosure

instance Ec_complete (c : ℝ) : CompleteSpace (Ec φ R ψ c) := by unfold Ec; infer_instance

/-- the eigenspace as a submodule -/
def eigSub (c : ℝ) : Submodule ℂ H where
  carrier := eigSp (M.toStarSubalgebra : Set (H →L[ℂ] H)) ψ c
  add_mem' := fun hx hy => eigSp_add M.toStarSubalgebra ψ c hx hy
  zero_mem' := eigSp_zero M.toStarSubalgebra ψ c
  smul_mem' := fun t _ hx => eigSp_smul M.toStarSubalgebra ψ c t hx

lemma Ec_eig (hb : IsBipartite M φ R T ψ) (c : ℝ) (hc : 0 ≤ c) :
    ∀ x ∈ Ec φ R ψ c, (x, (c : ℂ) • x) ∈ deltaGraph (M : Set (H →L[ℂ] H)) ψ := by
  intro x hx
  have hle : Ec φ R ψ c ≤ eigSub M ψ c := by
    refine Submodule.topologicalClosure_minimal _ ?_ (eigSp_closed M.toStarSubalgebra ψ c hc)
    rw [Submodule.span_le]
    rintro _ ⟨p, hp, rfl⟩
    show wv φ R ψ p.1 p.2 ∈ eigSp (M.toStarSubalgebra : Set (H →L[ℂ] H)) ψ c
    have := part1 φ M R T ψ hb p.1 p.2
    rw [← hp]
    exact this
  exact hle hx

lemma Ec_le_KW (c : ℝ) : Ec φ R ψ c ≤ KW φ R ψ := by
  unfold Ec KW
  apply Submodule.topologicalClosure_mono
  apply Submodule.span_mono
  rintro _ ⟨p, _, rfl⟩
  exact ⟨p, rfl⟩

lemma wv_Ec (p : List (Fin d) × List (Fin d)) : wv φ R ψ p.1 p.2 ∈ Ec φ R ψ (eigW φ p) :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨p, rfl, rfl⟩)

lemma eigW_nonneg (p : List (Fin d) × List (Fin d)) : 0 ≤ eigW φ p := sq_nonneg _

/-- **an orthonormal eigenbasis of `K0`** -/
lemma part3 (hb : IsBipartite M φ R T ψ) :
    ∃ B : Set H, Orthonormal ℂ (Subtype.val : B → H) ∧ B ⊆ KW φ R ψ ∧
      (Submodule.span ℂ B).topologicalClosure = KW φ R ψ ∧
      ∀ b ∈ B, ∃ c : ℂ, (b, c • b) ∈ deltaGraph (M : Set (H →L[ℂ] H)) ψ := by
  classical
  have hex : ∀ c : ℝ, ∃ (w : Set (Ec φ R ψ c)) (b : HilbertBasis w ℂ (Ec φ R ψ c)),
      ⇑b = ((↑) : w → Ec φ R ψ c) := fun c => exists_hilbertBasis (𝕜 := ℂ) (E := Ec φ R ψ c)
  choose w bas hbas using hex
  set B : Set H := ⋃ c ∈ Set.Ici (0 : ℝ), (Subtype.val '' (w c)) with hB
  have hBmem : ∀ x, x ∈ B ↔ ∃ c, 0 ≤ c ∧ ∃ e ∈ w c, (e : H) = x := by
    intro x
    simp only [hB, Set.mem_iUnion, Set.mem_image, Set.mem_Ici, exists_prop]
  have hBK : B ⊆ KW φ R ψ := by
    intro x hx
    obtain ⟨c, hc, e, he, rfl⟩ := (hBmem x).mp hx
    exact Ec_le_KW φ R ψ c e.2
  refine ⟨B, ?_, hBK, ?_, ?_⟩
  · constructor
    · rintro ⟨x, hx⟩
      obtain ⟨c, hc, e, he, rfl⟩ := (hBmem x).mp hx
      have := (bas c).orthonormal.1 ⟨e, he⟩
      rw [hbas c] at this
      simpa using this
    · rintro ⟨x, hx⟩ ⟨x', hx'⟩ hne
      obtain ⟨c, hc, e, he, rfl⟩ := (hBmem x).mp hx
      obtain ⟨c', hc', e', he', rfl⟩ := (hBmem x').mp hx'
      show ⟪(e : H), (e' : H)⟫_ℂ = 0
      by_cases hcc : c = c'
      · subst hcc
        have hne' : (⟨e, he⟩ : w c) ≠ ⟨e', he'⟩ := by
          intro h
          apply hne
          have : e = e' := congrArg Subtype.val h
          subst this
          rfl
        have := (bas c).orthonormal.2 hne'
        rw [hbas c] at this
        simpa using this
      · have h1 := Ec_eig φ M R T ψ hb c hc e e.2
        have h2 := Ec_eig φ M R T ψ hb c' hc' e' e'.2
        exact eig_orth' _ ψ (Ne.symm hcc) h2 h1
  · apply le_antisymm
    · exact Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr hBK)
        (Submodule.isClosed_topologicalClosure _)
    · unfold KW
      refine Submodule.topologicalClosure_minimal _ ?_ (Submodule.isClosed_topologicalClosure _)
      rw [Submodule.span_le]
      rintro _ ⟨p, rfl⟩
      set c := eigW φ p with hcdef
      have hx := wv_Ec φ R ψ p
      have hden := (bas c).dense_span
      have hmem : (⟨wv φ R ψ p.1 p.2, hx⟩ : Ec φ R ψ c) ∈
          closure ((Submodule.span ℂ (Set.range (bas c)) : Set (Ec φ R ψ c))) := by
        rw [← Submodule.topologicalClosure_coe, hden]; trivial
      have := map_mem_closure continuous_subtype_val hmem
        (t := ((Submodule.span ℂ B : Submodule ℂ H) : Set H)) (by
          intro y hy
          have hy' : (Ec φ R ψ c).subtype y ∈
              (Submodule.span ℂ (Set.range (bas c))).map (Ec φ R ψ c).subtype :=
            Submodule.mem_map_of_mem hy
          rw [Submodule.map_span] at hy'
          refine Submodule.span_mono ?_ hy'
          rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
          rw [hBmem]
          refine ⟨c, eigW_nonneg φ p, (i : Ec φ R ψ c), i.2, ?_⟩
          rw [hbas c]
          rfl)
      show wv φ R ψ p.1 p.2 ∈ ((Submodule.span ℂ B).topologicalClosure : Set H)
      rw [Submodule.topologicalClosure_coe]
      exact this
  · intro x hx
    obtain ⟨c, hc, e, he, rfl⟩ := (hBmem x).mp hx
    exact ⟨(c : ℂ), Ec_eig φ M R T ψ hb c hc e e.2⟩

end Prop41

end W54
end ExactEmbezzlement

namespace ExactEmbezzlement
namespace W54

section L47gen

open scoped ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma dG_add (A : StarSubalgebra ℂ (H →L[ℂ] H)) (ξ : H) {p q : H × H}
    (hp : p ∈ deltaGraph (A : Set (H →L[ℂ] H)) ξ) (hq : q ∈ deltaGraph (A : Set (H →L[ℂ] H)) ξ) :
    p + q ∈ deltaGraph (A : Set (H →L[ℂ] H)) ξ := by
  obtain ⟨y, hy1, hy2⟩ := hp
  obtain ⟨y', hy1', hy2'⟩ := hq
  refine ⟨y + y', sGraph_add A ξ hy1 hy1', ?_⟩
  intro r hr
  have e1 := hy2 r hr
  have e2 := hy2' r hr
  simp only [Prod.snd_add] at e1 e2 ⊢
  rw [inner_add_left, e1, e2, inner_add_right]

lemma dG_smul (A : StarSubalgebra ℂ (H →L[ℂ] H)) (ξ : H) (t : ℂ) {p : H × H}
    (hp : p ∈ deltaGraph (A : Set (H →L[ℂ] H)) ξ) : t • p ∈ deltaGraph (A : Set (H →L[ℂ] H)) ξ := by
  obtain ⟨y, hy1, hy2⟩ := hp
  refine ⟨conj t • y, sGraph_smul A ξ t hy1, ?_⟩
  intro r hr
  have e1 := hy2 r hr
  simp only [Prod.smul_snd] at e1 ⊢
  rw [inner_smul_left, Complex.conj_conj, e1, inner_smul_right]

lemma dG_zero (A : StarSubalgebra ℂ (H →L[ℂ] H)) (ξ : H) :
    (0 : H × H) ∈ deltaGraph (A : Set (H →L[ℂ] H)) ξ := by
  refine ⟨0, subset_closure ⟨0, zero_mem A, by simp⟩, ?_⟩
  intro r hr
  simp

lemma dG_sum (A : StarSubalgebra ℂ (H →L[ℂ] H)) (ξ : H) {ι : Type*} (s : Finset ι)
    (f : ι → H × H) (hf : ∀ i ∈ s, f i ∈ deltaGraph (A : Set (H →L[ℂ] H)) ξ) :
    ∑ i ∈ s, f i ∈ deltaGraph (A : Set (H →L[ℂ] H)) ξ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using dG_zero A ξ
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact dG_add A ξ (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

lemma dG_closed (A : StarSubalgebra ℂ (H →L[ℂ] H)) (ξ : H) :
    IsClosed (deltaGraph (A : Set (H →L[ℂ] H)) ξ) := by
  refine isClosed_of_closure_subset (fun q hq => ?_)
  obtain ⟨ps, hps, hlim⟩ := mem_closure_iff_seq_limit.mp hq
  choose ys hys1 hys2 using hps
  have hx : Filter.Tendsto (fun n => (ps n).1) Filter.atTop (nhds q.1) :=
    (continuous_fst.tendsto q).comp hlim
  have hu : Filter.Tendsto (fun n => (ps n).2) Filter.atTop (nhds q.2) :=
    (continuous_snd.tendsto q).comp hlim
  have hdist : ∀ n m, ‖ys n - ys m‖ ^ 2 ≤ ‖(ps n).1 - (ps m).1‖ * ‖(ps n).2 - (ps m).2‖ := by
    intro n m
    have hS : ((ps n).1 - (ps m).1, ys n - ys m) ∈ sGraph (A : Set (H →L[ℂ] H)) ξ := by
      have := sGraph_add A ξ (hys1 n) (sGraph_smul A ξ (-1) (hys1 m))
      convert this using 1
      simp [sub_eq_add_neg]
    have e := hys2 n _ hS
    have e' := hys2 m _ hS
    simp only at e e'
    have h1 : ⟪ys n - ys m, ys n - ys m⟫_ℂ = ⟪(ps n).1 - (ps m).1, (ps n).2 - (ps m).2⟫_ℂ := by
      rw [inner_sub_left, e, e', ← inner_sub_right]
    have hvv : (⟪ys n - ys m, ys n - ys m⟫_ℂ).re = ‖ys n - ys m‖ ^ 2 :=
      @inner_self_eq_norm_sq ℂ H _ _ _ _
    rw [← hvv, h1]
    exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  have hcau : CauchySeq ys := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hxc := hx.cauchySeq
    have huc := hu.cauchySeq
    rw [Metric.cauchySeq_iff] at hxc huc
    obtain ⟨N1, hN1⟩ := hxc ε hε
    obtain ⟨N2, hN2⟩ := huc ε hε
    refine ⟨max N1 N2, fun n hn m hm => ?_⟩
    have h1 := hN1 n (le_of_max_le_left hn) m (le_of_max_le_left hm)
    have h2 := hN2 n (le_of_max_le_right hn) m (le_of_max_le_right hm)
    rw [dist_eq_norm] at h1 h2 ⊢
    have h3 := hdist n m
    have h4 : ‖ys n - ys m‖ ^ 2 < ε ^ 2 := by
      calc ‖ys n - ys m‖ ^ 2 ≤ ‖(ps n).1 - (ps m).1‖ * ‖(ps n).2 - (ps m).2‖ := h3
        _ ≤ ‖(ps n).1 - (ps m).1‖ * ε := by gcongr
        _ < ε * ε := by
            apply mul_lt_mul_of_pos_right h1 hε
        _ = ε ^ 2 := by ring
    nlinarith [norm_nonneg (ys n - ys m)]
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcau
  refine ⟨y, ?_, ?_⟩
  · have hS : IsClosed (sGraph (A : Set (H →L[ℂ] H)) ξ) := isClosed_closure
    exact hS.mem_of_tendsto (hx.prodMk_nhds hy) (Filter.Eventually.of_forall hys1)
  · intro r hr
    have e : ∀ n, ⟪ys n, r.2⟫_ℂ = ⟪r.1, (ps n).2⟫_ℂ := fun n => hys2 n r hr
    have h1 : Filter.Tendsto (fun n => ⟪ys n, r.2⟫_ℂ) Filter.atTop (nhds ⟪y, r.2⟫_ℂ) :=
      hy.inner tendsto_const_nhds
    have h2 : Filter.Tendsto (fun n => ⟪r.1, (ps n).2⟫_ℂ) Filter.atTop (nhds ⟪r.1, q.2⟫_ℂ) :=
      tendsto_const_nhds.inner hu
    simp only [e] at h1
    exact tendsto_nhds_unique h1 h2

/-- coefficients of graph points against a real eigenvector -/
lemma dG_coeff (A : Set (H →L[ℂ] H)) (ξ : H) {p : H × H} (hp : p ∈ deltaGraph A ξ) {b : H} {c : ℝ}
    (hb : (b, (c : ℂ) • b) ∈ deltaGraph A ξ) : ⟪b, p.2⟫_ℂ = (c : ℂ) * ⟪b, p.1⟫_ℂ := by
  have h := delta_symm' A ξ (x := p.1) (u := p.2) hp hb
  rw [h, inner_smul_right, map_mul, Complex.conj_ofReal, inner_conj_symm]

/-- multiplication by a bounded sequence on `ℓ²` -/
noncomputable def mulL2 {ι : Type*} (m : ι → ℂ) (C : ℝ) (hC : 0 ≤ C) (hm : ∀ i, ‖m i‖ ≤ C) :
    lp (fun _ : ι => ℂ) 2 →L[ℂ] lp (fun _ : ι => ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun f => ⟨fun i => m i * f i, by
        apply memℓp_gen
        have h2 : (2 : ENNReal).toReal = 2 := by norm_num
        rw [h2]
        have hs := (lp.memℓp f).summable (by norm_num : 0 < (2 : ENNReal).toReal)
        rw [h2] at hs
        refine Summable.of_nonneg_of_le (fun i => by positivity) (fun i => ?_) (hs.mul_left (C ^ 2))
        rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
        have : ‖m i‖ ^ (2 : ℝ) ≤ C ^ 2 := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          exact pow_le_pow_left₀ (norm_nonneg _) (hm i) 2
        exact mul_le_mul_of_nonneg_right this (by positivity)⟩
      map_add' := fun f g => by
        ext i
        simp only [lp.coeFn_add, Pi.add_apply]
        show m i * (f i + g i) = m i * f i + m i * g i
        ring
      map_smul' := fun t f => by
        ext i
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
    C (fun f => by
      have hp : 0 < (2 : ENNReal).toReal := by norm_num
      apply lp.norm_le_of_forall_sum_le hp (mul_nonneg hC (norm_nonneg f))
      intro s
      have hsum := lp.sum_rpow_le_norm_rpow hp f s
      show ∑ i ∈ s, ‖m i * f i‖ ^ (2 : ENNReal).toReal ≤ (C * ‖f‖) ^ (2 : ENNReal).toReal
      calc ∑ i ∈ s, ‖m i * f i‖ ^ (2 : ENNReal).toReal
          ≤ ∑ i ∈ s, C ^ (2 : ENNReal).toReal * ‖f i‖ ^ (2 : ENNReal).toReal := by
            apply Finset.sum_le_sum
            intro i _
            rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
            exact mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow (norm_nonneg _) (hm i) hp.le) (by positivity)
        _ = C ^ (2 : ENNReal).toReal * ∑ i ∈ s, ‖f i‖ ^ (2 : ENNReal).toReal := by
            rw [Finset.mul_sum]
        _ ≤ C ^ (2 : ENNReal).toReal * ‖f‖ ^ (2 : ENNReal).toReal := by gcongr
        _ = (C * ‖f‖) ^ (2 : ENNReal).toReal := by rw [Real.mul_rpow hC (norm_nonneg _)])

lemma mulL2_apply {ι : Type*} (m : ι → ℂ) (C : ℝ) (hC : 0 ≤ C) (hm : ∀ i, ‖m i‖ ≤ C)
    (f : lp (fun _ : ι => ℂ) 2) (i : ι) : (mulL2 m C hC hm f) i = m i * f i := rfl

end L47gen

section L47prot

open scoped ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {d : ℕ} (φ : SchmidtState d) (M : VonNeumannAlgebra H) (R T : BlockMat d H) (ψ : H)

lemma KW_top (hb : IsBipartite M φ R T ψ) (hcyc : IsCyclic (M : Set (H →L[ℂ] H)) ψ)
    (hgen : M = generated (Set.range fun j => star (R j φ.zero))) : KW φ R ψ = ⊤ := by
  have hPcomm : (KW φ R ψ).starProjection ∈
      commutantVN (Set.range fun j => star (R j φ.zero)) := by
    show _ ∈ StarSubalgebra.centralizer ℂ _
    rw [StarSubalgebra.mem_centralizer_iff]
    rintro _ ⟨j, rfl⟩
    refine ⟨?_, ?_⟩
    · ext u
      exact (proj_comm_gen _ _ (KW_invS φ R ψ j)
        (fun k hk => by rw [star_star]; exact KW_invR φ M R T ψ hb j k hk) u).symm
    · ext u
      simp only [star_star]
      exact (proj_comm_gen _ _ (KW_invR φ M R T ψ hb j)
        (fun k hk => KW_invS φ R ψ j k hk) u).symm
  have himg : (fun X : H →L[ℂ] H => X ψ) '' (M : Set (H →L[ℂ] H)) ⊆ (KW φ R ψ : Set H) := by
    rintro _ ⟨X, hX, rfl⟩
    have hX' : X ∈ generated (Set.range fun j => star (R j φ.zero)) := hgen ▸ hX
    have hc := VonNeumannAlgebra.mem_commutant_iff.mp hX' _ hPcomm
    have hψ : (KW φ R ψ).starProjection ψ = ψ :=
      (Submodule.starProjection_eq_self_iff).mpr (psi_KW φ R ψ)
    have : X ψ = (KW φ R ψ).starProjection (X ψ) := by
      conv_lhs => rw [← hψ]
      have := congrArg (fun F : H →L[ℂ] H => F ψ) hc
      simp only [ContinuousLinearMap.mul_apply] at this
      exact this.symm
    show X ψ ∈ KW φ R ψ
    rw [this]
    exact Submodule.starProjection_apply_mem _ _
  have hcl : IsClosed (KW φ R ψ : Set H) := Submodule.isClosed_topologicalClosure _
  rw [eq_top_iff]
  intro x _
  have : x ∈ closure ((fun X : H →L[ℂ] H => X ψ) '' (M : Set (H →L[ℂ] H))) := by
    rw [hcyc.closure_eq]; trivial
  exact hcl.closure_subset (closure_mono himg this)

lemma Ec_ne (c : ℝ) {x : H} (hx : x ∈ Ec φ R ψ c) (hx0 : x ≠ 0) : ∃ p, eigW φ p = c := by
  by_contra h
  push Not at h
  have hemp : {x : H | ∃ p : List (Fin d) × List (Fin d), eigW φ p = c ∧ x = wv φ R ψ p.1 p.2} = ∅ := by
    ext y
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro p hp
    exact absurd hp (h p)
  unfold Ec at hx
  rw [hemp, Submodule.span_empty] at hx
  have hbot : (⊥ : Submodule ℂ H).topologicalClosure ≤ ⊥ :=
    Submodule.topologicalClosure_minimal _ le_rfl (by
      rw [Submodule.bot_coe]; exact isClosed_singleton)
  exact hx0 ((Submodule.mem_bot ℂ).mp (hbot hx))

/-- the orthonormal eigenbasis, with eigenvalues of the form `eigW p` -/
lemma part3' (hb : IsBipartite M φ R T ψ) :
    ∃ B : Set H, Orthonormal ℂ (Subtype.val : B → H) ∧
      (Submodule.span ℂ B).topologicalClosure = KW φ R ψ ∧
      ∀ b ∈ B, ∃ p, (b, ((eigW φ p : ℝ) : ℂ) • b) ∈ deltaGraph (M : Set (H →L[ℂ] H)) ψ := by
  classical
  have hex : ∀ c : ℝ, ∃ (w : Set (Ec φ R ψ c)) (b : HilbertBasis w ℂ (Ec φ R ψ c)),
      ⇑b = ((↑) : w → Ec φ R ψ c) := fun c => exists_hilbertBasis (𝕜 := ℂ) (E := Ec φ R ψ c)
  choose w bas hbas using hex
  set B : Set H := ⋃ c ∈ Set.Ici (0 : ℝ), (Subtype.val '' (w c)) with hB
  have hBmem : ∀ x, x ∈ B ↔ ∃ c, 0 ≤ c ∧ ∃ e ∈ w c, (e : H) = x := by
    intro x
    simp only [hB, Set.mem_iUnion, Set.mem_image, Set.mem_Ici, exists_prop]
  have hBK : B ⊆ KW φ R ψ := by
    intro x hx
    obtain ⟨c, hc, e, he, rfl⟩ := (hBmem x).mp hx
    exact Ec_le_KW φ R ψ c e.2
  have hnorm : ∀ c, ∀ e ∈ w c, ‖(e : H)‖ = 1 := by
    intro c e he
    have := (bas c).orthonormal.1 ⟨e, he⟩
    rw [hbas c] at this
    simpa using this
  refine ⟨B, ?_, ?_, ?_⟩
  · constructor
    · rintro ⟨x, hx⟩
      obtain ⟨c, hc, e, he, rfl⟩ := (hBmem x).mp hx
      exact hnorm c e he
    · rintro ⟨x, hx⟩ ⟨x', hx'⟩ hne
      obtain ⟨c, hc, e, he, rfl⟩ := (hBmem x).mp hx
      obtain ⟨c', hc', e', he', rfl⟩ := (hBmem x').mp hx'
      show ⟪(e : H), (e' : H)⟫_ℂ = 0
      by_cases hcc : c = c'
      · subst hcc
        have hne' : (⟨e, he⟩ : w c) ≠ ⟨e', he'⟩ := by
          intro h
          apply hne
          have : e = e' := congrArg Subtype.val h
          subst this
          rfl
        have := (bas c).orthonormal.2 hne'
        rw [hbas c] at this
        simpa using this
      · have h1 := Ec_eig φ M R T ψ hb c hc e e.2
        have h2 := Ec_eig φ M R T ψ hb c' hc' e' e'.2
        exact eig_orth' _ ψ (Ne.symm hcc) h2 h1
  · apply le_antisymm
    · exact Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr hBK)
        (Submodule.isClosed_topologicalClosure _)
    · unfold KW
      refine Submodule.topologicalClosure_minimal _ ?_ (Submodule.isClosed_topologicalClosure _)
      rw [Submodule.span_le]
      rintro _ ⟨p, rfl⟩
      set c := eigW φ p with hcdef
      have hx := wv_Ec φ R ψ p
      have hden := (bas c).dense_span
      have hmem : (⟨wv φ R ψ p.1 p.2, hx⟩ : Ec φ R ψ c) ∈
          closure ((Submodule.span ℂ (Set.range (bas c)) : Set (Ec φ R ψ c))) := by
        rw [← Submodule.topologicalClosure_coe, hden]; trivial
      have := map_mem_closure continuous_subtype_val hmem
        (t := ((Submodule.span ℂ B : Submodule ℂ H) : Set H)) (by
          intro y hy
          have hy' : (Ec φ R ψ c).subtype y ∈
              (Submodule.span ℂ (Set.range (bas c))).map (Ec φ R ψ c).subtype :=
            Submodule.mem_map_of_mem hy
          rw [Submodule.map_span] at hy'
          refine Submodule.span_mono ?_ hy'
          rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
          rw [hBmem]
          refine ⟨c, eigW_nonneg φ p, (i : Ec φ R ψ c), i.2, ?_⟩
          rw [hbas c]
          rfl)
      show wv φ R ψ p.1 p.2 ∈ ((Submodule.span ℂ B).topologicalClosure : Set H)
      rw [Submodule.topologicalClosure_coe]
      exact this
  · intro x hx
    obtain ⟨c, hc, e, he, rfl⟩ := (hBmem x).mp hx
    have hne : (e : H) ≠ 0 := by
      intro h0; have := hnorm c e he; rw [h0, norm_zero] at this; exact zero_ne_one this
    obtain ⟨p, hp⟩ := Ec_ne φ R ψ c e.2 hne
    refine ⟨p, ?_⟩
    rw [hp]
    exact Ec_eig φ M R T ψ hb c hc e e.2

lemma gr_diag (μ a : List (Fin d)) : gr φ μ μ a a = gq φ a a := by
  induction μ with
  | nil => simp [gr]
  | cons i m ih => simp [gr, ih]

lemma wv_ne (hb : IsBipartite M φ R T ψ) (μ ν : List (Fin d)) : wv φ R ψ μ ν ≠ 0 := by
  intro h0
  have h := gram_eq φ M R T ψ hb μ μ ν ν
  rw [gr_diag, h0, inner_zero_left] at h
  unfold gq at h
  rw [if_pos rfl] at h
  have := pow_pos (wc_pos φ ν) 2
  have h' : ((wordCoeff φ ν ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr this.ne'
  exact h' h.symm

/-- positive part of an exponent vector as a word -/
def posW (n : Fin d → ℤ) : List (Fin d) :=
  (List.finRange d).flatMap (fun j => List.replicate (n j).toNat j)

lemma wordCoeff_append (a b : List (Fin d)) :
    wordCoeff φ (a ++ b) = wordCoeff φ a * wordCoeff φ b := by
  simp [wordCoeff, List.map_append, List.prod_append]

lemma wordCoeff_flatMap (l : List (Fin d)) (f : Fin d → List (Fin d)) :
    wordCoeff φ (l.flatMap f) = (l.map (fun j => wordCoeff φ (f j))).prod := by
  induction l with
  | nil => simp [wordCoeff]
  | cons a l ih => rw [List.flatMap_cons, wordCoeff_append, ih, List.map_cons, List.prod_cons]

lemma wordCoeff_rep (k : ℕ) (j : Fin d) : wordCoeff φ (List.replicate k j) = φ.α j ^ k := by
  simp [wordCoeff, List.map_replicate, List.prod_replicate]

lemma wordCoeff_posW (n : Fin d → ℤ) : wordCoeff φ (posW n) = ∏ j, φ.α j ^ (n j).toNat := by
  unfold posW
  rw [wordCoeff_flatMap, Fin.prod_univ_def]
  simp only [wordCoeff_rep]

lemma eigW_posW (n : Fin d → ℤ) :
    eigW φ (posW n, posW (-n)) = ∏ j, (φ.α j ^ 2) ^ (n j) := by
  unfold eigW
  simp only
  rw [wordCoeff_posW, wordCoeff_posW, ← Finset.prod_div_distrib, ← Finset.prod_pow]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  have hα : φ.α j ≠ 0 := (φ.pos j).ne'
  have key : ((n j).toNat : ℤ) - ((-n j).toNat : ℤ) = n j := Int.toNat_sub_toNat_neg (n j)
  have e1 : φ.α j ^ (n j).toNat / φ.α j ^ ((-n) j).toNat = φ.α j ^ (n j) := by
    rw [Pi.neg_apply, ← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ hα, key]
  rw [e1, ← zpow_natCast (φ.α j ^ n j) 2, ← zpow_mul, ← zpow_natCast (φ.α j) 2, ← zpow_mul,
    mul_comm]

/-- the group generated by the `α_j²` -/
def Sgrp : Set ℝ := {x | ∃ n : Fin d → ℤ, x = ∏ j, (φ.α j ^ 2) ^ (n j)}

lemma wc_sq_mem (μ : List (Fin d)) : wordCoeff φ μ ^ 2 ∈ Sgrp φ := by
  classical
  induction μ with
  | nil => exact ⟨0, by simp [wordCoeff]⟩
  | cons i μ ih =>
    obtain ⟨n, hn⟩ := ih
    refine ⟨n + fun j => if j = i then 1 else 0, ?_⟩
    rw [wordCoeff_cons, mul_pow, hn]
    have hne : ∀ j, φ.α j ^ 2 ≠ 0 := fun j => pow_ne_zero 2 (φ.pos j).ne'
    simp only [Pi.add_apply]
    rw [Finset.prod_congr rfl (fun j _ => zpow_add₀ (hne j) (n j) (if j = i then 1 else 0)),
      Finset.prod_mul_distrib]
    have : ∏ j, (φ.α j ^ 2) ^ (if j = i then (1 : ℤ) else 0) = φ.α i ^ 2 := by
      rw [Finset.prod_congr rfl (fun j _ => show (φ.α j ^ 2) ^ (if j = i then (1 : ℤ) else 0) =
        if j = i then φ.α j ^ 2 else 1 by split_ifs <;> simp)]
      rw [Finset.prod_ite_eq' Finset.univ i (fun j => φ.α j ^ 2)]
      simp
    rw [this]; ring

lemma eigW_mem (p : List (Fin d) × List (Fin d)) : eigW φ p ∈ Sgrp φ := by
  obtain ⟨n, hn⟩ := wc_sq_mem φ p.1
  obtain ⟨m, hm⟩ := wc_sq_mem φ p.2
  refine ⟨n - m, ?_⟩
  unfold eigW
  rw [div_pow, hn, hm, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  rw [Pi.sub_apply, zpow_sub₀ (pow_ne_zero 2 (φ.pos j).ne')]

end L47prot

end W54
end ExactEmbezzlement

open ExactEmbezzlement

theorem solution {d : ℕ} (φ : SchmidtState d) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H)
    (R : BlockMat d H) (ψ : H) (hR : IsMonopartite M φ R ψ)
    (hcyc : IsCyclic (M : Set (H →L[ℂ] H)) ψ) (hsep : IsSeparating (M : Set (H →L[ℂ] H)) ψ)
    (hgen : M = generated (Set.range fun j => star (R j φ.zero))) :
    graphSpectrum (deltaGraph (M : Set (H →L[ℂ] H)) ψ) \ {0} =
      (fun r : ℝ => (r : ℂ)) '' Gphi φ := by
  classical
  have hb := W54.mono_bip φ M R ψ hR
  set T := W54.Tmat φ M R ψ with hT
  have hKW := W54.KW_top φ M R T ψ hb hcyc hgen
  obtain ⟨B, hBon, hBsp, hBeig⟩ := W54.part3' φ M R T ψ hb
  rw [hKW] at hBsp
  have hsp : ⊤ ≤ (Submodule.span ℂ (Set.range (Subtype.val : B → H))).topologicalClosure := by
    rw [Subtype.range_coe, hBsp]
  set hbB : HilbertBasis B ℂ H := HilbertBasis.mk hBon hsp with hhbB
  have hbcoe : ∀ i : B, hbB i = (i : H) := fun i => by rw [hhbB, HilbertBasis.coe_mk]
  choose pB hpB using hBeig
  set cB : B → ℝ := fun i => W54.eigW φ (pB i.1 i.2) with hcBdef
  have hcB : ∀ i : B, ((i : H), ((cB i : ℝ) : ℂ) • (i : H)) ∈
      deltaGraph (M : Set (H →L[ℂ] H)) ψ := fun i => hpB i.1 i.2
  have hAset : (M : Set (H →L[ℂ] H)) = (M.toStarSubalgebra : Set (H →L[ℂ] H)) := rfl
  ext lam
  constructor
  · rintro ⟨hspec, hne⟩
    have hne' : lam ≠ 0 := hne
    by_contra hlam
    have hδ : ∃ δ > 0, ∀ p, δ ≤ ‖((W54.eigW φ p : ℝ) : ℂ) - lam‖ := by
      by_contra hcon
      push Not at hcon
      have hcl : lam ∈ closure ((fun r : ℝ => (r : ℂ)) '' Set.range (W54.eigW φ)) := by
        rw [Metric.mem_closure_iff]
        intro ε hε
        obtain ⟨p, hp⟩ := hcon ε hε
        exact ⟨_, ⟨W54.eigW φ p, ⟨p, rfl⟩, rfl⟩, by rw [dist_comm, dist_eq_norm]; exact hp⟩
      have him : lam.im = 0 := by
        have hsub : (fun r : ℝ => (r : ℂ)) '' Set.range (W54.eigW φ) ⊆ {z : ℂ | z.im = 0} := by
          rintro _ ⟨r, _, rfl⟩; simp
        exact (closure_minimal hsub (isClosed_eq Complex.continuous_im continuous_const)) hcl
      have hre : lam.re ∈ closure (Set.range (W54.eigW φ)) := by
        have := map_mem_closure Complex.continuous_re hcl (t := Set.range (W54.eigW φ)) (by
          rintro _ ⟨r, hr, rfl⟩; simpa using hr)
        exact this
      have hlam_eq : lam = ((lam.re : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [him]
      apply hlam
      refine ⟨lam.re, ⟨?_, ?_⟩, hlam_eq.symm⟩
      · have hx0 : 0 ≤ lam.re := by
          have : closure (Set.range (W54.eigW φ)) ⊆ Set.Ici 0 :=
            closure_minimal (by rintro _ ⟨p, rfl⟩; exact W54.eigW_nonneg φ p) isClosed_Ici
          exact this hre
        rcases hx0.lt_or_eq with h | h
        · exact h
        · exfalso; apply hne'; rw [hlam_eq, ← h]; simp
      · refine closure_mono ?_ hre
        rintro _ ⟨p, rfl⟩
        obtain ⟨n, hn⟩ := W54.eigW_mem φ p
        exact ⟨n, hn⟩
    obtain ⟨δ, hδ, hδp⟩ := hδ
    set m : B → ℂ := fun i => (((cB i : ℝ) : ℂ) - lam)⁻¹ with hmdef
    have hm : ∀ i, ‖m i‖ ≤ 1 / δ := by
      intro i
      rw [hmdef]
      simp only
      rw [norm_inv, one_div]
      exact inv_anti₀ hδ (hδp _)
    have hcm : ∀ i, (((cB i : ℝ) : ℂ) - lam) * m i = 1 := by
      intro i
      have hne0 : (((cB i : ℝ) : ℂ) - lam) ≠ 0 := by
        intro h0
        have := hδp (pB i.1 i.2)
        have e : ((W54.eigW φ (pB i.1 i.2) : ℝ) : ℂ) - lam = ((cB i : ℝ) : ℂ) - lam := rfl
        rw [e, h0, norm_zero] at this
        linarith
      exact mul_inv_cancel₀ hne0
    set L := W54.mulL2 m (1 / δ) (by positivity) hm with hL
    set Bop : H →L[ℂ] H := (hbB.repr.symm.toLinearIsometry.toContinuousLinearMap).comp
      (L.comp hbB.repr.toLinearIsometry.toContinuousLinearMap) with hBop
    have hrepr : ∀ y i, hbB.repr (Bop y) i = m i * hbB.repr y i := by
      intro y i
      simp only [hBop, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
        LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.apply_symm_apply]
      exact W54.mulL2_apply m (1 / δ) _ hm _ i
    apply hspec
    refine ⟨Bop, fun y => ?_, fun q hq => ?_⟩
    · set z := Bop y with hz
      have hcoef : ∀ i, hbB.repr (y + lam • z) i = ((cB i : ℝ) : ℂ) * hbB.repr z i := by
        intro i
        rw [map_add, map_smul]
        show hbB.repr y i + lam * hbB.repr z i = _
        rw [hz, hrepr]
        have := hcm i
        linear_combination (-(hbB.repr y i)) * this
      have hpair := (hbB.hasSum_repr z).prodMk (hbB.hasSum_repr (y + lam • z))
      rw [hAset]
      apply (W54.dG_closed M.toStarSubalgebra ψ).mem_of_tendsto hpair
        (Filter.Eventually.of_forall (fun s => ?_))
      apply W54.dG_sum M.toStarSubalgebra ψ s _ (fun i _ => ?_)
      have := W54.dG_smul M.toStarSubalgebra ψ (hbB.repr z i) (hcB i)
      convert this using 1
      rw [hbcoe, hcoef]
      ext
      · simp
      · simp only [Prod.smul_snd]
        rw [smul_smul, mul_comm]
    · apply hbB.repr.injective
      ext i
      rw [hrepr, map_sub, map_smul]
      show m i * (hbB.repr q.2 i - lam * hbB.repr q.1 i) = hbB.repr q.1 i
      have hq2 : hbB.repr q.2 i = ((cB i : ℝ) : ℂ) * hbB.repr q.1 i := by
        rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply, hbcoe]
        exact W54.dG_coeff _ ψ hq (hcB i)
      rw [hq2]
      have := hcm i
      linear_combination (hbB.repr q.1 i) * this
  · rintro ⟨g, ⟨hg0, hgcl⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · rintro ⟨Bop, hB1, hB2⟩
      have hε : 0 < 1 / (‖Bop‖ + 1) := by positivity
      obtain ⟨r, hrS, hr⟩ := Metric.mem_closure_iff.mp hgcl _ hε
      obtain ⟨n, rfl⟩ := hrS
      have hpe := W54.eigW_posW φ n
      have hx0 := W54.wv_ne φ M R T ψ hb (W54.posW n) (W54.posW (-n))
      have hxe := W54.part1 φ M R T ψ hb (W54.posW n) (W54.posW (-n))
      set x := (W54.Vw φ R (W54.posW n) * star (W54.Vw φ R (W54.posW (-n)))) ψ with hx
      have hx0' : x ≠ 0 := hx0
      set c := ((wordCoeff φ (W54.posW n) / wordCoeff φ (W54.posW (-n))) ^ 2 : ℝ) with hc
      have hc' : c = ∏ j, (φ.α j ^ 2) ^ (n j) := hpe
      have h2 := hB2 _ hxe
      simp only at h2
      have e : (c : ℂ) • x - (g : ℂ) • x = ((c - g : ℝ) : ℂ) • x := by
        rw [Complex.ofReal_sub, sub_smul]
      rw [e, map_smul] at h2
      have hn : ‖x‖ ≤ |c - g| * (‖Bop‖ * ‖x‖) := by
        calc ‖x‖ = ‖((c - g : ℝ) : ℂ) • Bop x‖ := by rw [h2]
          _ = |c - g| * ‖Bop x‖ := by rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
          _ ≤ |c - g| * (‖Bop‖ * ‖x‖) := by gcongr; exact Bop.le_opNorm x
      have hcg : |c - g| < 1 / (‖Bop‖ + 1) := by
        rw [hc', abs_sub_comm, ← Real.dist_eq]; exact hr
      have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0'
      have hBn := norm_nonneg Bop
      have h3 : |c - g| * (‖Bop‖ * ‖x‖) < ‖x‖ := by
        have h4 : |c - g| * ‖Bop‖ < 1 := by
          calc |c - g| * ‖Bop‖ ≤ 1 / (‖Bop‖ + 1) * ‖Bop‖ := by gcongr
            _ < 1 := by
                rw [div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]
                linarith
        calc |c - g| * (‖Bop‖ * ‖x‖) = (|c - g| * ‖Bop‖) * ‖x‖ := by ring
          _ < 1 * ‖x‖ := by gcongr
          _ = ‖x‖ := one_mul _
      linarith
    · simp only [Set.mem_singleton_iff, Complex.ofReal_eq_zero]
      exact hg0.ne'
