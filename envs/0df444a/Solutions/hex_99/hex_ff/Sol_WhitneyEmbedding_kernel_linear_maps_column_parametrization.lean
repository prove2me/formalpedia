-- Prove2me | solution 1 for WhitneyEmbedding.kernel_linear_maps_column_parametrization
-- status  : ACCEPTED   (prove)
-- author  : @wojtek_politarczyk
-- created : 2026-12-16T22:39:08.901047+00:00
-- url     : https://prove2.me/submissions/133ef925-322e-4ba5-9b9b-fc352afd634b

import Mathlib
open Function Filter Module Set Topology
open scoped ContDiff

theorem solution (N k : ℕ) (m : Fin N) :
    ∃ (Ψ : EuclideanSpace ℝ (Fin N) →
          (EuclideanSpace ℝ (Fin (k * (N - 1))) →L[ℝ]
            (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin k))))
      (Φ : (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin k)) →L[ℝ]
            EuclideanSpace ℝ (Fin (k * (N - 1)))),
      ContDiffOn ℝ ∞ Ψ {w | w m ≠ 0} ∧
      (∀ w c, Φ (Ψ w c) = c) ∧
      ∀ w : EuclideanSpace ℝ (Fin N), w m ≠ 0 →
        ∀ L : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin k),
          L w = 0 ↔ ∃ c, Ψ w c = L := by
  classical
  let em : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single m 1
  let pm : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ := EuclideanSpace.proj m
  have hpm : pm em = 1 := by simp [pm, em]
  have hpmw : ∀ w : EuclideanSpace ℝ (Fin N), pm w = w m := fun w => by simp [pm]
  -- `Q u = u - u_m e_m` kills the `m`-th coordinate
  let Q : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
    ContinuousLinearMap.id ℝ _ - pm.smulRight em
  have hQ : ∀ u, Q u = u - pm u • em := fun u => by simp [Q]
  have hQem : Q em = 0 := by simp [hQ, hpm]
  have hpmQ : ∀ u, pm (Q u) = 0 := fun u => by simp [hQ, hpm]
  -- the subspace `Hm` of maps vanishing on `e_m`
  let ev : (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin k)) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin k) := (ContinuousLinearMap.apply ℝ _ em).toLinearMap
  have hev : ∀ L, ev L = L em := fun L => rfl
  let Hm := LinearMap.ker ev
  have hev_surj : Surjective ev := fun a => ⟨pm.smulRight a, by simp [hev, hpm]⟩
  have hfinH : finrank ℝ (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin k)) = N * k := by
    rw [← (LinearMap.toContinuousLinearMap (𝕜 := ℝ)
      (E := EuclideanSpace ℝ (Fin N)) (F' := EuclideanSpace ℝ (Fin k))).finrank_eq,
      Module.finrank_linearMap, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
  have hfinHm : finrank ℝ (EuclideanSpace ℝ (Fin (k * (N - 1)))) = finrank ℝ Hm := by
    have h1 : finrank ℝ (LinearMap.range ev) + finrank ℝ Hm =
        finrank ℝ (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin k)) :=
      LinearMap.finrank_range_add_finrank_ker ev
    rw [LinearMap.range_eq_top.mpr hev_surj, finrank_top, finrank_euclideanSpace_fin, hfinH] at h1
    rw [finrank_euclideanSpace_fin, Nat.mul_sub, mul_one, mul_comm]
    omega
  let e := ContinuousLinearEquiv.ofFinrankEq (E := EuclideanSpace ℝ (Fin (k * (N - 1))))
    (F := Hm) hfinHm
  let ι : EuclideanSpace ℝ (Fin (k * (N - 1))) →L[ℝ]
      (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin k)) :=
    Hm.subtypeL.comp e.toContinuousLinearMap
  have hιe : ∀ c, ι c = (e c : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin k)) :=
    fun c => rfl
  have hιem : ∀ c, ι c em = 0 := fun c => (e c).2
  -- precomposition with `Q` lands in `Hm`
  let pre : (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin k)) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin k)) :=
    { toFun := fun L => L.comp Q
      map_add' := fun a b => by ext; simp
      map_smul' := fun r a => by ext; simp }
  have hpre : ∀ L, pre L ∈ Hm := fun L => by
    show ev (L.comp Q) = 0
    simp [hev, hQem]
  let Φ : (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin k)) →L[ℝ]
      EuclideanSpace ℝ (Fin (k * (N - 1))) :=
    LinearMap.toContinuousLinearMap
      (e.symm.toLinearEquiv.toLinearMap ∘ₗ LinearMap.codRestrict Hm pre hpre)
  -- `B w K = pm ⊗ K w`
  let B : EuclideanSpace ℝ (Fin N) →
      (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin k)) →L[ℝ]
      (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin k)) := fun w =>
    LinearMap.toContinuousLinearMap
      { toFun := fun K => pm.smulRight (K w)
        map_add' := fun a b => by ext; simp [smul_add]
        map_smul' := fun r a => by ext; simp [smul_comm r] }
  let Ψ : EuclideanSpace ℝ (Fin N) →
      (EuclideanSpace ℝ (Fin (k * (N - 1))) →L[ℝ]
        (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin k))) :=
    fun w => ι - (w m)⁻¹ • ((B w).comp ι)
  have hΨ : ∀ w c u, Ψ w c u = ι c u - (w m)⁻¹ • (pm u • ι c w) := by
    intro w c u; simp [Ψ, B]
  refine ⟨Ψ, Φ, ?_, ?_, ?_⟩
  · -- smoothness, checked pointwise on `c` and `u`
    have hinv : ContDiffOn ℝ ∞ (fun w : EuclideanSpace ℝ (Fin N) => (w m)⁻¹) {w | w m ≠ 0} := by
      have hc : ContDiff ℝ ∞ (fun w : EuclideanSpace ℝ (Fin N) => w m) :=
        (EuclideanSpace.proj (𝕜 := ℝ) m).contDiff
      exact hc.contDiffOn.inv (fun w hw => hw)
    rw [contDiffOn_clm_apply]
    intro c
    rw [contDiffOn_clm_apply]
    intro u
    simp_rw [hΨ]
    exact contDiffOn_const.sub
      (hinv.smul ((ι c).contDiff.contDiffOn.const_smul (pm u)))
  · -- left inverse
    intro w c
    have hcod : LinearMap.codRestrict Hm pre hpre (Ψ w c) = e c := by
      apply Subtype.ext
      ext1 u
      show Ψ w c (Q u) = ι c u
      rw [hΨ, hpmQ, zero_smul, smul_zero, sub_zero, hQ, map_sub, map_smul, hιem, smul_zero,
        sub_zero]
    show e.symm (LinearMap.codRestrict Hm pre hpre (Ψ w c)) = c
    rw [hcod, ContinuousLinearEquiv.symm_apply_apply]
  · intro w hw L
    constructor
    · intro hLw
      refine ⟨e.symm ⟨pre L, hpre L⟩, ?_⟩
      have hιc : ι (e.symm ⟨pre L, hpre L⟩) = L.comp Q := by
        rw [hιe, ContinuousLinearEquiv.apply_symm_apply]; rfl
      ext1 u
      rw [hΨ, hιc]
      simp only [ContinuousLinearMap.comp_apply, hQ, map_sub, map_smul, hLw, hpmw, zero_sub,
        smul_neg, smul_smul]
      rw [mul_comm, mul_assoc, mul_inv_cancel₀ hw, mul_one]
      abel
    · rintro ⟨c, rfl⟩
      rw [hΨ, hpmw, smul_smul, inv_mul_cancel₀ hw, one_smul, sub_self]
