-- Prove2me | solution 1 for TensorIso233.BQP.lemma_3_2
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T15:45:43.186059+00:00
-- url     : https://prove2.me/submissions/a58d7fe0-a83b-4c7d-853b-c8ae58bcf57c

import Definitions.hex_5b.hex_5d.Def_TensorIso233_BQP_Bilinear

open TensorIso233.BQP

namespace P2M_81e32e99

lemma reduce_mk {e f g : ℕ} (μ : (Fin e → ℤ) →ₗ[ℤ] (Fin f → ℤ) →ₗ[ℤ] (Fin g → ℤ))
    (u : Fin e → ℤ) (v : Fin f → ℤ) :
    ((reduce μ u (Submodule.Quotient.mk v) : satSpan μ) : Fin g → ℤ) = μ u v := rfl

/-- Extension of isomorphisms along split short exact sequences. -/
lemma extend {M M' : Type*} [AddCommGroup M] [AddCommGroup M'] (N : Submodule ℤ M)
    (N' : Submodule ℤ M') [Module.Projective ℤ (M ⧸ N)] [Module.Projective ℤ (M' ⧸ N')]
    (φ : N ≃ₗ[ℤ] N') (ψ : (M ⧸ N) ≃ₗ[ℤ] (M' ⧸ N')) :
    ∃ T : M ≃ₗ[ℤ] M', (∀ x : N, T x = φ x) ∧ (∀ x : M, N'.mkQ (T x) = ψ (N.mkQ x)) := by
  obtain ⟨l, hl⟩ := Module.projective_lifting_property N.mkQ LinearMap.id N.mkQ_surjective
  obtain ⟨l', hl'⟩ := Module.projective_lifting_property N'.mkQ LinearMap.id N'.mkQ_surjective
  obtain ⟨E, hE1, hE2⟩ :=
    (LinearMap.exact_subtype_mkQ N).splitSurjectiveEquiv N.injective_subtype ⟨l, hl⟩
  obtain ⟨E', hE1', hE2'⟩ :=
    (LinearMap.exact_subtype_mkQ N').splitSurjectiveEquiv N'.injective_subtype ⟨l', hl'⟩
  refine ⟨E.trans ((φ.prodCongr ψ).trans E'.symm), ?_, ?_⟩
  · intro x
    have h1 : (x : M) = E.symm (x, 0) := by
      have := LinearMap.congr_fun hE1 x
      simpa using this
    have h2 : ((φ x : N') : M') = E'.symm (φ x, 0) := by
      have := LinearMap.congr_fun hE1' (φ x)
      simpa using this
    rw [h2, h1]
    simp
  · intro x
    have h1 : N'.mkQ (E.trans ((φ.prodCongr ψ).trans E'.symm) x)
        = (E' (E.trans ((φ.prodCongr ψ).trans E'.symm) x)).2 := by
      have := LinearMap.congr_fun hE2' (E.trans ((φ.prodCongr ψ).trans E'.symm) x)
      simpa using this
    have h2 : N.mkQ x = (E x).2 := by
      have := LinearMap.congr_fun hE2 x
      simpa using this
    rw [h1, h2]
    simp


variable {e f g : ℕ}

lemma unused_le (μ μ' : (Fin e → ℤ) →ₗ[ℤ] (Fin f → ℤ) →ₗ[ℤ] (Fin g → ℤ))
    (S : (Fin e → ℤ) ≃ₗ[ℤ] (Fin e → ℤ)) (Q : (Fin f → ℤ) ≃ₗ[ℤ] (Fin f → ℤ))
    (P : (Fin g → ℤ) ≃ₗ[ℤ] (Fin g → ℤ)) (h : ∀ u v, P (μ u v) = μ' (S u) (Q v)) :
    (unusedDirs μ).map (Q : (Fin f → ℤ) →ₗ[ℤ] (Fin f → ℤ)) ≤ unusedDirs μ' := by
  rintro _ ⟨v, hv, rfl⟩
  simp only [unusedDirs, LinearMap.mem_ker] at hv ⊢
  refine LinearMap.ext fun u' => ?_
  have hu := LinearMap.congr_fun hv (S.symm u')
  simp only [LinearMap.flip_apply, LinearMap.zero_apply] at hu ⊢
  have := h (S.symm u') v
  rw [hu, map_zero, LinearEquiv.apply_symm_apply] at this
  simpa using this.symm

/-- The rational extension of an integral linear map. -/
def ratExt (P : (Fin g → ℤ) →ₗ[ℤ] (Fin g → ℤ)) : (Fin g → ℚ) →ₗ[ℚ] (Fin g → ℚ) :=
  Matrix.mulVecLin (fun i j => ((P (Pi.single j 1) i : ℤ) : ℚ))

lemma ratExt_castQ (P : (Fin g → ℤ) →ₗ[ℤ] (Fin g → ℤ)) (w : Fin g → ℤ) :
    ratExt P (castQ g w) = castQ g (P w) := by
  have hw : P w = ∑ j, w j • P (Pi.single j 1) := by
    conv_lhs => rw [show w = ∑ j, w j • Pi.single j 1 from by
      ext k; simp [Finset.sum_apply, Pi.single_apply]]
    simp only [map_sum, map_zsmul]
  rw [hw]
  ext i
  show (∑ j, ((P (Pi.single j 1) i : ℤ) : ℚ) * (w j : ℚ)) =
    (((∑ j, w j • P (Pi.single j 1)) i : ℤ) : ℚ)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

lemma sat_le (μ μ' : (Fin e → ℤ) →ₗ[ℤ] (Fin f → ℤ) →ₗ[ℤ] (Fin g → ℤ))
    (S : (Fin e → ℤ) ≃ₗ[ℤ] (Fin e → ℤ)) (Q : (Fin f → ℤ) ≃ₗ[ℤ] (Fin f → ℤ))
    (P : (Fin g → ℤ) ≃ₗ[ℤ] (Fin g → ℤ)) (h : ∀ u v, P (μ u v) = μ' (S u) (Q v)) :
    (satSpan μ).map (P : (Fin g → ℤ) →ₗ[ℤ] (Fin g → ℤ)) ≤ satSpan μ' := by
  rintro _ ⟨w, hw, rfl⟩
  change castQ g w ∈ Submodule.span ℚ _ at hw
  change castQ g (P w) ∈ Submodule.span ℚ _
  have hPw := ratExt_castQ (P : (Fin g → ℤ) →ₗ[ℤ] (Fin g → ℤ)) w
  simp only [LinearEquiv.coe_coe] at hPw
  rw [← hPw]
  have hle : Submodule.span ℚ (Set.range fun p : (Fin e → ℤ) × (Fin f → ℤ) => castQ g (μ p.1 p.2))
      ≤ (Submodule.span ℚ (Set.range fun p : (Fin e → ℤ) × (Fin f → ℤ) =>
          castQ g (μ' p.1 p.2))).comap (ratExt (P : (Fin g → ℤ) →ₗ[ℤ] (Fin g → ℤ))) := by
    rw [Submodule.span_le]
    rintro _ ⟨⟨u, v⟩, rfl⟩
    simp only [SetLike.mem_coe, Submodule.mem_comap]
    rw [ratExt_castQ]
    simp only [LinearEquiv.coe_coe, h]
    exact Submodule.subset_span ⟨(S u, Q v), rfl⟩
  exact hle hw


lemma tf_unused (μ : (Fin e → ℤ) →ₗ[ℤ] (Fin f → ℤ) →ₗ[ℤ] (Fin g → ℤ)) :
    Module.IsTorsionFree ℤ ((Fin f → ℤ) ⧸ unusedDirs μ) := by
  refine Module.IsTorsionFree.of_smul_eq_zero fun r x hx => ?_
  induction x using Submodule.Quotient.induction_on with
  | H v =>
  by_cases hr : r = 0
  · exact Or.inl hr
  right
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hx
  rw [Submodule.Quotient.mk_eq_zero]
  simp only [unusedDirs, LinearMap.mem_ker] at hx ⊢
  refine LinearMap.ext fun u => ?_
  have := LinearMap.congr_fun hx u
  simp only [map_zsmul, LinearMap.smul_apply, LinearMap.flip_apply, LinearMap.zero_apply] at this ⊢
  exact (smul_eq_zero.mp this).resolve_left hr

lemma tf_sat (μ : (Fin e → ℤ) →ₗ[ℤ] (Fin f → ℤ) →ₗ[ℤ] (Fin g → ℤ)) :
    Module.IsTorsionFree ℤ ((Fin g → ℤ) ⧸ satSpan μ) := by
  refine Module.IsTorsionFree.of_smul_eq_zero fun r x hx => ?_
  induction x using Submodule.Quotient.induction_on with
  | H w =>
  by_cases hr : r = 0
  · exact Or.inl hr
  right
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hx
  rw [Submodule.Quotient.mk_eq_zero]
  change castQ g (r • w) ∈ Submodule.span ℚ _ at hx
  change castQ g w ∈ Submodule.span ℚ _
  rw [map_zsmul] at hx
  have hr' : (r : ℚ) ≠ 0 := by exact_mod_cast hr
  have : castQ g w = ((r : ℚ)⁻¹) • ((r : ℚ) • castQ g w) := by
    rw [smul_smul, inv_mul_cancel₀ hr', one_smul]
  rw [this]
  apply Submodule.smul_mem
  rw [Int.cast_smul_eq_zsmul]
  exact hx

end P2M_81e32e99

theorem solution {e f g : ℕ} (μ μ' : (Fin e → ℤ) →ₗ[ℤ] (Fin f → ℤ) →ₗ[ℤ] (Fin g → ℤ))
    (hK : Module.finrank ℤ (unusedDirs μ) = Module.finrank ℤ (unusedDirs μ'))
    (hH : Module.finrank ℤ (satSpan μ) = Module.finrank ℤ (satSpan μ')) :
    IsoBilin μ μ' ↔ IsoBilin (reduce μ) (reduce μ') := by
  constructor
  · rintro ⟨S, Q, P, h⟩
    have h' : ∀ u v, P.symm (μ' u v) = μ (S.symm u) (Q.symm v) := by
      intro u v
      rw [LinearEquiv.symm_apply_eq, h, LinearEquiv.apply_symm_apply,
        LinearEquiv.apply_symm_apply]
    have hKQ : (unusedDirs μ).map (Q : (Fin f → ℤ) →ₗ[ℤ] (Fin f → ℤ)) = unusedDirs μ' := by
      refine le_antisymm (P2M_81e32e99.unused_le μ μ' S Q P h) ?_
      have := P2M_81e32e99.unused_le μ' μ S.symm Q.symm P.symm h'
      intro x hx
      exact ⟨Q.symm x, this ⟨x, hx, rfl⟩, by simp⟩
    have hHP : (satSpan μ).map (P : (Fin g → ℤ) →ₗ[ℤ] (Fin g → ℤ)) = satSpan μ' := by
      refine le_antisymm (P2M_81e32e99.sat_le μ μ' S Q P h) ?_
      have := P2M_81e32e99.sat_le μ' μ S.symm Q.symm P.symm h'
      intro x hx
      exact ⟨P.symm x, this ⟨x, hx, rfl⟩, by simp⟩
    refine ⟨S, Submodule.Quotient.equiv _ _ Q hKQ, P.ofSubmodules _ _ hHP, fun u x => ?_⟩
    induction x using Submodule.Quotient.induction_on with
    | H v =>
    apply Subtype.ext
    show P (μ u v) = μ' (S u) (Q v)
    exact h u v
  · rintro ⟨S, Qb, Pb, h⟩
    have := P2M_81e32e99.tf_unused μ
    have := P2M_81e32e99.tf_unused μ'
    have := P2M_81e32e99.tf_sat μ
    have := P2M_81e32e99.tf_sat μ'
    obtain ⟨Q, -, hQ⟩ := P2M_81e32e99.extend (unusedDirs μ) (unusedDirs μ')
      (LinearEquiv.ofFinrankEq _ _ hK) Qb
    have hq : Module.finrank ℤ ((Fin g → ℤ) ⧸ satSpan μ) =
        Module.finrank ℤ ((Fin g → ℤ) ⧸ satSpan μ') := by
      have h1 := Submodule.finrank_quotient_add_finrank (satSpan μ)
      have h2 := Submodule.finrank_quotient_add_finrank (satSpan μ')
      omega
    obtain ⟨P, hP, -⟩ := P2M_81e32e99.extend (satSpan μ) (satSpan μ') Pb
      (LinearEquiv.ofFinrankEq _ _ hq)
    refine ⟨S, Q, P, fun u v => ?_⟩
    have e1 := hP ⟨μ u v, mem_satSpan μ u v⟩
    have e2 := h u (Submodule.Quotient.mk v)
    have e3 := hQ v
    simp only [Submodule.mkQ_apply] at e3
    rw [← e3] at e2
    have e4 := congrArg Subtype.val e2
    rw [P2M_81e32e99.reduce_mk] at e4
    rw [e1]
    exact e4
