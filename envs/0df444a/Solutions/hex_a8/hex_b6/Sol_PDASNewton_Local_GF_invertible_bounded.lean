-- Prove2me | solution 1 for PDASNewton.Local.GF_invertible_bounded
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-01T21:41:12.971173+00:00
-- url     : https://prove2.me/submissions/85e9cbfd-e3e4-473d-baaf-7c77e03252a3

import Mathlib
import Definitions.hex_cf.hex_cc.Def_RobinsonSR_Schur_Setting
import Definitions.hex_60.hex_50.Def_PDASNewton_Local_Setting

namespace PDASGFSol

open PDASNewton.Local Matrix

variable {n : ℕ}

abbrev V (n : ℕ) := (Fin n → ℝ) × (Fin n → ℝ)

/-- `G_F` with the active set given directly. -/
noncomputable def T (A : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (S : Finset (Fin n)) :
    V n →L[ℝ] V n :=
  ((LinearMap.toContinuousLinearMap (Matrix.toLin' A)).comp
      (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin n → ℝ)) +
    ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin n → ℝ)).prod
  (ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin n → ℝ) -
    (ContinuousLinearMap.pi (fun i => (if i ∈ S then (1:ℝ) else 0) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i)).comp
      (ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin n → ℝ) +
        c • ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin n → ℝ)))

lemma GF_eq_T (A : Matrix (Fin n) (Fin n) ℝ) (ψ : Fin n → ℝ) (c : ℝ) (x : V n) :
    GF A ψ c x = T A c (activeSet c ψ x.1 x.2) := by
  have h : gm 0 (x.2 + c • (x.1 - ψ)) =
      fun i => if i ∈ activeSet c ψ x.1 x.2 then (1:ℝ) else 0 := by
    funext i
    simp only [gm, activeSet, Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply,
      Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.zero_apply]
    split_ifs <;> first | rfl | linarith
  unfold GF T Gm
  rw [h]

lemma T_injective (A : Matrix (Fin n) (Fin n) ℝ) (hA : RobinsonSR.Schur.IsPMatrix A)
    (c : ℝ) (hc : 0 < c) (S : Finset (Fin n)) : Function.Injective (T A c S) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨dy, dl⟩ hv
  have h1 : A *ᵥ dy + dl = 0 := by
    have := congrArg Prod.fst hv
    simpa [T] using this
  have hsnd := fun i => congrFun (congrArg Prod.snd hv) i
  have hdyS : ∀ i ∈ S, dy i = 0 := by
    intro i hi
    have := hsnd i
    simp [T, hi] at this
    exact this.resolve_left hc.ne'
  have hdlI : ∀ i ∉ S, dl i = 0 := by
    intro i hi
    simpa [T, hi] using hsnd i
  have hdy : dy = 0 := by
    by_cases hI : (Sᶜ).Nonempty
    · set M := A.submatrix (fun i : (Sᶜ : Finset (Fin n)) => (i : Fin n))
        (fun i : (Sᶜ : Finset (Fin n)) => (i : Fin n))
      have hdet : M.det ≠ 0 := (hA _ hI).ne'
      have hw : M *ᵥ (fun j => dy j) = 0 := by
        funext j
        have hj : (j : Fin n) ∉ S := Finset.mem_compl.1 j.2
        have e := congrFun h1 j
        simp only [Pi.add_apply, Pi.zero_apply, hdlI _ hj, add_zero] at e
        rw [Pi.zero_apply, ← e]
        simp only [M, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Pi.zero_apply]
        rw [Finset.sum_coe_sort (Sᶜ) (fun k => A j k * dy k)]
        rw [Finset.sum_subset (Finset.subset_univ _)]
        intro k _ hk
        have : k ∈ S := by simpa using hk
        simp [hdyS k this]
      have := Matrix.eq_zero_of_mulVec_eq_zero hdet hw
      funext i
      by_cases hi : i ∈ S
      · exact hdyS i hi
      · exact congrFun this ⟨i, Finset.mem_compl.2 hi⟩
    · funext i
      by_cases hi : i ∈ S
      · exact hdyS i hi
      · exact absurd ⟨i, Finset.mem_compl.2 hi⟩ hI
  subst hdy
  simp at h1
  simp [h1]

lemma exists_inv (L : V n →L[ℝ] V n) (h : Function.Injective L) :
    ∃ G : V n →L[ℝ] V n, G.comp L = ContinuousLinearMap.id ℝ _ ∧
      L.comp G = ContinuousLinearMap.id ℝ _ := by
  let e := LinearEquiv.ofInjectiveEndo (L : V n →ₗ[ℝ] V n) h
  refine ⟨LinearMap.toContinuousLinearMap (e.symm : V n →ₗ[ℝ] V n), ?_, ?_⟩
  · refine ContinuousLinearMap.ext fun v => ?_
    exact e.symm_apply_apply v
  · refine ContinuousLinearMap.ext fun v => ?_
    exact e.apply_symm_apply v

end PDASGFSol

theorem solution {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : RobinsonSR.Schur.IsPMatrix A) (ψ : Fin n → ℝ) (c : ℝ) (hc : 0 < c) :
    ∃ M : ℝ, ∀ x : (Fin n → ℝ) × (Fin n → ℝ),
      ∃ Ginv : ((Fin n → ℝ) × (Fin n → ℝ)) →L[ℝ] ((Fin n → ℝ) × (Fin n → ℝ)),
        Ginv.comp (PDASNewton.Local.GF A ψ c x) = ContinuousLinearMap.id ℝ _ ∧
        (PDASNewton.Local.GF A ψ c x).comp Ginv = ContinuousLinearMap.id ℝ _ ∧
        ‖Ginv‖ ≤ M := by
  have hS := fun S => PDASGFSol.exists_inv _ (PDASGFSol.T_injective A hA c hc S)
  choose G hG1 hG2 using hS
  refine ⟨∑ S, ‖G S‖, fun x => ?_⟩
  rw [PDASGFSol.GF_eq_T]
  exact ⟨G _, hG1 _, hG2 _,
    Finset.single_le_sum (fun S _ => norm_nonneg (G S)) (Finset.mem_univ _)⟩
