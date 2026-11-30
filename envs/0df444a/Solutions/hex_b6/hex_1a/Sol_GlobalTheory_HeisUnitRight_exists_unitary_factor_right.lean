-- Prove2me | solution 1 for GlobalTheory.HeisUnitRight.exists_unitary_factor_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:11:47.978179+00:00
-- url     : https://prove2.me/submissions/11d2ca9f-b4f5-4ca3-9b3e-11f6aa0ebb23

import Mathlib
import Definitions.hex_e4.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsWeilCharacterDetEqAbsDetPowStatement
import Definitions.hex_9c.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchroedingerOperatorHeisenbergPreservesSchwartzBStatement
import Definitions.hex_5e.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilMatrixTransportSchwartz
import Theorems.hex_a7.hex_75.Thm_GlobalTheory_HeisUnitRight_comp_mem_SB
import Theorems.hex_f1.hex_5d.Thm_GlobalTheory_HeisUnitRight_exists_haar_transport
import Theorems.hex_cc.hex_ed.Thm_GlobalTheory_T_abs_weilCharacter_det_eq_abs_det_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open GlobalTheory GlobalTheory.HeisUnitRight
namespace GlobalTheory.HeisUnitRight
theorem _root_.solution : ∀ {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n d : ℕ} (ψ0 : AddChar k ℂ), Continuous ψ0 → ψ0 ≠ 1 →
    ∀ (ι : ((Fin d × Fin n → k) → ℂ) →ₗ[ℂ] (Matrix (Fin d) (Fin n) k → ℂ)),
    Set.BijOn ι (GlobalTheory.WeilM.SB (Fin d × Fin n → k) : Set _) (GlobalTheory.WeilM.SB (Matrix (Fin d) (Fin n) k) : Set _) →
    ∀ (Tr : Matrix (Fin d) (Fin n) k → ((Fin d × Fin n → k) → ℂ) → (Fin d × Fin n → k) → ℂ)
      (Mu : (Matrix (Fin d) (Fin n) k →ₗ[k] k) → ((Fin d × Fin n → k) → ℂ) → (Fin d × Fin n → k) → ℂ),
    (∀ C, ∀ φ ∈ GlobalTheory.WeilM.SB _, Tr C φ ∈ GlobalTheory.WeilM.SB _ ∧ ι (Tr C φ) = fun Y => ι φ (Y + C)) →
    (∀ l, ∀ φ ∈ GlobalTheory.WeilM.SB _, Mu l φ ∈ GlobalTheory.WeilM.SB _ ∧ ι (Mu l φ) = fun Y => ψ0 (l Y) * ι φ Y) →
    (∀ μ : @MeasureTheory.Measure (Fin d × Fin n → k) (borel _), @MeasureTheory.Measure.IsAddHaarMeasure _ _ _ (borel _) μ →
      ∀ C, ∀ φ ∈ GlobalTheory.WeilM.SB _, ∀ φ' ∈ GlobalTheory.WeilM.SB _,
        ∫ y, Tr C φ y * (starRingEnd ℂ) (Tr C φ' y) ∂μ = ∫ y, φ y * (starRingEnd ℂ) (φ' y) ∂μ) →
    (∀ μ : @MeasureTheory.Measure (Fin d × Fin n → k) (borel _), @MeasureTheory.Measure.IsAddHaarMeasure _ _ _ (borel _) μ →
      ∀ l, ∀ φ ∈ GlobalTheory.WeilM.SB _, ∀ φ' ∈ GlobalTheory.WeilM.SB _,
        ∫ y, Mu l φ y * (starRingEnd ℂ) (Mu l φ' y) ∂μ = ∫ y, φ y * (starRingEnd ℂ) (φ' y) ∂μ) →
    ∀ (S : GL (Fin n) k → ((Fin d × Fin n → k) → ℂ) → (Fin d × Fin n → k) → ℂ),
    (∀ g, ∀ φ ∈ GlobalTheory.WeilM.SB _, S g φ ∈ GlobalTheory.WeilM.SB _) →
    (∀ g, ∀ φ ∈ GlobalTheory.WeilM.SB _, ∀ μ : @MeasureTheory.Measure (Fin d × Fin n → k) (borel _),
      @MeasureTheory.Measure.IsAddHaarMeasure _ _ _ (borel _) μ → ∫⁻ y, ‖S g φ y‖ₑ ^ 2 ∂μ = ∫⁻ y, ‖φ y‖ₑ ^ 2 ∂μ) →
    ∀ χ : kˣ →* ℂˣ, (∀ g, ∀ φ ∈ GlobalTheory.WeilM.SB _, ι (S g φ) = fun Y => (χ (Matrix.GeneralLinearGroup.det g) : ℂ) * ι φ (Y * g.val)) →
    ∃ ν : kˣ →* ℂˣ, (∀ x, ‖(ν x : ℂ)‖ = 1) ∧ ∀ g : GL (Fin n) k,
      (χ (Matrix.GeneralLinearGroup.det g) : ℂ) = ν (Matrix.GeneralLinearGroup.det g) * GlobalTheory.SplitFlip.apow (Matrix.GeneralLinearGroup.det g) ((d : ℂ) / 2) := by
  intro k _ _ _ _ n d ψ0 hψc hψ1 ι hι Tr Mu hTr hMu hTrI hMuI S hS hSI χ hχ
  let e := swapEquiv k (Fin n) (Fin d)
  let t := transposeHomeo k (Fin n) (Fin d)
  have hup : ∀ {φ}, φ ∈ GlobalTheory.WeilM.SB (Fin n × Fin d → k) → φ ∘ e.symm ∈ GlobalTheory.WeilM.SB (Fin d × Fin n → k) :=
    fun h => comp_mem_SB e.symm.toHomeomorph h
  have hdown : ∀ {φ}, φ ∈ GlobalTheory.WeilM.SB (Fin d × Fin n → k) → φ ∘ e ∈ GlobalTheory.WeilM.SB (Fin n × Fin d → k) :=
    fun h => comp_mem_SB e.toHomeomorph h
  let ι' : ((Fin n × Fin d → k) → ℂ) →ₗ[ℂ] (Matrix (Fin n) (Fin d) k → ℂ) :=
    (LinearMap.funLeft ℂ ℂ t) ∘ₗ ι ∘ₗ (LinearMap.funLeft ℂ ℂ e.symm)
  have hι' : ∀ φ Z, ι' φ Z = ι (φ ∘ e.symm) Zᵀ := fun _ _ => rfl
  have hι'' : ∀ φ Z, ι' (φ ∘ e) Z = ι φ Zᵀ := fun _ _ => rfl
  refine GlobalTheory.T.abs_weilCharacter_det_eq_abs_det_pow ψ0 hψc hψ1 ι' ⟨?_, ?_, ?_⟩
    (fun C φ => Tr Cᵀ (φ ∘ e.symm) ∘ e)
    (fun l φ => Mu (l ∘ₗ (Matrix.transposeLinearEquiv (Fin d) (Fin n) k k).toLinearMap) (φ ∘ e.symm) ∘ e)
    ?_ ?_ ?_ ?_ (fun g φ => S g (φ ∘ e.symm) ∘ e) ?_ ?_ χ ?_
  · intro φ hφ
    exact comp_mem_SB t (hι.mapsTo (hup hφ))
  · intro φ hφ φ' hφ' h
    have h1 : ι (φ ∘ e.symm) = ι (φ' ∘ e.symm) := funext fun Y => congrFun h Yᵀ
    have h2 := hι.injOn (hup hφ) (hup hφ') h1
    exact funext fun y => congrFun h2 (e y)
  · intro F hF
    obtain ⟨φ, hφ, hφF⟩ := hι.surjOn (comp_mem_SB t.symm hF)
    refine ⟨φ ∘ e, hdown hφ, funext fun Z => ?_⟩
    rw [hι'', hφF]
    rfl
  · intro C φ hφ
    obtain ⟨h1, h2⟩ := hTr Cᵀ _ (hup hφ)
    refine ⟨hdown h1, funext fun Z => ?_⟩
    rw [hι'', h2, hι', Matrix.transpose_add]
  · intro l φ hφ
    obtain ⟨h1, h2⟩ := hMu (l ∘ₗ (Matrix.transposeLinearEquiv (Fin d) (Fin n) k k).toLinearMap) _ (hup hφ)
    refine ⟨hdown h1, funext fun Z => ?_⟩
    rw [hι'', h2, hι']
    rfl
  · intro μ hμ C φ hφ φ' hφ'
    obtain ⟨μ', hμ', h1, -⟩ := exists_haar_transport e μ hμ
    have h := hTrI μ' hμ' Cᵀ _ (hup hφ) _ (hup hφ')
    rw [h1, h1] at h
    exact h
  · intro μ hμ l φ hφ φ' hφ'
    obtain ⟨μ', hμ', h1, -⟩ := exists_haar_transport e μ hμ
    have h := hMuI μ' hμ' (l ∘ₗ (Matrix.transposeLinearEquiv (Fin d) (Fin n) k k).toLinearMap) _ (hup hφ) _ (hup hφ')
    rw [h1, h1] at h
    exact h
  · intro g φ hφ
    exact hdown (hS g _ (hup hφ))
  · intro g φ hφ μ hμ
    obtain ⟨μ', hμ', -, h1⟩ := exists_haar_transport e μ hμ
    have h := hSI g _ (hup hφ) μ' hμ'
    rw [h1, h1] at h
    exact h
  · intro g φ hφ
    refine funext fun Z => ?_
    rw [hι'', hχ g _ (hup hφ), hι', Matrix.transpose_mul, Matrix.transpose_transpose]
end GlobalTheory.HeisUnitRight
