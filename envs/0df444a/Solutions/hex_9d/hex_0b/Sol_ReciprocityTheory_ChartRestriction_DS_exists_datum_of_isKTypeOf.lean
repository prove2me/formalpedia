-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.exists_datum_of_isKTypeOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T16:48:24.04892+00:00
-- url     : https://prove2.me/submissions/2058ca45-b751-4b8e-aecd-1217e28f1ae7

import Definitions.hex_eb.hex_77.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SigLamEquivData
import Definitions.hex_68.hex_dd.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SigLamLeOfKTypes
import Definitions.hex_7e.hex_27.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_ArbitraryB
import Definitions.hex_f6.hex_fa.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_Arbitrary
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_60.hex_43.Thm_ReciprocityTheory_ChartRestriction_DS_exists_isKHWVec_of_isKTypeOf
import Theorems.hex_42.hex_fc.Thm_ReciprocityTheory_ChartRestriction_DS_exists_moll_data
import Theorems.hex_1d.hex_d7.Thm_ReciprocityTheory_ChartRestriction_DS_isDerivedOn_smE
import Theorems.hex_78.hex_d8.Thm_ReciprocityTheory_ChartRestriction_DS_isKStableSub_of_kStable
import Theorems.hex_b7.hex_c5.Thm_ReciprocityTheory_ChartRestriction_DS_kStable_of_isKStableSub
import Theorems.hex_ca.hex_b9.Thm_ReciprocityTheory_ChartRestriction_DS_mem_smD_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {ε : Fin n → Bool}
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (hσ : IsURepOn (UJset ε) σ) {Λ : Fin n → ℝ} {S : Submodule ℂ H}
    (hS : Formalism.MainNotions.S.IsKTypeOf ε σ Λ S) :
    ∃ V : Submodule ℂ (smD ε σ), IsKIrrHW ε (smE ε σ) Λ V ∧ V ≠ ⊥ ∧
      (∀ k ∈ Kset ε, ∀ v ∈ V, ∃ w ∈ V, (w : H) = σ k v) ∧
      V.map (smD ε σ).subtype ≤ sSup {S' : Submodule ℂ H | Formalism.MainNotions.S.IsKTypeOf ε σ Λ S'} := by
  haveI : FiniteDimensional ℂ S := hS.1
  obtain ⟨α, hadd, hsmul, hαK, hαsm, hαS⟩ := exists_moll_data hσ S
  let A : H →ₗ[ℂ] H := { toFun := opConv ε σ α, map_add' := hadd, map_smul' := hsmul }
  have hAv : ∀ v, A v = opConv ε σ α v := fun v => rfl
  have hinj : ∀ w ∈ S, A w = 0 → w = 0 := by
    intro w hw h0
    have h1 := hαS w hw
    rw [← hAv, h0, zero_sub, norm_neg] at h1
    have h2 : ‖w‖ ≤ 0 := by linarith
    exact norm_le_zero_iff.1 h2
  have hcomm : ∀ k ∈ Kset ε, ∀ v, σ k (A v) = A (σ k v) := fun k hk v => hαK k hk v
  have hsm : ∀ v, A v ∈ smD ε σ := fun v => (mem_smD_iff ε σ _).2 (hαsm v)
  set S₁ : Submodule ℂ H := S.map A with hS₁
  have hS₁D : S₁ ≤ smD ε σ := by
    rintro _ ⟨w, _, rfl⟩
    exact hsm w
  have hirr : ∀ S' : Submodule ℂ H, S' ≤ S₁ → Formalism.MainNotions.S.IsKStableOn ε σ S' → S' = ⊥ ∨ S' = S₁ := by
    intro S' hS' hK'
    have hTK : Formalism.MainNotions.S.IsKStableOn ε σ (S ⊓ S'.comap A) := by
      intro g hg v hv
      rw [Submodule.mem_inf] at hv ⊢
      refine ⟨hS.2.1 g hg v hv.1, ?_⟩
      show A (σ g v) ∈ S'
      rw [← hcomm g hg v]
      exact hK' g hg _ hv.2
    rcases hS.2.2.1 (S ⊓ S'.comap A) inf_le_left hTK with h | h
    · left
      rw [eq_bot_iff]
      intro x hx
      obtain ⟨w, hw, rfl⟩ := hS' hx
      have hwT : w ∈ S ⊓ S'.comap A := Submodule.mem_inf.2 ⟨hw, hx⟩
      rw [h] at hwT
      rw [(Submodule.mem_bot ℂ).1 hwT, map_zero]
      exact Submodule.zero_mem _
    · right
      refine le_antisymm hS' ?_
      rintro _ ⟨w, hw, rfl⟩
      have hwT : w ∈ S ⊓ S'.comap A := by rw [h]; exact hw
      exact (Submodule.mem_inf.1 hwT).2
  have hS₁K : Formalism.MainNotions.S.IsKTypeOf ε σ Λ S₁ := by
    refine ⟨inferInstance, ?_, hirr, ?_, ?_⟩
    · rintro g hg _ ⟨w, hw, rfl⟩
      exact ⟨σ g w, hS.2.1 g hg w hw, (hcomm g hg w).symm⟩
    · obtain ⟨v, hv, hv0, hwt⟩ := hS.2.2.2.1
      refine ⟨A v, ⟨v, hv, rfl⟩, fun h => hv0 (hinj v hv h), ?_⟩
      intro θ hθ
      rw [hcomm _ hθ, hwt θ hθ, map_smul]
    · rintro μ _ ⟨w, hw, rfl⟩ hne hwt
      refine hS.2.2.2.2 μ w hw (fun h => hne (by rw [h, map_zero])) ?_
      intro θ hθ
      have h1 : A (σ (Matrix.diagonal (fun a => Complex.exp ((θ a : ℂ) * Complex.I))) w -
          Complex.exp (((∑ a, μ a * θ a : ℝ) : ℂ) * Complex.I) • w) = 0 := by
        rw [map_sub, map_smul, ← hcomm _ hθ, hwt θ hθ, sub_self]
      have h2 := hinj _ (Submodule.sub_mem _ (hS.2.1 _ hθ w hw) (Submodule.smul_mem _ _ hw)) h1
      exact sub_eq_zero.1 h2
  let V : Submodule ℂ (smD ε σ) := S₁.comap (smD ε σ).subtype
  have hVmap : V.map (smD ε σ).subtype = S₁ := by
    rw [Submodule.map_comap_subtype]
    exact inf_eq_right.2 hS₁D
  haveI hVfin : FiniteDimensional ℂ V :=
    LinearEquiv.finiteDimensional (Submodule.comapSubtypeEquivOfLe hS₁D).symm
  have hVK : ∀ k ∈ Kset ε, ∀ v ∈ V, ∃ w ∈ V, (w : H) = σ k v := by
    intro k hk v hv
    have hmem : σ k (v : H) ∈ S₁ := hS₁K.2.1 k hk _ hv
    exact ⟨⟨σ k v, hS₁D hmem⟩, hmem, rfl⟩
  have hD := isDerivedOn_smE hσ
  have hKsub : IsKStableSub ε (smE ε σ) V := isKStableSub_of_kStable hσ hD V hVfin hVK
  obtain ⟨w₀, hw₀S, hw₀, hw₀HW⟩ := exists_isKHWVec_of_isKTypeOf hσ hD hS₁K hS₁D
  refine ⟨V, ⟨hVfin, hKsub, ?_, w₀, hw₀S, hw₀, hw₀HW⟩, ?_, hVK, ?_⟩
  · intro S' hS'V hS'k
    haveI : FiniteDimensional ℂ S' := Submodule.finiteDimensional_of_le hS'V
    have hK' := kStable_of_isKStableSub hσ hD S' inferInstance hS'k
    rcases hirr (S'.map (smD ε σ).subtype) ((Submodule.map_mono hS'V).trans hVmap.le) (by
        rintro g hg _ ⟨x, hx, rfl⟩
        obtain ⟨y, hy, hyx⟩ := hK' g hg x hx
        exact ⟨y, hy, hyx⟩) with h | h
    · left
      exact Submodule.map_injective_of_injective (smD ε σ).injective_subtype (by rw [h, Submodule.map_bot])
    · right
      exact Submodule.map_injective_of_injective (smD ε σ).injective_subtype (by rw [h, hVmap])
  · intro h
    have hw₀V : w₀ ∈ V := hw₀S
    rw [h] at hw₀V
    exact hw₀ ((Submodule.mem_bot ℂ).1 hw₀V)
  · rw [hVmap]
    exact le_sSup hS₁K
end ReciprocityTheory.ChartRestriction.DS
