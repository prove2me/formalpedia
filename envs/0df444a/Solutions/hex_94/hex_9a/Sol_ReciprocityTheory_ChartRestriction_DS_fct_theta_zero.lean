-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.fct_theta_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T16:18:14.084936+00:00
-- url     : https://prove2.me/submissions/3832a671-746a-47bd-9554-f776ee2de3a0

import Definitions.hex_61.hex_5e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_DatumEmbeddingMemHlam
import Definitions.hex_f2.hex_e5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_RigidityTheorems_ClosGenStable
import Definitions.hex_94.hex_ba.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_KSchur
import Definitions.hex_5e.hex_a0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_FunctA
import Theorems.hex_ab.hex_d9.Thm_ReciprocityTheory_ChartRestriction_DS_fct_theta_equiv
import Theorems.hex_3e.hex_50.Thm_ReciprocityTheory_ChartRestriction_DS_fct_theta_mem
import Theorems.hex_60.hex_aa.Thm_ReciprocityTheory_ChartRestriction_DS_fct_theta_orth
import Theorems.hex_4e.hex_de.Thm_ReciprocityTheory_ChartRestriction_DS_datumV_casimir
import Theorems.hex_4e.hex_e5.Thm_ReciprocityTheory_ChartRestriction_DS_datumV_eq_range
import Theorems.hex_9a.hex_a5.Thm_ReciprocityTheory_ChartRestriction_DS_datumV_isKIrrHW
import Theorems.hex_9d.hex_88.Thm_ReciprocityTheory_ChartRestriction_DS_datumV_kStable
import Theorems.hex_1d.hex_d7.Thm_ReciprocityTheory_ChartRestriction_DS_isDerivedOn_smE
import Theorems.hex_05.hex_f9.Thm_ReciprocityTheory_ChartRestriction_DS_jSm_injective
import Theorems.hex_e1.hex_62.Thm_ReciprocityTheory_ChartRestriction_DS_pdA_toMK_kg
import Theorems.hex_cd.hex_98.Thm_ReciprocityTheory_ChartRestriction_DS_rightRegular_datumEmbedding
import Theorems.hex_50.hex_85.Thm_ReciprocityTheory_ChartRestriction_DS_rigid_multOne
import Theorems.hex_20.hex_f6.Thm_ReciprocityTheory_ChartRestriction_DS_rreg_isURepOn
import Theorems.hex_fb.hex_82.Thm_ReciprocityTheory_ChartRestriction_DS_uniformisationL2_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open CompactHaarProbability
variable {n : ℕ}
variable {ε : Fin n → Bool} {lam : Fin n → ℝ} {T : S7.KType ε (lowK ε lam)}
  {Ψ : Matrix (Fin n) (Fin n) ℂ → (T.V →L[ℂ] T.V)} {v₀ : T.V}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (hgap : StdGap ε lam) (hP : IsPsiFor ε lam T Ψ) (hv₀ : v₀ ≠ 0) {r : L2 ε}
    (hr : r ∈ Hlam ε Ψ v₀) (horth : ∀ b, ⟪uniformisationL2 ε Ψ v₀ b, r⟫_ℂ = 0) (e p : T.V) :
    fctTheta T r e p = 0 := by
  let eqv : T.V ≃ₗ[ℂ] datumV ε Ψ v₀ :=
    (LinearEquiv.ofInjective (jSm hP v₀) (jSm_injective hP hv₀)).trans
      (LinearEquiv.ofEq _ _ (datumV_eq_range hP v₀).symm)
  have heqv : ∀ p, (((eqv p : datumV ε Ψ v₀) : smD ε (rreg ε)) : L2 ε) = uniformisationL2 ε Ψ v₀ p := fun p => rfl
  have hsymm : ∀ w : datumV ε Ψ v₀, (((w : datumV ε Ψ v₀) : smD ε (rreg ε)) : L2 ε) =
      uniformisationL2 ε Ψ v₀ (eqv.symm w) := fun w => by rw [← heqv, LinearEquiv.apply_symm_apply]
  let j' : datumV ε Ψ v₀ →ₗ[ℂ] L2 ε := (fctThetaLin T r e) ∘ₗ eqv.symm.toLinearMap
  have hj'_apply : ∀ w, j' w = fctTheta T r e (eqv.symm w) := fun w => rfl
  have h0 := rigid_multOne hgap (rreg_isURepOn ε) (isDerivedOn_smE (rreg_isURepOn ε))
    (datumV_isKIrrHW hP hv₀) (datumV_casimir hP v₀) (datumV_kStable hP v₀) j' ?hj ?hrange ?horth
  · have := LinearMap.congr_fun h0 (eqv p)
    rwa [hj'_apply, LinearEquiv.symm_apply_apply, LinearMap.zero_apply] at this
  case hj =>
    intro k hk v w hvw
    have hk' : S7.toMK (pdA_kg k hk) = k := pdA_toMK_kg k hk
    rw [hsymm, hsymm, ← hk', rightRegular_datumEmbedding hP] at hvw
    have hq := uniformisationL2_injective hP hv₀ hvw
    rw [hj'_apply, hj'_apply, hq, fct_theta_equiv, hk']
  case hrange =>
    intro v
    exact fct_theta_mem hgap hP hv₀ hr e _
  case horth =>
    intro v v'
    rw [hsymm, hj'_apply]
    exact inner_eq_zero_symm.mp (fct_theta_orth hP horth e _ _)
end ReciprocityTheory.ChartRestriction.DS
