-- Prove2me | solution 1 for LevelTowerAlt.exists_compl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T10:45:50.521129+00:00
-- url     : https://prove2.me/submissions/286b2be8-26f1-4806-8586-d92003f13afd

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_f5.hex_6f.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_EmbEquivSymmApply
import Definitions.hex_3e.hex_1d.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_CommGroupMulMulEqMulInvMulMulMul
import Definitions.hex_3f.hex_d8.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsRestRest
import Definitions.hex_d2.hex_98.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_IsotropicQuotientLattice
import Theorems.hex_df.hex_36.Thm_LevelTowerAlt_eq_zero_of_re
import Theorems.hex_6c.hex_20.Thm_LevelTowerAlt_ip_sum_left


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.Regular
noncomputable section
open LevelTowerAlt
open scoped ComplexConjugate
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {g : ℕ} {Λ : Type} [AddCommGroup Λ] [Module (𝓞 E) Λ]
  (R : RiemLat E g Λ)
namespace LevelTowerAlt
theorem _root_.solution (W : Submodule ℂ (Fin g → ℂ)) :
    ∃ (g' : ℕ) (q : (Fin g → ℂ) →ₗ[ℂ] (Fin g' → ℂ)) (j : (Fin g' → ℂ) →ₗ[ℂ] (Fin g → ℂ)),
      (∀ z, q (j z) = z) ∧ LinearMap.ker q = W ∧ (∀ w ∈ W, ∀ z, R.ip w (j z) = 0) ∧ g' + Module.finrank ℂ W = g := by
  let b := Module.finBasis ℂ W
  let L : (Fin g → ℂ) →ₗ[ℂ] (Fin (Module.finrank ℂ W) → ℂ) := LinearMap.pi fun a => ipR R (b a)
  have hL : ∀ w ∈ W, ∀ x ∈ LinearMap.ker L, R.ip w x = 0 := fun w hw x hx => by
    have h1 := congrArg Subtype.val (b.sum_repr ⟨w, hw⟩)
    rw [Submodule.coe_sum] at h1
    have h2 : ∑ a, b.repr ⟨w, hw⟩ a • (b a : Fin g → ℂ) = w := h1
    rw [← h2, ip_sum_left]
    refine Finset.sum_eq_zero fun a _ => ?_
    have h3 : R.ip (b a) x = 0 := congrFun (LinearMap.mem_ker.1 hx) a
    rw [ip_smul_left, h3, mul_zero]
  have hd : Disjoint (LinearMap.ker L) W := Submodule.disjoint_def.2 fun x hx hw =>
    eq_zero_of_re R (by rw [hL x hw x hx, Complex.zero_re])
  have hc : IsCompl (LinearMap.ker L) W := ⟨hd, codisjoint_iff.2 (Submodule.eq_top_of_disjoint _ _ (by
    have h1 := L.finrank_range_add_finrank_ker
    have h2 := (LinearMap.range L).finrank_le
    rw [Module.finrank_fin_fun] at h2
    omega) hd)⟩
  let ψ := (Module.finBasis ℂ (LinearMap.ker L)).equivFun
  refine ⟨_, ψ.toLinearMap ∘ₗ (LinearMap.ker L).projectionOnto W hc, (LinearMap.ker L).subtype ∘ₗ ψ.symm.toLinearMap,
    fun z => ?_, ?_, fun w hw z => hL w hw _ (ψ.symm z).2, ?_⟩
  · show ψ ((LinearMap.ker L).projectionOnto W hc (ψ.symm z)) = z
    rw [Submodule.projectionOnto_apply_left, ψ.apply_symm_apply]
  · rw [LinearEquiv.ker_comp, Submodule.ker_projectionOnto]
  · rw [Submodule.finrank_add_eq_of_isCompl hc, Module.finrank_fin_fun]
end LevelTowerAlt
