-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.casimir_eq_casVal_of_model
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T05:28:01.177314+00:00
-- url     : https://prove2.me/submissions/2f02bfad-f609-467c-880c-a22136f44c1c

import Definitions.hex_c0.hex_bd.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_SchForm
import Definitions.hex_39.hex_ee.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_CFCoreA
import Definitions.hex_cd.hex_aa.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_CFCoreB
import Definitions.hex_57.hex_42.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_CFCore
import Theorems.hex_01.hex_e1.Thm_ReciprocityTheory_ChartRestriction_DS_mem_prodSub
import Theorems.hex_7e.hex_e1.Thm_ReciprocityTheory_ChartRestriction_DS_finiteDimensional_prodSub
import Theorems.hex_d7.hex_2e.Thm_ReciprocityTheory_ChartRestriction_DS_prodSub_kStable
import Theorems.hex_0d.hex_ef.Thm_ReciprocityTheory_ChartRestriction_DS_casimir_mem_genSub
import Theorems.hex_4e.hex_0d.Thm_ReciprocityTheory_ChartRestriction_DS_casimir_comm
import Theorems.hex_66.hex_c0.Thm_ReciprocityTheory_ChartRestriction_DS_casimir_map
import Theorems.hex_ed.hex_63.Thm_ReciprocityTheory_ChartRestriction_DS_isGlRep_prod
import Theorems.hex_09.hex_8f.Thm_ReciprocityTheory_ChartRestriction_DS_isInfUnitary_prod
import Theorems.hex_fd.hex_bf.Thm_ReciprocityTheory_ChartRestriction_DS_kLowSpan_kIrrHW
import Theorems.hex_95.hex_e6.Thm_ReciprocityTheory_ChartRestriction_DS_kLowSpan_le
import Theorems.hex_b9.hex_00.Thm_ReciprocityTheory_ChartRestriction_DS_kLowSpan_line
import Theorems.hex_19.hex_44.Thm_ReciprocityTheory_ChartRestriction_DS_khw_lowK_mem_of_no
import Theorems.hex_92.hex_cd.Thm_ReciprocityTheory_ChartRestriction_DS_khw_map
import Theorems.hex_e5.hex_5c.Thm_ReciprocityTheory_ChartRestriction_DS_layer_map_le
import Theorems.hex_d8.hex_32.Thm_ReciprocityTheory_ChartRestriction_DS_no_of_casimir
import Theorems.hex_b8.hex_f6.Thm_ReciprocityTheory_ChartRestriction_DS_prFst_apply
import Theorems.hex_3e.hex_c4.Thm_ReciprocityTheory_ChartRestriction_DS_prFst_prodE
import Theorems.hex_93.hex_2f.Thm_ReciprocityTheory_ChartRestriction_DS_prSnd_apply
import Theorems.hex_b1.hex_6b.Thm_ReciprocityTheory_ChartRestriction_DS_prSnd_prodE
import Theorems.hex_18.hex_9b.Thm_ReciprocityTheory_ChartRestriction_DS_prod_ext
import Theorems.hex_d8.hex_bb.Thm_ReciprocityTheory_ChartRestriction_DS_self_mem_kLowSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.prFst_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.prSnd_apply



set_option autoImplicit false
noncomputable section
open Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution {ε : Fin n → Bool} {lam : Fin n → ℝ} (hgap : StdGap ε lam)
    {M₁ : Type*} [NormedAddCommGroup M₁] [InnerProductSpace ℂ M₁] {E₁ : Fin n → Fin n → Module.End ℂ M₁}
    (hE₁ : IsGlRep E₁) (hU₁ : IsInfUnitary ε E₁) {V₁ : Submodule ℂ M₁}
    (hV₁ : IsKIrrHW ε E₁ (lowK ε lam) V₁)
    (hNo : ∀ a b : Fin n, a < b → ε a ≠ ε b → ∀ w ∈ layer ε E₁ V₁ 1,
      IsKHWVec ε E₁ (lowK ε lam - root a b) w → w = 0)
    {M₂ : Type*} [NormedAddCommGroup M₂] [InnerProductSpace ℂ M₂] {E₂ : Fin n → Fin n → Module.End ℂ M₂}
    (hE₂ : IsGlRep E₂) (hU₂ : IsInfUnitary ε E₂) {V₂ : Submodule ℂ M₂}
    (hV₂ : IsKIrrHW ε E₂ (lowK ε lam) V₂)
    (hc₂ : ∀ v ∈ V₂, casimir E₂ v = (casVal lam : ℂ) • v) :
    ∀ v ∈ V₁, casimir E₁ v = (casVal lam : ℂ) • v := by
  obtain ⟨hfd₁, hks₁, hirr₁, w₁, hw₁m, hw₁0, hw₁K⟩ := hV₁
  obtain ⟨hfd₂, hks₂, -, w₂, hw₂m, hw₂0, hw₂K⟩ := hV₂

  set y : WithLp 2 (M₁ × M₂) := (WithLp.linearEquiv 2 ℂ (M₁ × M₂)).symm (w₁, w₂) with hydef
  have hy1 : prFst y = w₁ := by simp [hydef, prFst]
  have hy2 : prSnd y = w₂ := by simp [hydef, prSnd]
  have hE := isGlRep_prod hE₁ hE₂
  have hU := isInfUnitary_prod hU₁ hU₂
  have hyK : IsKHWVec ε (prodE E₁ E₂) (lowK ε lam) y := by
    refine ⟨fun a => prod_ext ?_ ?_, fun a b hab hε => prod_ext ?_ ?_⟩
    · rw [prFst_prodE, map_smul, hy1, hw₁K.1 a]
    · rw [prSnd_prodE, map_smul, hy2, hw₂K.1 a]
    · rw [prFst_prodE, hy1, hw₁K.2 a b hab hε, map_zero]
    · rw [prSnd_prodE, hy2, hw₂K.2 a b hab hε, map_zero]
  have hy0 : y ≠ 0 := fun h => hw₁0 (by rw [← hy1, h, map_zero])
  have hSle : kLowSpan ε (prodE E₁ E₂) y ≤ prodSub V₁ V₂ :=
    kLowSpan_le (prodSub_kStable hks₁ hks₂) (mem_prodSub.2 ⟨hy1 ▸ hw₁m, hy2 ▸ hw₂m⟩)
  haveI := finiteDimensional_prodSub hfd₁ hfd₂
  have hfin : FiniteDimensional ℂ (kLowSpan ε (prodE E₁ E₂) y) := Submodule.finiteDimensional_of_le hSle
  have hS := kLowSpan_kIrrHW hE hU hyK hy0 hfin

  have hNoS : ∀ a b : Fin n, a < b → ε a ≠ ε b → ∀ w ∈ layer ε (prodE E₁ E₂) (kLowSpan ε (prodE E₁ E₂) y) 1,
      IsKHWVec ε (prodE E₁ E₂) (lowK ε lam - root a b) w → w = 0 := by
    intro a b hab hne w hw hwK
    have h1 := hNo a b hab hne _
      (layer_map_le prFst (fun a b x => prFst_prodE a b x) (fun x hx => (mem_prodSub.1 (hSle hx)).1) 1 w hw)
      (khw_map prFst (fun a b x => prFst_prodE a b x) hwK)
    have h2 := no_of_casimir hE₂ hU₂ hc₂ hgap a b hab hne _
      (layer_map_le prSnd (fun a b x => prSnd_prodE a b x) (fun x hx => (mem_prodSub.1 (hSle hx)).2) 1 w hw)
      (khw_map prSnd (fun a b x => prSnd_prodE a b x) hwK)
    exact prod_ext (by rw [h1, map_zero]) (by rw [h2, map_zero])
  have hcomm : ∀ a b x, casimir (prodE E₁ E₂) (prodE E₁ E₂ a b x) =
      prodE E₁ E₂ a b (casimir (prodE E₁ E₂) x) :=
    fun a b x => congrArg (fun T : Module.End ℂ (WithLp 2 (M₁ × M₂)) => T x) (casimir_comm hE a b)
  have hcK := khw_map (casimir (prodE E₁ E₂)) hcomm hyK
  have hcS := khw_lowK_mem_of_no hE hU hS hNoS hgap
    (casimir_mem_genSub (prodE E₁ E₂) (self_mem_kLowSpan y)) hcK
  obtain ⟨c, hc⟩ := kLowSpan_line hE hU hyK hy0 hcS hcK.1

  have h2 : casimir E₂ w₂ = c • w₂ := by
    have := casimir_map (E := prodE E₁ E₂) (E' := E₂) prSnd (fun a b x => prSnd_prodE a b x) y
    rw [hc, map_smul, hy2] at this
    exact this.symm
  have hcv : (casVal lam : ℂ) = c := smul_left_injective ℂ hw₂0 ((hc₂ w₂ hw₂m).symm.trans h2)
  have h1 : casimir E₁ w₁ = (casVal lam : ℂ) • w₁ := by
    have := casimir_map (E := prodE E₁ E₂) (E' := E₁) prFst (fun a b x => prFst_prodE a b x) y
    rw [hc, map_smul, hy1, ← hcv] at this
    exact this.symm

  have kerI : ∀ v, v ∈ LinearMap.ker (casimir E₁ - (casVal lam : ℂ) • 1) ↔
      casimir E₁ v = (casVal lam : ℂ) • v := fun v => by
    rw [LinearMap.mem_ker]
    show casimir E₁ v - (casVal lam : ℂ) • v = 0 ↔ _
    exact sub_eq_zero
  have hcomm₁ : ∀ a b x, casimir E₁ (E₁ a b x) = E₁ a b (casimir E₁ x) :=
    fun a b x => congrArg (fun T : Module.End ℂ M₁ => T x) (casimir_comm hE₁ a b)
  have hst : IsKStableSub ε E₁ (V₁ ⊓ LinearMap.ker (casimir E₁ - (casVal lam : ℂ) • 1)) := by
    intro a b hab v hv
    refine ⟨hks₁ a b hab v hv.1, (kerI _).2 ?_⟩
    rw [hcomm₁, (kerI v).1 hv.2, map_smul]
  rcases hirr₁ _ inf_le_left hst with h | h
  · exfalso
    have hw : w₁ ∈ V₁ ⊓ LinearMap.ker (casimir E₁ - (casVal lam : ℂ) • 1) := ⟨hw₁m, (kerI w₁).2 h1⟩
    rw [h] at hw
    exact hw₁0 ((Submodule.mem_bot ℂ).1 hw)
  · intro v hv
    have hv' : v ∈ V₁ ⊓ LinearMap.ker (casimir E₁ - (casVal lam : ℂ) • 1) := by rw [h]; exact hv
    exact (kerI v).1 hv'.2
end ReciprocityTheory.ChartRestriction.DS
