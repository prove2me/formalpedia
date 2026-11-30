-- Prove2me | solution 1 for GlobalTheory.CM.deg_ideal_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T13:25:24.245055+00:00
-- url     : https://prove2.me/submissions/8567f85c-fd6a-4050-a5c9-fc062bc0c157

import Mathlib
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_e1.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_OneMulConjFracOneEqInvDifferent
import Definitions.hex_41.hex_17.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_TwoMulDegDualLineCmIdeal
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_b3.hex_13.Thm_GlobalTheory_PrincipalDatum_act_tmul
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e1.hex_6c.Thm_GlobalTheory_deg_lineHerm
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_d3.hex_08.Thm_ReciprocityTheory_GeometryOfNumbersTheory_HermFam_ds_form_smul_left
import Theorems.hex_e8.hex_42.Thm_ReciprocityTheory_GeometryOfNumbersTheory_arakelovDegree_eq_degreeOfFamily
import Theorems.hex_39.hex_b9.Thm_ReciprocityTheory_GeometryOfNumbersTheory_exists_isFullRankFamily_of_fg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.PrincipalDatum.act_tmul
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero



set_option autoImplicit false
noncomputable section
open NumberField Module ReciprocityTheory.GeometryOfNumbersTheory
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.CM
open NumberField Module
open scoped nonZeroDivisors
namespace GlobalTheory.CM
namespace _root_.GlobalTheory.CM
theorem _root_.solution {K V : Type} [Field K] [NumberField K] [AddCommGroup V]
    [Module K V] [Module (𝓞 K) V]
    [IsScalarTower (𝓞 K) K V] (h : _root_.ReciprocityTheory.GeometryOfNumbersTheory.HermFam K V) (Λ : Submodule (𝓞 K) V) {v : V} (hv : v ≠ 0)
    {m : (K →+* ℂ) → ℝ} (hm : ∀ s, 0 < m s) (hf : ∀ s, (h.form s v v).re = m s)
    {𝔠 : FractionalIdeal (𝓞 K)⁰ K} (h𝔠 : 𝔠 ≠ 0) (hΛ : ∀ z, z ∈ Λ ↔ ∃ t : K, z = t • v ∧ t ∈ 𝔠) :
    _root_.ReciprocityTheory.GeometryOfNumbersTheory.deg h Λ = -Real.log (FractionalIdeal.absNorm 𝔠) / finrank ℚ K - _root_.ReciprocityTheory.GeometryOfNumbersTheory.meanLog K m / 2 := by
  set φ : K →ₗ[𝓞 K] V := (LinearMap.toSpanSingleton K V v).restrictScalars (𝓞 K) with hφ
  have hφapp : ∀ t, φ t = t • v := fun t => rfl
  have hinj : Function.Injective φ := by
    intro a b hab
    simp only [hφapp] at hab
    exact smul_left_injective K hv hab
  have hΛmap : Λ = (𝔠 : Submodule (𝓞 K) K).map φ := by
    ext z
    rw [hΛ, Submodule.mem_map]
    constructor
    · rintro ⟨t, rfl, ht⟩; exact ⟨t, ht, rfl⟩
    · rintro ⟨t, ht, rfl⟩; exact ⟨t, rfl, ht⟩
  have hform : ∀ s, h.form s v v = (m s : ℂ) := by
    intro s
    have hc := h.conj_symm s v v
    apply Complex.ext
    · simp [hf s]
    · simp only [Complex.ofReal_im]
      exact Complex.conj_eq_iff_im.mp hc
  have hcFG : (𝔠 : Submodule (𝓞 K) K).FG := FractionalIdeal.fg_of_isNoetherianRing le_rfl 𝔠
  obtain ⟨r, w, hw⟩ := _root_.ReciprocityTheory.GeometryOfNumbersTheory.exists_isFullRankFamily_of_fg (𝔠 : Submodule (𝓞 K) K) hcFG
  have hw' := hw
  unfold _root_.ReciprocityTheory.GeometryOfNumbersTheory.IsFrame at hw'
  obtain ⟨hwmem, hwli, hwspan⟩ := hw'
  have hrange : Set.range (fun i => φ (w i)) = φ '' Set.range w := Set.range_comp φ w
  have hframe : _root_.ReciprocityTheory.GeometryOfNumbersTheory.IsFrame K Λ (fun i => φ (w i)) := by
    unfold _root_.ReciprocityTheory.GeometryOfNumbersTheory.IsFrame
    refine ⟨fun i => ?_, ?_, ?_⟩
    · rw [hΛmap]; exact Submodule.mem_map_of_mem (hwmem i)
    · exact hwli.map' (LinearMap.toSpanSingleton K V v) (LinearMap.ker_toSpanSingleton K hv)
    · intro z hz
      rw [SetLike.mem_coe, hΛ] at hz
      obtain ⟨t, rfl, ht⟩ := hz
      have ht' : t ∈ Submodule.span K (Set.range w) := hwspan ht
      have hmem := Submodule.mem_map_of_mem (f := LinearMap.toSpanSingleton K V v) ht'
      rw [Submodule.map_span, ← Set.range_comp] at hmem
      exact hmem
  have hΛFG : Λ.FG := hΛmap ▸ hcFG.map φ
  have hrel : (Submodule.span (𝓞 K) (Set.range (fun i => φ (w i)))).toAddSubgroup.relIndex
      Λ.toAddSubgroup = (Submodule.span (𝓞 K) (Set.range w)).toAddSubgroup.relIndex
      (𝔠 : Submodule (𝓞 K) K).toAddSubgroup := by
    rw [hΛmap, hrange, ← Submodule.map_span, Submodule.map_toAddSubgroup,
      Submodule.map_toAddSubgroup]
    exact AddSubgroup.relIndex_map_map_of_injective _ _ hinj
  have hgram : ∀ σ, h.gram σ (fun i => φ (w i)) = (_root_.GlobalTheory.lineHerm m hm).gram σ w := by
    intro σ
    unfold _root_.ReciprocityTheory.GeometryOfNumbersTheory.HermFam.gram
    ext i j
    simp only [Matrix.of_apply, hφapp, _root_.ReciprocityTheory.GeometryOfNumbersTheory.HermFam.ds_form_smul_left, _root_.ReciprocityTheory.GeometryOfNumbersTheory.HermFam.smul_right, hform]
    unfold _root_.GlobalTheory.lineHerm
    simp only
    ring
  calc _root_.ReciprocityTheory.GeometryOfNumbersTheory.deg h Λ = _root_.ReciprocityTheory.GeometryOfNumbersTheory.degreeOfFamily h Λ (fun i => φ (w i)) := _root_.ReciprocityTheory.GeometryOfNumbersTheory.arakelovDegree_eq_degreeOfFamily h hΛFG hframe
    _ = _root_.ReciprocityTheory.GeometryOfNumbersTheory.degreeOfFamily (_root_.GlobalTheory.lineHerm m hm) (𝔠 : Submodule (𝓞 K) K) w := by
      unfold _root_.ReciprocityTheory.GeometryOfNumbersTheory.degreeOfFamily
      rw [hrel]
      simp_rw [hgram]
    _ = _root_.ReciprocityTheory.GeometryOfNumbersTheory.deg (_root_.GlobalTheory.lineHerm m hm) (𝔠 : Submodule (𝓞 K) K) :=
      (_root_.ReciprocityTheory.GeometryOfNumbersTheory.arakelovDegree_eq_degreeOfFamily _ hcFG hw).symm
    _ = _ := _root_.GlobalTheory.deg_lineHerm m hm h𝔠
end _root_.GlobalTheory.CM
end GlobalTheory.CM
