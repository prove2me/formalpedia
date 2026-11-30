-- Prove2me | solution 1 for GlobalTheory.ArcQ.Isolate.pairE_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:58:01.725106+00:00
-- url     : https://prove2.me/submissions/4ef5573f-2c74-4716-8124-1512b58ac694

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_e4.hex_0d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_Rationality_BetaPf
import Definitions.hex_bc.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IntEqOfWeightedSumEqWithSmallErrors
import Theorems.hex_d8.hex_3c.Thm_GlobalTheory_ArcQ_Isolate_trace_pairE
import Theorems.hex_7d.hex_54.Thm_GlobalTheory_ArcQ_Isolate_exists_mul_eq_int
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open scoped LaurentSeries
open GlobalTheory GlobalTheory.ArcQ GlobalTheory.ArcQ.Isolate
variable {E : Type} [Field E] [NumberField E]
variable {X : Type} [AddCommGroup X] [Module (𝓞 E) X] (ξ : Module.Dual ℤ X)
namespace GlobalTheory.ArcQ.Isolate
theorem _root_.solution [Module.Finite ℤ X] [Module.Free ℤ X] (hξ : ξ ≠ 0) (h1 : Module.finrank (𝓞 E) X = 1)
    (x : X) (hx : x ≠ 0) : GlobalTheory.ArcQ.pairE (E := E) ξ x ≠ 0 := by
  intro h0
  apply hξ
  have hz : ∀ a : 𝓞 E, ξ (a • x) = 0 := by
    intro a
    have := trace_pairE ξ x a
    rw [h0, zero_mul, map_zero] at this
    exact_mod_cast this.symm
  haveI : Module.Finite (𝓞 E) X := Module.Finite.of_restrictScalars_finite ℤ (𝓞 E) X
  ext y
  have hli : ¬ LinearIndependent (𝓞 E) ![x, y] := by
    intro h
    have := h.fintype_card_le_finrank
    simp [h1] at this
  rw [LinearIndependent.pair_iff] at hli
  push Not at hli
  obtain ⟨a, b, hab, hne⟩ := hli
  have hb : b ≠ 0 := by
    intro hb
    have ha : a ≠ 0 := fun ha => hne ha hb
    obtain ⟨c, n, hn, hc⟩ := exists_mul_eq_int a ha
    rw [hb, zero_smul, add_zero] at hab
    have : n • x = 0 := by rw [← Int.cast_smul_eq_zsmul (𝓞 E), ← hc, mul_smul, hab, smul_zero]
    exact hx ((smul_eq_zero.mp this).resolve_left hn)
  obtain ⟨c, n, hn, hc⟩ := exists_mul_eq_int b hb
  have : (c * a) • x + n • y = 0 := by
    rw [← Int.cast_smul_eq_zsmul (𝓞 E), ← hc, mul_smul, mul_smul, ← smul_add, hab, smul_zero]
  have h2 := congrArg ξ this
  rw [map_add, hz, map_zsmul, map_zero, zero_add, smul_eq_mul] at h2
  simpa [hn] using h2
end GlobalTheory.ArcQ.Isolate
