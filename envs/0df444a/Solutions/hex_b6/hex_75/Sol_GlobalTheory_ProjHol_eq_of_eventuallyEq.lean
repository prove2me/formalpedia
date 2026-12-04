-- Prove2me | solution 1 for GlobalTheory.ProjHol.eq_of_eventuallyEq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T08:09:11.656501+00:00
-- url     : https://prove2.me/submissions/6d83ac11-f221-4028-a888-8e44e19e0b1b

import Mathlib
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_99.hex_36.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HolomorphicHomDetermined
import Definitions.hex_90.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyNhdsNEInChart
import Theorems.hex_62.hex_82.Thm_GlobalTheory_ProjHol_rv_self
import Theorems.hex_43.hex_7b.Thm_GlobalTheory_ProjHol_rv_mul
import Theorems.hex_58.hex_37.Thm_GlobalTheory_ProjHol_inChart_iff
import Theorems.hex_81.hex_67.Thm_GlobalTheory_ProjHol_exists_inChart
import Theorems.hex_d5.hex_1c.Thm_GlobalTheory_ProjHol_eq_of_rv_eq
import Theorems.hex_29.hex_d4.Thm_GlobalTheory_ProjHol_eventually_inChart
import Theorems.hex_37.hex_44.Thm_GlobalTheory_ProjHol_analyticAt_rv
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_5b.hex_0c.Thm_GlobalTheory_ProjSpace_ptEquiv_mk
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.ProjSpace.ptEquiv_mk
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply



set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Filter Topology
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ProjSpace
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ProjHol
variable {N : ℕ}
variable {φ ψ : ℂ → (Sp ℂ ⟶ PSpace ℂ N)}
namespace GlobalTheory.ProjHol
theorem _root_.solution (hφ : IsHolTo (Set.univ : Set ℂ) φ) (hψ : IsHolTo (Set.univ : Set ℂ) ψ) {z : ℂ}
    (hs : φ z ≫ PSpace.str ℂ N = ψ z ≫ PSpace.str ℂ N) (h : ∀ᶠ w in 𝓝[≠] z, φ w = ψ w) : φ z = ψ z := by
  obtain ⟨k, hk⟩ := exists_inChart (φ z)
  obtain ⟨l, hl⟩ := exists_inChart (ψ z)
  have key : ∀ j, rv (ψ z) l k * rv (φ z) k j = rv (ψ z) l j := fun j => by
    have h1 := ((analyticAt_rv hψ hl k).continuousAt.mul (analyticAt_rv hφ hk j).continuousAt).tendsto
    have h2 := (analyticAt_rv hψ hl j).continuousAt.tendsto
    refine tendsto_nhds_unique_of_eventuallyEq (h1.mono_left nhdsWithin_le_nhds)
      (h2.mono_left (nhdsWithin_le_nhds (s := {z}ᶜ))) ?_
    filter_upwards [h, nhdsWithin_le_nhds (eventually_inChart hφ hk), nhdsWithin_le_nhds (eventually_inChart hψ hl)]
      with w e a b
    rw [e] at a
    simp only [Pi.mul_apply, e]
    exact rv_mul b a j
  have h0 : rv (ψ z) l k ≠ 0 := left_ne_zero_of_mul_eq_one ((key l).trans (rv_self hl))
  have hk' : InChart (ψ z) k := (inChart_iff hl k).2 h0
  exact eq_of_rv_eq hs hk hk' fun j => mul_left_cancel₀ h0 ((key j).trans (rv_mul hl hk' j).symm)
end GlobalTheory.ProjHol
