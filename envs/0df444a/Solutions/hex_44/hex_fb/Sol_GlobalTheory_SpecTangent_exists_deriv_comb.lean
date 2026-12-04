-- Prove2me | solution 1 for GlobalTheory.SpecTangent.exists_deriv_comb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:52:37.433729+00:00
-- url     : https://prove2.me/submissions/26e65323-274c-4017-b1f5-b4736ed4e5a7

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_86.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_EigLatBasis
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_97.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ArcDictExpZeroSection
import Definitions.hex_00.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFShiftZeroIff
import Definitions.hex_7a.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsFormalConvergence
import Definitions.hex_70.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_SvalEqSumOfHasVal
import Definitions.hex_3b.hex_54.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CoordsDetermineFamily
import Definitions.hex_2a.hex_88.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsEvLePreimage
import Definitions.hex_eb.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_SecScalOfIsPullSec
import Definitions.hex_e6.hex_62.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GermMemConvLaurent
import Definitions.hex_a6.hex_93.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_NonemptyProjCoordsConvergentCoefficientsStatement
import Definitions.hex_a3.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueLiftCoordsLocalSubringStatement
import Definitions.hex_e8.hex_48.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TangentConstantDirectionSpecialisesDeriv
import Theorems.hex_08.hex_7a.Thm_GlobalTheory_ArcPts_exists_formal_convergence
import Theorems.hex_62.hex_b0.Thm_GlobalTheory_Conv_coe_expandConv
import Theorems.hex_8f.hex_6f.Thm_GlobalTheory_Conv_coe_expandConvLaurent
import Theorems.hex_23.hex_c0.Thm_GlobalTheory_Conv_evLoc_algebraMap
import Theorems.hex_ed.hex_33.Thm_GlobalTheory_Conv_ev_congr
import Theorems.hex_0f.hex_09.Thm_GlobalTheory_Conv_expandConv_u
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Conv.coe_expandConv
attribute [local simp] GlobalTheory.Conv.coe_expandConvLaurent
attribute [local simp] GlobalTheory.Conv.evLoc_algebraMap
attribute [local simp] GlobalTheory.Conv.expandConv_u
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArcPts
open scoped CategoryTheory.Obj LaurentSeries PowerSeries
open GlobalTheory GlobalTheory.SpecTangent
open TrivSqZeroExt
open ReciprocityTheory.ChartRestriction.G.Chart (dualMapR)
namespace GlobalTheory.SpecTangent
theorem _root_.solution {O : Type} [CommRing O] [StarRing O] (A : AnArc O) : ∃ T₀ : ℝ, ∀ (T T₁ : ℝ) (hT : T ≤ T₁),
    T₀ ≤ T₁ → ∀ (j : ℕ) [NeZero j] (f : A.V → Conv.halfRing T), IsComb A j (Conv.halfRing T) (fun v => f v) →
    ∀ z₀ : A.V, ∃ (n : ℕ) (r : Fin n → ℂ⸨X⸩) (α : Fin n → A.X) (th : Fin n → (Fin A.gB → ℂ) → ℂ)
      (F : Fin n → ℂ⸨X⸩) (d : Conv.halfRing T₁), (∀ i, th i ∈ A.Theta j (α i)) ∧
      (∀ v, (f v : ℂ⸨X⸩) = ∑ i, r i * A.FSum j (α i) (th i) v) ∧ (∀ i, IsDFSum A j (α i) (th i) z₀ (F i)) ∧
      (d : ℂ⸨X⸩) = ∑ i, r i * F i ∧ ∀ w (hw : T₁ < w.im),
        Differentiable ℂ (fun v => Conv.ev T w (hT.trans_lt hw) (f v)) ∧
        Conv.ev T₁ w hw d = fderiv ℂ (fun v => Conv.ev T w (hT.trans_lt hw) (f v)) 0 z₀ := by
  obtain ⟨T₀, h₀⟩ := exists_formal_convergence O A
  refine ⟨T₀, fun T T₁ hT hT₀ j _ f hf z₀ => ?_⟩
  obtain ⟨n, r, α, th, h1, h2⟩ := hf
  obtain ⟨hS, hD⟩ := h₀ T₁ hT₀ j
  choose hm hv using fun i => (hS (α i) (th i) (h1 i).2).1
  choose F hF hFv using fun i => (hS (α i) (th i) (h1 i).2).2 z₀
  let r₁ : Fin n → Conv.halfRing T₁ := fun i => ⟨r i, Conv.halfRing_mono hT (h1 i).1⟩
  refine ⟨n, r, α, th, fun i => F i, ∑ i, r₁ i * F i, fun i => (h1 i).2, h2, hF,
    AddSubmonoidClass.coe_finset_sum _ _, fun w hw => ?_⟩
  have hd : ∀ i, Differentiable ℂ (A.Sum j (α i) (th i) w) := fun i => by
    have := hD (fun v => ⟨_, hm i v⟩) ⟨1, fun _ => 1, fun _ => α i, fun _ => th i,
      fun _ => ⟨one_mem _, (h1 i).2⟩, fun v => by simp⟩ w hw
    simpa only [hv] using this
  have key : (fun v => Conv.ev T w (hT.trans_lt hw) (f v)) =
      fun v => ∑ i, Conv.ev T₁ w hw (r₁ i) * A.Sum j (α i) (th i) w v := by
    funext v
    rw [Conv.ev_congr (hT.trans_lt hw) hw (s' := ∑ i, r₁ i * ⟨_, hm i v⟩)
      (by rw [AddSubmonoidClass.coe_finset_sum]; exact h2 v), map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_mul, hv]
  rw [key]
  refine ⟨Differentiable.fun_sum fun i _ => (hd i).const_mul _, ?_⟩
  rw [fderiv_fun_sum fun i _ => ((hd i).const_mul _) 0, map_sum, ContinuousLinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, hFv, fderiv_const_mul (hd i 0)]
  rfl
end GlobalTheory.SpecTangent
