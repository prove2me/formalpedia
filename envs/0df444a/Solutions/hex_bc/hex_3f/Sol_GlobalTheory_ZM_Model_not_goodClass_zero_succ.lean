-- Prove2me | solution 1 for GlobalTheory.ZM.Model.not_goodClass_zero_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:38:13.543634+00:00
-- url     : https://prove2.me/submissions/ec8d5ee6-1d33-448e-9bc5-1a2c70295b67

import Mathlib
import Definitions.hex_d1.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_GoodClass
import Definitions.hex_71.hex_89.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_EndDeterminedOnTorsion
import Definitions.hex_9d.hex_0d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_LinCombTrivG
import Definitions.hex_10.hex_4f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBPull
import Definitions.hex_30.hex_bb.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsFormOfEqRatioPowMul
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_01.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HasThetaConstantsIffOfThetaLevelPullback
import Definitions.hex_71.hex_b6.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_NotGoodClassZeroSucc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ZM GlobalTheory.ZM.Model
open Out.Inh
variable {o : Type} [CommRing o] {S S' : Scheme.{0}} {k : ℕ}
namespace GlobalTheory.ZM.Model
theorem _root_.solution {N : ℕ} {J : Type} {b : TBase o (N ^ 2)} {em : o →+* ℂ}
    {C : TObj 0 (N ^ 2) J b (spMap em) → Prop} {Mat κ} {w w' : J} {d : ℕ}
    (hne : ∀ (t : TObj 0 (N ^ 2) J b (spMap em)) v, t.HasTh (𝟙 _) v → v 0 ≠ 0) (t) (ht : C t) :
    ¬ GoodClass em C Mat κ w w' (d + 1) := by
  intro h
  haveI : Subsingleton (Ix 0 (N ^ 2)) := ⟨fun _ _ => funext fun i => Fin.elim0 i⟩
  obtain ⟨r, B, θ, h1, h2⟩ := h.fam
  obtain ⟨i, z, hz, hv⟩ := h2 t ht
  have hc := ((h1 i).2.2.2 z hz).2
  have he : {z' ∈ B i | ∃ c : ℂ, θ i z' = c • θ i z} = B i := by
    refine Set.Subset.antisymm (fun _ h => h.1) fun y hy => ⟨hy, θ i y 0 / θ i z 0, funext fun a => ?_⟩
    rw [Subsingleton.elim a 0, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ (hne t _ hv)]
  rw [he] at hc
  have h0 := hc.measure_zero (MeasureTheory.volume : MeasureTheory.Measure (Fin (d + 1) → ℂ))
  exact ((h1 i).1.measure_pos MeasureTheory.volume ⟨z, hz⟩).ne' h0
end GlobalTheory.ZM.Model
