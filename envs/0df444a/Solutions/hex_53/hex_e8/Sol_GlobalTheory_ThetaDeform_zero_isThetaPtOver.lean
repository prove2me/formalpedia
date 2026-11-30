-- Prove2me | solution 1 for GlobalTheory.ThetaDeform.zero_isThetaPtOver
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T05:44:16.658847+00:00
-- url     : https://prove2.me/submissions/7f834ca6-54d3-422d-a0d7-0836c8d88155

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_e4.hex_05.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_Theta1
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_39.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqOfLbIso
import Definitions.hex_ba.hex_dc.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_LogHermFormOfUnitDiscriminant
import Definitions.hex_20.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_AppLESurjective
import Definitions.hex_c8.hex_e0.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_ConstantThetaDeformationZero
import Theorems.hex_00.hex_95.Thm_GlobalTheory_ThetaDeform_pullGen_one
import Theorems.hex_38.hex_b1.Thm_GlobalTheory_ThetaDeform_mulGen_one
import Theorems.hex_c7.hex_cd.Thm_GlobalTheory_ThetaDeform_invGen_one
import Theorems.hex_43.hex_f6.Thm_GlobalTheory_ThetaDeform_corr_one
import Theorems.hex_63.hex_70.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_one
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open Out Out.Inh Out.InhVV
open ThetaDeform
namespace GlobalTheory
namespace ThetaDeform
theorem _root_.solution (S : Scheme.{0}) (q : ℕ) (T : Over S) {I : Type}
    (x : I → (T ⟶ (zeroPolAV S).A)) : IsThetaPtOver (zeroPolAV S) q x (fun _ => 1) := by
  refine ⟨oneSec S 1 T, oneSec S _ T, ⟨fun _ => 1⟩, one1 S T 1 _, fun _ => theta1 S T _, fun _ => oneSec S _ T,
    fun _ => 1, 1, ?_, ?_, ?_, ?_, fun i => ⟨toUnit_unique _ _, ?_, ⟨fun _ => 1⟩, ?_, ?_⟩, fun i => ?_, fun i => ?_,
    fun _ => (_root_.one_mul _).symm⟩
  · intro s
    have hU : ∀ j, (LPow (zeroPolAV S).A (zeroPolAV S).L 1 T).U j = ⊤ := fun j =>
      top_unique fun _ _ => Set.mem_iInter.2 fun _ => trivial
    have h₀ : IsIso (fst T (𝟙_ (Over S))) := by
      rw [← rightUnitor_hom]
      infer_instance
    have : IsIso (fst T (zeroPolAV S).A).left := inferInstanceAs (IsIso ((Over.forget S).map (fst T (𝟙_ (Over S)))))
    obtain ⟨r, hr⟩ := surj_appLE (fst T (zeroPolAV S).A).left _ (hU fun _ => PUnit.unit) le_top
      (s.f fun _ => PUnit.unit)
    exact ⟨r, fun j => hr.symm.trans (_root_.mul_one _).symm⟩
  · intro i j
    erw [linComb_triv_g, _root_.one_mul]; repeat erw [map_one]
  · intro i j
    erw [linComb_triv_g, _root_.one_mul]; dsimp only [one1]; repeat erw [map_one]
  · intro j
    simp only [oneSec, Units.val_one]
    (repeat erw [map_one]); (try erw [_root_.one_mul])
  · refine corr_one _ (fun j => ?_) fun _ => rfl
    dsimp only [powGen]
    apply Finset.prod_eq_one
    intro a _
    exact (congrArg (res _) (pullGen_one _ (t := (theta1 S T _).φ) (fun _ => rfl) _ _)).trans (map_one _)
  · intro i j
    erw [linComb_triv_g, _root_.one_mul]; repeat erw [map_one]
  · exact corr_one _ (mulGen_one _ (mulGen_one _ (pullGen_one _ (fun _ => rfl) _) fun _ => rfl)
      (mulGen_one _ (pullGen_one _ (fun _ => rfl) _) (invGen_one _ (pullGen_one _ (fun _ => rfl) _)))) fun _ => rfl
  · intro j
    simp only [oneSec]
    (repeat erw [map_one]); (try erw [_root_.one_mul])
  · intro j
    simp only [oneSec, one1, Units.val_one]
    (repeat erw [map_one]); (try erw [_root_.one_mul])
    rfl
end ThetaDeform
end GlobalTheory
