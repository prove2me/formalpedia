-- Prove2me | solution 1 for GlobalTheory.LevelRatio.exists_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T08:16:51.604859+00:00
-- url     : https://prove2.me/submissions/bf3e2628-2ae2-4ae6-9a81-3edc82e77d24

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_c4.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IdealPart
import Definitions.hex_63.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RelationsAreFunctions
import Definitions.hex_4f.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FormalThetaSumShiftPeriodDiv
import Definitions.hex_f5.hex_62.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_MemThetaShiftZero
import Definitions.hex_9e.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPtsEquiv
import Definitions.hex_2c.hex_43.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_SecValTranslate
import Definitions.hex_63.hex_19.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_SecValMulGenVal
import Definitions.hex_ac.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_SecValEqMulSvalSig
import Definitions.hex_91.hex_37.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LevelPointsOfArcEqPeriodDivLevel
import Theorems.hex_3e.hex_ba.Thm_GlobalTheory_LevelRatio_map_single_one
import Theorems.hex_78.hex_c7.Thm_GlobalTheory_ArcPts_secVal_eq_mul_sval_sig
import Theorems.hex_91.hex_41.Thm_GlobalTheory_ArcThetaSpaces_sections_theta
import Theorems.hex_63.hex_95.Thm_GlobalTheory_ConstFamValues_main
import Theorems.hex_e3.hex_ae.Thm_GlobalTheory_ConstFam_IsIntegralForm_resF_eq
import Theorems.hex_a5.hex_cb.Thm_GlobalTheory_ConstFam_exists_expandsAt
import Theorems.hex_86.hex_06.Thm_GlobalTheory_ConstTerm_main
import Theorems.hex_52.hex_bf.Thm_GlobalTheory_ExtDiv_main
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_75.hex_0d.Thm_GlobalTheory_FormalValue_top_le_secChart
import Theorems.hex_0b.hex_eb.Thm_GlobalTheory_FormalValue_valR_spMap
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_40.hex_39.Thm_GlobalTheory_HolHom_valR_spMap
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_IrreducibleGeneralizations_main
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_0a.hex_09.Thm_GlobalTheory_NilpotentLift_main
import Theorems.hex_d1.hex_e7.Thm_GlobalTheory_ThickDiv_main
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArcPts
open scoped CategoryTheory.Obj LaurentSeries PowerSeries
open GlobalTheory GlobalTheory.LevelRatio
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR GlobalTheory.ConstFam GlobalTheory.ThetaTranslate
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} [StarRing (𝓞 E)] {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β}
  [Algebra (FractionRing ℂ) ℂ] [IsScalarTower ℂ (FractionRing ℂ) ℂ] {b : O →+* ℂ} {a : ArcIn D l β ℂ b}
  {χ : Sp ℂ⟦X⟧ ⟶ Y.X} {W : ArcWit Y a (Ideal.span {PowerSeries.X}) (PowerSeries.C (R := ℂ)) PowerSeries.X χ}
  {Λ : GtAn a} {Ξ : ConstPts W Λ} {Φ : GenPts Λ.A W.t gen}
namespace GlobalTheory.LevelRatio
theorem _root_.solution (hL : Laws) (hL2 : Laws2) (hW : WitData a W.P.D W.P.oD W.φ W.he W.w W.e) (hΦ : Ξ.IsGen Φ)
    {F : Type} [Field F] [Algebra (FractionRing ℂ⟦X⟧) F] {i : ℂ⸨X⸩ →+* F}
    (hi : i.comp (algebraMap ℂ⟦X⟧ ℂ⸨X⸩) = toF (R := ℂ⟦X⟧) F) {k : ℕ} [NeZero k] (hk : 1 ≤ k) (α : Λ.A.X)
    (s₀ : a.D₀.SecB k (Λ.ε α)) : ∃ (σ : H0 W.P.U.LG.L k) (f : ∀ x, SecBMod W.P.D.toPre k x) (e : F),
      (∀ n, W.P.U.toUnifPre.ExpandsAt n k σ f) ∧
      (∀ x, famComp W.P.D.toPre F k x (constFam hW F hL.globalFns hk (Λ.ε α) s₀) =
        e • resF W.P.D.toPre F k x (f x)) ∧
      ∀ (q : Over.mk gen ⟶ W.t.G) (jL : W.P.U.LG.L.ι) (j : W.t.PP.L.ι), HEq jL j → W.P.U.LG.L.U jL = W.t.PP.L.U j →
        ⊤ ≤ q.left ⁻¹ᵁ W.t.PP.L.U j →
        e * FormalValue.secVal (S := F) W.P.U.toUnifPre σ (spMap i ≫ q.left) jL =
          i (ArcPts.sval (Φ.sig k α (Λ.fn k α s₀)) (fib q) j) := by
  obtain ⟨m, hm⟩ := exists_expandsAt hW hL.globalFns hk W.P.U (Λ.ε α) s₀
  obtain ⟨f, σ, hf, hσ⟩ := hm m le_rfl
  have hX : toF (R := ℂ⟦X⟧) F (PowerSeries.X ^ m) ≠ 0 := by
    rw [map_pow]; exact pow_ne_zero _ (toF_X_ne_zero (k := ℂ) F)
  refine ⟨σ, f, (toF (R := ℂ⟦X⟧) F (PowerSeries.X ^ m))⁻¹, hσ, fun x => ?_, fun q jL j h₁ h₂ h₃ => ?_⟩
  · rw [hf.resF_eq F hL.globalFns hk x, smul_smul, inv_mul_cancel₀ hX, one_smul]
  · have hth := ((ArcThetaSpaces.sections_theta hL hL2 E H D l c O β b a Λ).1 k α hk).1 s₀
    have h₄ := ArcPts.secVal_eq_mul_sval_sig hL hL2 E H D l Xo c O β Y b a χ W Λ Ξ Φ k α _ _ σ hΦ hth
      (ConstFamValues.main hL hL2 E H D l Xo c O β Y b a χ W Λ Ξ hW k α s₀ m f σ hf hσ) q jL j h₁ h₃
    have h₅ : FormalValue.secVal (S := F) W.P.U.toUnifPre σ (spMap i ≫ q.left) jL =
        i (FormalValue.secVal (S := ℂ⸨X⸩) W.P.U.toUnifPre σ q.left jL) :=
      FormalValue.valR_spMap i _ _ (FormalValue.top_le_secChart (h₂ ▸ h₃)) _
    rw [h₅, h₄, map_mul, map_single_one hi, zpow_natCast, ← map_pow, inv_mul_cancel_left₀ hX]
end GlobalTheory.LevelRatio
