-- Prove2me | solution 1 for GlobalTheory.ConstExpSpan.exists_pow_mul_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T23:02:39.474949+00:00
-- url     : https://prove2.me/submissions/6358d78a-115c-4dd6-a409-25fc72108ae9

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_c4.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IdealPart
import Definitions.hex_70.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsAdicCompleteIdealEps
import Definitions.hex_05.hex_28.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_SecValFeTranslate
import Definitions.hex_d9.hex_06.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPowMulEqSumConstantExpansion
import Theorems.hex_d2.hex_68.Thm_GlobalTheory_ConstExpSpan_exists_rep
import Theorems.hex_bf.hex_00.Thm_GlobalTheory_ConstFam_eq_or_off
import Theorems.hex_a5.hex_cb.Thm_GlobalTheory_ConstFam_exists_expandsAt
import Theorems.hex_89.hex_e6.Thm_GlobalTheory_ConstFam_exists_pow_smul_mem_span
import Theorems.hex_20.hex_44.Thm_GlobalTheory_ConstThetaSections_valR_smul_pullB
import Theorems.hex_75.hex_0d.Thm_GlobalTheory_FormalValue_top_le_secChart
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open GlobalTheory.ConstTan
open GlobalTheory GlobalTheory.ConstExpSpan
open GlobalTheory.ConstFam GlobalTheory.FieldBaseChange
namespace GlobalTheory.ConstExpSpan
theorem _root_.solution : Out.Laws → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) [StarRing (𝓞 E)] (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (Y : Model Xo c β) [Algebra (FractionRing ℂ) ℂ] [IsScalarTower ℂ (FractionRing ℂ) ℂ] (b : O →+* ℂ) (a : ArcIn D l β ℂ b) (χ : Sp ℂ⟦X⟧ ⟶ Y.X) (W : ArcWit Y a (Ideal.span {PowerSeries.X}) (PowerSeries.C (R := ℂ)) PowerSeries.X χ) (j : ℕ) (σ : Out.H0 W.P.U.LG.L j), 1 ≤ j → ∃ (N n : ℕ) (r : Fin n → ℂ⟦X⟧) (s : Fin n → Out.H0 W.P.U.LG.L j), (∀ i, HasConstExp W (s i)) ∧ ∀ (Z : Type) [CommRing Z] [IsLocalRing Z] (κ : ℂ⟦X⟧ →+* Z) (p : Sp Z ⟶ W.t.G.left) (k : W.P.U.LG.L.ι), p ≫ W.t.G.hom = spMap κ → ⊤ ≤ p ⁻¹ᵁ W.P.U.LG.L.U k → κ PowerSeries.X ^ N * FormalValue.secVal W.P.U.toUnifPre σ p k = ∑ i, κ (r i) * FormalValue.secVal W.P.U.toUnifPre (s i) p k := by
  intro hL E _ _ _ H _ D l Xo c O _ β Y _ _ b a χ W j σ hj
  have hW : WitData a W.P.D W.P.oD W.φ W.he W.w W.e :=
    ⟨W.spec.1, W.spec.2.1, W.spec.2.2.1, W.spec.2.2.2.1, W.spec.2.2.2.2.1,
      fun F _ _ _ _ uF h₁ h₂ => (W.spec.2.2.2.2.2 F uF h₁ h₂).1⟩
  obtain ⟨C, rep, hrep⟩ := exists_rep a.D₀.X j
  let bas := fun x => Module.Basis.ofVectorSpace ℂ (SecBMod a.D₀ j (rep x))
  have ex := fun i : Σ x, Module.Basis.ofVectorSpaceIndex ℂ (SecBMod a.D₀ j (rep x)) =>
    exists_expandsAt hW hL.globalFns hj W.P.U (rep i.1) (bas i.1 i.2)
  choose m hm using ex
  choose f s hf hE using fun i => hm i (m i) le_rfl
  obtain ⟨N, hN⟩ := exists_pow_smul_mem_span hW hL.globalFns hj W.P.U rep hrep bas m f s hf hE σ
  obtain ⟨n, r, t, ht⟩ := Submodule.mem_span_set'.1 hN
  refine ⟨N, n, r, fun i => (t i).1, fun i => ?_, fun Z _ _ κ p k hp hk => ?_⟩
  · obtain ⟨q, hq⟩ := (t i).2
    refine (congrArg (HasConstExp W) hq).mp ⟨f q, hE q, fun x => ?_⟩
    rcases eq_or_off W.e j (rep q.1) (W.e x) with ⟨mu, h⟩ | h
    · obtain rfl := W.e.injective h
      refine ⟨feTranslate a.D₀ j mu _ (bas q.1 q.2), PowerSeries.X ^ ((m q : ℤ) + expo a j (rep q.1) mu).toNat,
        fun Z _ _ p κ jf j₀ hp hi => ?_⟩
      rw [((hf q).1 mu).2]
      exact ConstThetaSections.valR_smul_pullB hW j _ _ _ Z p κ jf j₀ hp hi
    · refine ⟨(0 : SecBMod a.D₀ j x), 0, fun Z _ _ p κ jf j₀ hp hi => ?_⟩
      rw [(hf q).2 _ h, ← zero_smul ℂ⟦X⟧ (pullB hW j x 0)]
      exact ConstThetaSections.valR_smul_pullB hW j _ _ _ Z p κ jf j₀ hp hi
  · let v := valLin W.t.G.hom
      (LB.LinComb W.P.U.LG.L (K := Fin 1) (fun _ => 𝟙 W.t.G.left) (fun _ => (j : ℤ))) κ p hp (fun _ => k)
      (FormalValue.top_le_secChart hk)
    refine (congrArg (· * _) (map_pow κ _ N).symm).trans ((v.map_smulₛₗ _ σ).symm.trans
      ((congrArg v ht.symm).trans ((map_sum v _ _).trans (Finset.sum_congr rfl fun i _ => v.map_smulₛₗ _ _))))
end GlobalTheory.ConstExpSpan
