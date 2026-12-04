-- Prove2me | solution 1 for GlobalTheory.TranslateShift.fn_translate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T06:00:31.445837+00:00
-- url     : https://prove2.me/submissions/866fc968-c641-4c2c-a95b-72e2fb622564

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_97.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ArcDictExpZeroSection
import Definitions.hex_ed.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ToFSurjectiveFractionRing
import Definitions.hex_4f.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FormalThetaSumShiftPeriodDiv
import Definitions.hex_4a.hex_92.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_SectionsEquivAnArcTheta
import Definitions.hex_2c.hex_43.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_SecValTranslate
import Theorems.hex_fe.hex_5c.Thm_GlobalTheory_TranslateShift_secVal_translate
import Theorems.hex_1f.hex_c2.Thm_GlobalTheory_AnArc_H_def
import Theorems.hex_00.hex_6e.Thm_GlobalTheory_CubeValues_ex_zero
import Theorems.hex_79.hex_74.Thm_GlobalTheory_FrameValue_genVal_ne_zero
import Theorems.hex_75.hex_c8.Thm_P2M_GlobalTheory_AnArc_shift_apply__29043617d48c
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArcPts
open scoped CategoryTheory.Obj LaurentSeries PowerSeries
noncomputable section
open GlobalTheory GlobalTheory.TranslateShift
open CubeValues SymmetricSemicharacter EigenNorm FrameValue TwistedTheta ConstFam Out DVR
variable [Algebra (FractionRing ℂ) ℂ] [IsScalarTower ℂ (FractionRing ℂ) ℂ]
variable (D : DegPre ℂ)
variable {D} {g : ℕ} {u : HolUnif D.P.A D.P.L g}
variable {Hm : Matrix (Fin g) (Fin g) ℂ} {χ : u.Λ → ℂ}
omit [Algebra (FractionRing ℂ) ℂ] [IsScalarTower ℂ (FractionRing ℂ) ℂ]
namespace GlobalTheory.TranslateShift
theorem _root_.solution : Out.Laws → Out.Laws2 → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) [StarRing (𝓞 E)] (D : Datum H) (l : Level H) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) [Algebra (FractionRing ℂ) ℂ] [IsScalarTower ℂ (FractionRing ℂ) ℂ] (b : O →+* ℂ) (a : ArcIn D l β ℂ b) (Λ : GtAn a) (k : ℕ) [NeZero k] (la : Λ.A.La) (q : Out.QkPt a.D₀ ℂ k) (v : LB.Gen (LB.LinComb a.D₀.P.L (Out.DegPre.lineφ a.D₀ ℂ q.g.b) (Out.DegPre.lineε k))), q.y = Λ.ε la.y → q.g = Λ.ex0 ((k : ℂ)⁻¹ • Λ.A.P0 la) → v.IsGen → ∃ κ : ℂ, κ ≠ 0 ∧ ∀ (α : Λ.A.X) (s : a.D₀.SecB k (Λ.ε α)) (t : a.D₀.SecB k (Λ.ε α + q.y)) (t' : a.D₀.SecB k (Λ.ε (α + la.y))), ThetaTranslate.IsPhiTranslate a.D₀ ℂ k q v (Λ.ε α) s t → HEq t t' → Λ.fn k (α + la.y) t' = κ • Λ.A.shift k la α (Λ.fn k α s) := by
  intro hL _ E _ _ _ H _ D l c O _ β _ _ b a Λ k _ la q v hy hg hv
  have hk : (k : ℂ) ≠ 0 := NeZero.ne _
  have hb : (show Sp ℂ ⟶ _ from q.g.b.left) = (Λ.u.ex ((k : ℂ)⁻¹ • (Λ.A.P0 la).2)).left := by
    rw [hg]; exact Λ.ex0_b _
  have hs : ∀ α, genVal Λ.u a.D₀.P.isLB (q.g.s (Λ.ε α)) (show Sp ℂ ⟶ _ from 𝟙 (Sp ℂ))
      ![Λ.A.ct α + (k : ℂ)⁻¹ • (Λ.A.P0 la).2, Λ.A.ct α, (k : ℂ)⁻¹ • (Λ.A.P0 la).2, 0] =
      eTwoPi ((Λ.A.P0 la).1 α / k) := fun α => by
    rw [hg]
    refine (Λ.arcDict_expZero_section _ α).trans (congrArg _ ?_)
    rw [div_eq_inv_mul]
    rfl
  refine ⟨genVal Λ.u a.D₀.P.isLB v (show Sp ℂ ⟶ _ from 𝟙 (Sp ℂ)) ![0, (k : ℂ)⁻¹ • (Λ.A.P0 la).2],
    genVal_ne_zero _ _ fun i => ?_, fun α s t t' hst ht => funext fun z => ?_⟩
  · fin_cases i
    · exact congrArg (fun m => m.left)
        ((MonObj.comp_one _).trans (ex_zero Λ.u).symm : basePt ≫ DegPre.zeroF a.D₀ ℂ = Λ.u.ex 0)
    · exact (Category.id_comp _).trans hb
  · refine (secVal_translate hL.globalFns Λ.ah hb hv (by rw [map_add, hy]) (Λ.ct α) (Λ.ct (α + la.y))
      (l := la.l) ?_ hst ht z).trans ?_
    · rw [← Nat.cast_smul_eq_nsmul ℂ, smul_inv_smul₀ hk, AnArc.degeneratingTori_basePeriodMap_snd, map_add]
      abel
    · rw [hs, Pi.smul_apply, smul_eq_mul, AnArc.shift_apply', GtAn.fn, AnArc.H_def]
      ring
end GlobalTheory.TranslateShift
