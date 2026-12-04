-- Prove2me | solution 1 for GlobalTheory.LevelRatio.sval_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T05:29:29.224345+00:00
-- url     : https://prove2.me/submissions/569b87a1-551b-4411-a372-e0b002399ee0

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
import Theorems.hex_ef.hex_50.Thm_GlobalTheory_LevelRatio_eq_FSumShift
import Theorems.hex_f8.hex_e2.Thm_GlobalTheory_AnArc_FSumShift_eq
import Theorems.hex_32.hex_f7.Thm_GlobalTheory_AnArc_FSum_smul
import Theorems.hex_35.hex_4a.Thm_GlobalTheory_AnArc_shift_mem_Theta
import Theorems.hex_05.hex_23.Thm_GlobalTheory_ThetaTranslate_IsPhiTranslate_lin
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
theorem _root_.solution {k : ℕ} [NeZero k] {la : Λ.A.La} (hd : ∀ α, (k : ℤ) ∣ Λ.A.be la.y α) {α : Λ.A.X}
    {th : (Fin Λ.A.gB → ℂ) → ℂ} (hth : th ∈ Λ.A.Theta k α) (κ : ℂ) (z : Λ.A.V) {j : W.t.PP.L.ι}
    (hj : ⊤ ≤ (Φ.x z).left ⁻¹ᵁ W.t.PP.L.U j) {S : ℂ⸨X⸩} (hS : IsFShift Λ.A k α th la z S) :
    HahnSeries.single (Λ.A.be la.y α / k) 1 * ArcPts.sval (Φ.sig k (α + la.y) (κ • Λ.A.shift k la α th)) (fib (Φ.x z)) j *
        HahnSeries.single 0 (Complex.exp (Λ.A.lin la z)) = HahnSeries.single 0 κ * Φ.τ z j ^ k * S := by
  have h₁ := Φ.val k (α + la.y) _ ((Λ.A.Theta k _).smul_mem κ (Λ.A.shift_mem_Theta hth la)) z j
    (by rw [fib, pullback.lift_fst]; exact hj)
  rw [h₁, eq_FSumShift hS, Λ.A.FSumShift_eq k la (Int.mul_ediv_cancel' (hd α)).symm,
    AnArc.FSum_smul, ← HahnSeries.single_zero_mul_eq_smul]
  have h₂ : (HahnSeries.single (Λ.A.be la.y α / k) (Complex.exp (Λ.A.lin la z)) : ℂ⸨X⸩) =
      HahnSeries.single (Λ.A.be la.y α / k) 1 * HahnSeries.single 0 (Complex.exp (Λ.A.lin la z)) := by
    rw [HahnSeries.single_mul_single, add_zero, _root_.one_mul]
  rw [h₂]; ring
end GlobalTheory.LevelRatio
