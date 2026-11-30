-- Prove2me | solution 1 for GlobalTheory.ArcThetaSpaces.sections_theta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:40:40.72897+00:00
-- url     : https://prove2.me/submissions/8bdd2b70-6b5a-498b-976b-9e99ffca4cec

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_97.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ArcDictExpZeroSection
import Definitions.hex_00.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFShiftZeroIff
import Definitions.hex_4a.hex_92.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_SectionsEquivAnArcTheta
import Definitions.hex_68.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_ExistsBasisOfIsField
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_f5.hex_62.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_MemThetaShiftZero
import Theorems.hex_1b.hex_52.Thm_GlobalTheory_ArcThetaSpaces_finite_thetaShift
import Theorems.hex_71.hex_8b.Thm_GlobalTheory_ArcThetaSpaces_mem_thetaShift_zero
import Theorems.hex_09.hex_57.Thm_GlobalTheory_ArcThetaSpaces_exists_ne_zero
import Theorems.hex_09.hex_bd.Thm_GlobalTheory_ArcThetaSpaces_exists_isFn
import Theorems.hex_37.hex_aa.Thm_GlobalTheory_TwistedTheta_theta_eq_thetaShift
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
open GlobalTheory GlobalTheory.ArcThetaSpaces
open TwistedTheta
namespace GlobalTheory.ArcThetaSpaces
theorem _root_.solution : Out.Laws → Out.Laws2 → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) [StarRing (𝓞 E)] (D : Datum H) (l : Level H) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) [Algebra (FractionRing ℂ) ℂ] [IsScalarTower ℂ (FractionRing ℂ) ℂ] (b : O →+* ℂ) (a : ArcIn D l β ℂ b) (Λ : GtAn a), (∀ (j : ℕ) (α : Λ.A.X), 1 ≤ j → (∀ s, Λ.fn j α s ∈ Λ.A.Theta j α) ∧ ∀ th ∈ Λ.A.Theta j α, ∃! s, Λ.fn j α s = th) ∧ AnFin Λ.A ∧ ∀ th : a.D₀.P.L.Sec, (∃ j, th.f j ≠ 0) → ∃ θ ∈ Λ.A.Theta 1 0, θ ≠ 0 ∧ Λ.u.IsFn th θ := by
  intro hL _ E _ _ _ H _ D l c O _ β _ _ b a Λ
  have hT := theta_eq_thetaShift Λ.A Λ.u (fun m => Λ.A.chi ⟨m.1, Λ.lam ▸ m.2⟩) Λ.lam
    (fun l l' e => congrArg Λ.A.chi (Subtype.ext e))
  have h0 : Λ.A.ct 0 = 0 := map_zero _
  have hθ : ∀ n θ, Λ.u.IsThetaFn Λ.A.Hm (fun m => Λ.A.chi ⟨m.1, Λ.lam ▸ m.2⟩) n θ → ∃ s, Λ.u.IsFnPow n s θ :=
    fun n θ h => ((Λ.pow n).2 θ h).exists
  refine ⟨fun j α hj => ?_, ⟨fun j α hj => ?_, ?_⟩, fun th h => ?_⟩
  · rw [hT]
    refine ⟨fun s => secFn_mem Λ.ah (Λ.ct α) s, fun th hth => ?_⟩
    obtain ⟨s, hs⟩ := exists_secFn_eq Λ.ah (by omega) (hθ j) (Λ.ct α) hth
    exact ⟨s, hs, fun t ht => secFn_injective (Λ.ct α) (ht.trans hs.symm)⟩
  · rw [hT]
    exact finite_thetaShift hL.globalSectionsRank hj (fun s => ((Λ.pow j).1 s).exists.imp fun _ h => h.2) (hθ j) _
  · rw [hT, h0]
    obtain ⟨θ, h₁, h₂⟩ := exists_ne_zero hL.globalSectionsRank fun s => ((Λ.pow 1).1 s).exists
    exact ⟨θ, mem_thetaShift_zero h₁, h₂⟩
  · rw [hT, h0]
    obtain ⟨θ, h₁, h₂⟩ := exists_isFn (fun s => ((Λ.pow 1).1 s).exists) th h
    exact ⟨θ, mem_thetaShift_zero h₁, h₂⟩
end GlobalTheory.ArcThetaSpaces
