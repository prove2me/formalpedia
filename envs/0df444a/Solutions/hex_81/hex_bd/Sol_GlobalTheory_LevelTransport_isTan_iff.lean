-- Prove2me | solution 1 for GlobalTheory.LevelTransport.isTan_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T05:29:05.005815+00:00
-- url     : https://prove2.me/submissions/6b4eb370-c39f-44d7-9c51-ebe0e4dd02cf

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_5d.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ToStkAInjective
import Definitions.hex_00.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFShiftZeroIff
import Definitions.hex_24.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GermEqZeroOfThickenings
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_e3.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LinearIndependentOfIsExtension
import Definitions.hex_6b.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPushEquiv
import Definitions.hex_d2.hex_95.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ArcLevelPointTangentVectorTransportIff
import Theorems.hex_aa.hex_69.Thm_GlobalTheory_LevelTransport_exists_frm_up
import Theorems.hex_fd.hex_a1.Thm_GlobalTheory_LevelTransport_exists_frm_down
import Theorems.hex_15.hex_f6.Thm_GlobalTheory_LevelTransport_hasVal_iff
import Theorems.hex_a2.hex_5c.Thm_GlobalTheory_LevelTransport_fib_comp
import Theorems.hex_6a.hex_7c.Thm_GlobalTheory_LevelTransport_sig_through
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArcPts
open scoped CategoryTheory.Obj LaurentSeries PowerSeries
open GlobalTheory GlobalTheory.LevelTransport
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} [StarRing (𝓞 E)] {S S' : Scheme.{0}}
  {A : AnArc (𝓞 E)} {t : SAB H S} {t' : SAB H S'} {f : S' ⟶ S} {m : SABMap t' t f}
  {w : LB.Iso t'.PP.L (t.PP.L.pull m.φ)} {y' : Sp ℂ⸨X⸩ ⟶ S'} {y : Sp ℂ⸨X⸩ ⟶ S}
  {Φ' : GenPts A t' y'} {Φ : GenPts A t y} {h : pullback t'.G.hom y' ⟶ pullback t.G.hom y}
namespace GlobalTheory.LevelTransport
theorem _root_.solution (hw : w.IsGen) (hR : GenPts.Rel m w Φ' Φ) (h₁ : pullback.fst _ _ ≫ m.φ = h ≫ pullback.fst _ _)
    (h₂ : h ≫ pullback.snd _ _ = pullback.snd _ _) (z₀ : A.V) (ν' : Sp (DualNumber ℂ⸨X⸩) ⟶ pullback t'.G.hom y') :
    Φ'.IsTan z₀ ν' ↔ Φ.IsTan z₀ (ν' ≫ h) := by
  have inj : ∀ {T : Scheme.{0}} (a b : T ⟶ pullback t'.G.hom y'), a ≫ h = b ≫ h → a = b := fun a b e => by
    have e₂ : a ≫ pullback.snd _ _ = b ≫ pullback.snd _ _ := by rw [← h₂, reassoc_of% e]
    refine pullback.hom_ext (m.cart.1.hom_ext ?_ ?_) e₂
    · rw [Category.assoc, Category.assoc, h₁, reassoc_of% e]
    · rw [Category.assoc, Category.assoc, pullback.condition, reassoc_of% e₂]
  have e : (ν' ≫ h) ≫ pullback.fst _ _ = (ν' ≫ pullback.fst _ _) ≫ m.φ := by
    rw [Category.assoc, Category.assoc, h₁]
  refine and_congr (by rw [Category.assoc, h₂]) (and_congr ?_ ⟨?_, ?_⟩)
  · rw [← fib_comp h₁ h₂ (hR.2 0).1, ← Category.assoc]
    exact ⟨fun c => by rw [c], inj _ _⟩
  · rintro ⟨τ', hτ', H⟩
    obtain ⟨τ, hτ, hr⟩ := exists_frm_up hw t.PP.isLB t'.PP.isLB hτ'
    exact ⟨τ, e ▸ hτ, fun j _ α th hth F hF =>
      (hasVal_iff t.PP.isLB t'.PP.isLB h₁ (sig_through hw hR h₁ h₂ j α th hth) ν' hr _).1 (H j α th hth F hF)⟩
  · rintro ⟨τ, hτ, H⟩
    rw [e] at hτ
    obtain ⟨τ', hτ', hr⟩ := exists_frm_down hw t.PP.isLB t'.PP.isLB hτ
    exact ⟨τ', hτ', fun j _ α th hth F hF =>
      (hasVal_iff t.PP.isLB t'.PP.isLB h₁ (sig_through hw hR h₁ h₂ j α th hth) ν' hr _).2 (H j α th hth F hF)⟩
end GlobalTheory.LevelTransport
