-- Prove2me | solution 1 for GlobalTheory.LevelTransport.levelPt_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T05:29:09.100561+00:00
-- url     : https://prove2.me/submissions/e424c3d1-dd82-436f-8492-3ec263fd6885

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
import Theorems.hex_62.hex_8d.Thm_GlobalTheory_LevelTransport_isUnit_wv
import Theorems.hex_ae.hex_ac.Thm_GlobalTheory_LevelTransport_exists_chart_pt
import Theorems.hex_68.hex_9e.Thm_GlobalTheory_LevelTransport_sval_through
import Theorems.hex_a2.hex_5c.Thm_GlobalTheory_LevelTransport_fib_comp
import Theorems.hex_3a.hex_cc.Thm_GlobalTheory_LevelTransport_fib_fst
import Theorems.hex_6a.hex_7c.Thm_GlobalTheory_LevelTransport_sig_through
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_c8.hex_bd.Thm_GlobalTheory_LiePull_exists_pushEquiv
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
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
    (h₂ : h ≫ pullback.snd _ _ = pullback.snd _ _) (k : ℕ) [NeZero k] (p' : Over.mk y' ⟶ t'.G)
    (p : Over.mk y ⟶ t.G) (la : A.La) (e : p'.left ≫ m.φ = p.left) : Φ'.LevelPt k p' la ↔ Φ.LevelPt k p la := by
  obtain ⟨π, hπ⟩ := LiePull.exists_pushEquiv m.cart (Over.mk y') y hR.1.symm
  obtain rfl : π p' = p := Over.OverMorphism.ext ((hπ p').trans e)
  have hx : ∀ z, (Φ'.x z * p').left ≫ m.φ = (Φ.x z * π p').left := fun z => by
    have : π (Φ'.x z) = Φ.x z := Over.OverMorphism.ext ((hπ _).trans (hR.2 z).1)
    rw [← this, ← map_mul, hπ]
  have key : ∀ (α α' : A.X), ∀ th ∈ A.Theta k α, ∀ th' ∈ A.Theta k α', ∀ (z : A.V) (F F' : ℂ⸨X⸩) j j',
      ⊤ ≤ (Φ.x z * π p').left ⁻¹ᵁ t.PP.L.U j → ⊤ ≤ (Φ'.x z * p').left ⁻¹ᵁ t'.PP.L.U j' →
      (ArcPts.sval (Φ'.sig k α th) (fib (Φ'.x z * p')) j' * F' =
          ArcPts.sval (Φ'.sig k α' th') (fib (Φ'.x z * p')) j' * F ↔
        ArcPts.sval (Φ.sig k α th) (fib (Φ.x z * π p')) j * F' =
          ArcPts.sval (Φ.sig k α' th') (fib (Φ.x z * π p')) j * F) := by
    intro α α' th hth th' hth' z F F' j j' hj hj'
    rw [← hx, ← fib_fst] at hj
    rw [← fib_fst] at hj'
    rw [← fib_comp h₁ h₂ (hx z), sval_through h₁ (sig_through hw hR h₁ h₂ k α th hth) _ hj hj',
      sval_through h₁ (sig_through hw hR h₁ h₂ k α' th' hth') _ hj hj', _root_.mul_assoc, _root_.mul_assoc]
    exact ((isUnit_wv w hj hj').pow k).mul_right_inj.symm
  refine and_congr (by rw [← map_pow, MulEquiv.map_eq_one_iff]) (and_congr Iff.rfl ⟨?_, ?_⟩)
  · intro H α α' th hth th' hth' z F F' j hF hF' hj
    obtain ⟨j', hj'⟩ := exists_chart_pt t'.PP.isLB (R := ℂ⸨X⸩) (Φ'.x z * p').left
    exact (key α α' th hth th' hth' z F F' j j' hj hj').1 (H α α' th hth th' hth' z F F' j' hF hF' hj')
  · intro H α α' th hth th' hth' z F F' j' hF hF' hj'
    obtain ⟨j, hj⟩ := exists_chart_pt t.PP.isLB (R := ℂ⸨X⸩) (Φ.x z * π p').left
    exact (key α α' th hth th' hth' z F F' j j' hj hj').2 (H α α' th hth th' hth' z F F' j hF hF' hj)
end GlobalTheory.LevelTransport
