-- Prove2me | solution 1 for GlobalTheory.FrameLift.comb_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T06:34:35.698739+00:00
-- url     : https://prove2.me/submissions/b7301d84-fc47-4a3a-8e36-e0592e181e6d

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_80.hex_d5.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsLevMove
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_a9.hex_40.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndBC
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_ef.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsoEqOfMapsAlongSection
import Definitions.hex_22.hex_29.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IsLocallyNoetherian
import Definitions.hex_cf.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FramedPointsLiftToLevelCover
import Theorems.hex_78.hex_df.Thm_GlobalTheory_FrameLift_exists_push
import Theorems.hex_10.hex_b7.Thm_GlobalTheory_FrameLift_prod_push
import Theorems.hex_66.hex_15.Thm_GlobalTheory_FrameLift_eps_alg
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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open GlobalTheory.FrameLift
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l l₂ : Level H}
  {Xo : Moduli Dw l} {Xo₂ : Moduli Dw l₂} {r : Xo₂.X ⟶ Xo.X} (m : SABMap Xo₂.univ.t Xo.univ.t r)
  {S : Type} [CommRing S] {x₂ : Sp S ⟶ Xo₂.X} {x : Sp S ⟶ Xo.X}
namespace GlobalTheory.FrameLift
theorem _root_.solution (e : x₂ ≫ r = x) {k : ℕ} {v : Fin k → (Sp (DualNumber S) ⟶ Xo₂.univ.t.G.left)}
    (hv : ∀ i, v i ≫ Xo₂.univ.t.G.hom = spMap (algebraMap S (DualNumber S)) ≫ x₂) (cf : Fin k → S)
    {w : Sp (DualNumber S) ⟶ Xo₂.univ.t.G.left}
    (hw : w ≫ Xo₂.univ.t.G.hom = spMap (algebraMap S (DualNumber S)) ≫ x₂) :
    IsCombAt x₂ v cf w ↔ IsCombAt x (fun i => v i ≫ m.φ) cf (w ≫ m.φ) := by
  have e' : (spMap (algebraMap S (DualNumber S)) ≫ x₂) ≫ r = spMap (algebraMap S (DualNumber S)) ≫ x := by
    rw [Category.assoc, e]
  constructor
  · rintro ⟨u₂, hu, rfl⟩
    obtain ⟨ρ, hρ⟩ := exists_push m.cart e'
    exact ⟨fun i => ρ (u₂ i), fun i => (hρ _).trans ((congrArg (· ≫ m.φ) (hu i)).trans (Category.assoc _ _ _)),
      (prod_push m.cart e' u₂ _ fun i => hρ _).symm⟩
  · rintro ⟨u, hu, hw'⟩
    let u₂ : Fin k → (tEps x₂ ⟶ Xo₂.univ.t.G) := fun i => Over.homMk (spMap (epsMul (cf i)) ≫ v i) (by
      show (spMap (epsMul (cf i)) ≫ v i) ≫ _ = spMap (algebraMap S (DualNumber S)) ≫ x₂
      rw [Category.assoc, hv, ← Category.assoc, eps_alg])
    refine ⟨u₂, fun i => rfl, m.cart.1.hom_ext ?_ ((Over.w _).trans hw.symm)⟩
    exact (prod_push m.cart e' u₂ u fun i => (hu i).trans (Category.assoc _ _ _).symm).trans hw'
end GlobalTheory.FrameLift
