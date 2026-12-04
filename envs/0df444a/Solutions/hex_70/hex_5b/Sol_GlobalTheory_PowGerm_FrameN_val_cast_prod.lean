-- Prove2me | solution 1 for GlobalTheory.PowGerm.FrameN.val_cast_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T11:44:26.390565+00:00
-- url     : https://prove2.me/submissions/d1cd4dd4-81ae-4051-8602-f144a0888ec9

import Mathlib
import Definitions.hex_fc.hex_2e.Def_Development_AbelianVarietyTheory_Definitions_Jets_JetsOnCopiesCompatibleFrames
import Definitions.hex_37.hex_88.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsFramesEL
import Definitions.hex_ed.hex_91.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsBoxPullGen
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_c3.hex_d5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleIdentityIso
import Definitions.hex_08.hex_55.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermDPf
import Definitions.hex_cc.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ChartJetTrD
import Definitions.hex_9d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FrameNStHolds
import Theorems.hex_d0.hex_2d.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermD_val_genPowG
import Theorems.hex_57.hex_26.Thm_GlobalTheory_BoxFamily_val_finProd
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.ExpBijectiveUniformisation Formalism.MainNotions.ModuliIntegralCharts.H1.GSt
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
attribute [local instance] Over.cartesianMonoidalCategory
open Formalism.MainNotions.ModuliIntegralCharts.H1.BoxTuple Formalism.MainNotions.ModuliIntegralCharts.H1.BidegreeTwoJet GlobalTheory GlobalTheory.PowGerm
open ReciprocityTheory.ChartRestriction.G.TB (colM dAct)
open GlobalTheory GlobalTheory.PowGerm GlobalTheory.PowGerm.FrameN
open GlobalTheory.BoxFamily
variable {V : Type} [CommRing V] {n d : ℕ}
namespace GlobalTheory.PowGerm.FrameN
theorem _root_.solution {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} (t : SAB H (Sp V))
    (L : LB t.G.left) (h : t.PP.L = L) {Y Y₀ : Scheme.{0}} {K : Type} [Fintype K] (φ : K → (Y₀ ⟶ t.G.left)) (ε : K → ℤ)
    (e : LB.Gen (LB.LinComb t.PP.L φ ε)) (q : ℕ) (r : Fin n → (Y ⟶ Y₀)) (y : Y) (J) (hJ : Good L y J) :
    val (genCast h _ _ (GeneratorPullback.finProdGen t.PP.L (J := Fin n) _ _ fun i =>
      LB.pullGen t.PP.L _ _ (genPowG t _ _ e q) (r i))) (𝟙 Y) y J = ∏ i, val (genCast h _ _ e) (r i) y J ^ q := by
  subst h
  show val (GeneratorPullback.finProdGen t.PP.L (J := Fin n) _ _ fun i =>
      LB.pullGen t.PP.L _ _ (genPowG t _ _ e q) (r i)) (𝟙 Y) y J = ∏ i, val e (r i) y J ^ q
  rw [val_finProd _ _ _ _ _ hJ]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [val_pull hJ, GermD.val_genPowG, Category.id_comp]
end GlobalTheory.PowGerm.FrameN
