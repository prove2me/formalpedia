-- Prove2me | solution 1 for GlobalTheory.LocM.StepBasis.isFrame_incl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T20:34:57.045348+00:00
-- url     : https://prove2.me/submissions/a1c8199e-7607-41c1-b819-c6a7651972a3

import Mathlib
import Definitions.hex_15.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EpsZeroCompOfIsTanAtG
import Definitions.hex_96.hex_6c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsBlockMetricDiagForm
import Definitions.hex_63.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsCommonModOfIsDiag
import Definitions.hex_8e.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniqueTangentOfValues
import Definitions.hex_ca.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TanEvBaseChange
import Definitions.hex_0c.hex_32.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TanEvLinearCombination
import Definitions.hex_76.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepHoldsLocalTangentFrames
import Theorems.hex_48.hex_fc.Thm_GlobalTheory_LieMet_left_pushE
import Theorems.hex_b6.hex_26.Thm_GlobalTheory_Twist_isIso_of_bijective
import Theorems.hex_a2.hex_1b.Thm_GlobalTheory_VB_IsFrame_map_iso
import Theorems.hex_cd.hex_46.Thm_ReciprocityTheory_ChartRestriction_G_Chart_tan_ext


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
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts GlobalTheory.ShFam GlobalTheory.LocM
open ReciprocityTheory.ChartRestriction.G.PullbackSections (tv TanM)
open scoped MonObj
open GlobalTheory.LieMet (tanOf isTan_tv tan_ext pushE left_pushE isTan_map)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.StepBasis
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}
variable {Dw : Datum H} {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W}
  {i₀ : Idx H p}
namespace GlobalTheory.LocM.StepBasis
theorem _root_.solution {Z : Mdl Y i₀} {V : Z.X.Opens} {n : ℕ} {m : Fin n → Γ((Lat.top Z).N.toMod, V)} (hm : VB.IsFrame m) :
    VB.IsFrame fun l => (Lat.top Z).N.incl.app V (m l) :=
  have : IsIso (Lat.top Z).N.incl := Twist.isIso_of_bijective _ fun V =>
    ⟨(Lat.top Z).N.incl_app_injective V, fun s => ⟨⟨s, (Lat.isTop_top V).ge trivial⟩, rfl⟩⟩
  hm.map_iso (Lat.top Z).N.incl
end GlobalTheory.LocM.StepBasis
