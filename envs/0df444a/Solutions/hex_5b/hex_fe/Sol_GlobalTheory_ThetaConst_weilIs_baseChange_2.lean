-- Prove2me | solution 2 for GlobalTheory.ThetaConst.weilIs_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-07T20:50:38.686153+00:00
-- url     : https://prove2.me/submissions/6e1ce93e-e317-4963-b8de-6265b79720cd

import Mathlib
import Definitions.hex_08.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FullLinearLevelCoverBaseChangeTorsor
import Definitions.hex_61.hex_44.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_UniversalWeilPairingPullbackExistsUnique
import Definitions.hex_5e.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ConnectionLinearInSection
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_b4.hex_32.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueWeilIs
import Definitions.hex_5c.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLevWithGeometric
import Theorems.hex_b1.hex_ca.Thm_GlobalTheory_CommPairing_weilIs_pull
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_b9.hex_2c.Thm_GlobalTheory_WeilCube_weilIs_pull
import Theorems.hex_9e.hex_8e.Thm_GlobalTheory_firstFiveLaws
import Theorems.hex_84.hex_90.Thm_P2M_GlobalTheory_NabLinear_appTop_to__e0b53a85c105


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
open GlobalTheory GlobalTheory.ThetaConst
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.EtaForm
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable (Xo : Moduli Dw l) (c : Coeff l)
namespace GlobalTheory.ThetaConst
theorem _root_.solution {k : ℕ} {S T : Type} [CommRing S] [CommRing T] (ψ : S →+* T) {x0 : Sp S ⟶ Xo.X}
    {x1 : Sp T ⟶ Xo.X} (h : ptO Xo x1 ⟶ ptO Xo x0) (hh : h.left = spMap ψ) {p q : ptO Xo x0 ⟶ Xo.univ.t.G} {u : Sˣ}
    (hu : WeilIs Xo.univ.t.G Xo.univ.t.PP.L k p q (unitOn u)) :
    WeilIs Xo.univ.t.G Xo.univ.t.PP.L k (h ≫ p) (h ≫ q) (unitOn (Units.map ψ.toMonoidHom u)) := by
  have h1 := CommPairing.weilIs_pull GlobalTheory.firstFiveLaws.1.globalFns (UnivPol.pol Xo).isAb (UnivPol.pol Xo).isLB h hu
  have e : Units.map h.left.appTop.hom.toMonoidHom (unitOn u) = unitOn (Units.map ψ.toMonoidHom u) := by
    refine Units.ext ?_
    show h.left.appTop.hom (toΓ S u) = toΓ T (ψ u)
    rw [hh]
    exact GlobalTheory.NabLinear.appTop_toΓ ψ _
  exact e ▸ h1
end GlobalTheory.ThetaConst
