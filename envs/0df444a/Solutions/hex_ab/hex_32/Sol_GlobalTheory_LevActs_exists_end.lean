-- Prove2me | solution 1 for GlobalTheory.LevActs.exists_end
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T02:17:45.568876+00:00
-- url     : https://prove2.me/submissions/98ef3cf2-0756-4db1-96cb-7866acf32331

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_92.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AuxiliaryInertOddPrime
import Definitions.hex_c4.hex_6b.Def_Development_AbelianVarietyTheory_Statements_HeckeInFamilies_GenericMemChart
import Definitions.hex_84.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_OpenImmersionCompStructureEqGeneric
import Definitions.hex_a5.hex_22.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_MapToUniversalObjectUnique
import Definitions.hex_00.hex_00.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSimilitudeOfAutModLevelIdeal
import Definitions.hex_ab.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsObjTwistBySimilitude
import Definitions.hex_36.hex_49.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsReducedIsNormalSchemeIsLocallyNoetherianOfSmoo
import Definitions.hex_7b.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelAutActsOnRaisedModel
import Theorems.hex_84.hex_76.Thm_GlobalTheory_LevActs_isReduced_X
import Theorems.hex_07.hex_c1.Thm_GlobalTheory_SimAlg_sim_group


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct Pointwise
open GlobalTheory.Models
open GlobalTheory GlobalTheory.LevActs
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {D : Datum H}
namespace GlobalTheory.LevActs
theorem _root_.solution (hD : 1 ≤ D.p + D.q) {l : Level H} (hA : l.A = 1) (Xo : Moduli D l) (ω : Sim D) :
    ∃ (f : Xo.X ⟶ Xo.X) (ν : SABMap Xo.univ.t Xo.univ.t f), f ≫ Xo.s = Xo.s ∧
      ∀ a, (Xo.univ.eta (ω.f l.M a)).left ≫ ν.φ = f ≫ (Xo.univ.eta a).left := by
  obtain ⟨f, hf, ⟨m⟩⟩ := (Xo.rep Xo.X Xo.s (isReduced_X Xo) (LevelTwist.objTwist Xo.univ ω
    ((SimAlg.sim_group E H D hD).1 ω) (by rw [hA]; exact one_dvd _))).exists
  exact ⟨f, m.toSABMap, hf, m.eta⟩
end GlobalTheory.LevActs
