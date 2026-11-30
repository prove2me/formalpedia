-- Prove2me | solution 1 for GlobalTheory.T.exists_local_section_nonzero_all_fibres_moduli
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T17:25:58.941886+00:00
-- url     : https://prove2.me/submissions/57fe02fa-412f-45c9-a8ff-52dcc19daa81

import Mathlib
import Definitions.hex_ab.hex_57.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsLocalSectionNonzeroAllFibresModuli
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_UnivFrame
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_d4.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsLieBasis
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_da.hex_36.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsLocalSectionNonzeroAllFibresModuliStatement
import Theorems.hex_08.hex_4c.Thm_GlobalTheory_PushLoc_exists_secNZ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Frames
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : Out.SecBaseChangeSt → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (z : Xo.X), ∃ (R : Type) (_ : CommRing R) (_ : IsNoetherianRing R) (j : Sp R ⟶ Xo.X) (θ : LB.Sec (PPx j)), IsOpenImmersion j ∧ z ∈ Set.range j ∧ SecNZ j θ := by
  first | exact @GlobalTheory.PushLoc.exists_secNZ | exact GlobalTheory.PushLoc.exists_secNZ | (intros; apply GlobalTheory.PushLoc.exists_secNZ <;> assumption)
end _root_.GlobalTheory.T
