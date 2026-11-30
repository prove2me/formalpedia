-- Prove2me | solution 1 for GlobalTheory.ReframeClauses.xoNumPt_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T11:52:15.8377+00:00
-- url     : https://prove2.me/submissions/a0a367cc-fbab-40ca-996a-3c9065d88537

import Mathlib
import Definitions.hex_9d.hex_24.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntAllProofFree
import Definitions.hex_88.hex_6a.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntFrames
import Definitions.hex_d7.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_WtFieldPfA
import Definitions.hex_fd.hex_c7.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_GeneralizedScalarsNumberField
import Definitions.hex_f1.hex_33.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ReFrameIffReframeIntegral
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.ReframeClauses
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open IsDedekindDomain
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.GeneralizedScalarsNumberField
open Formalism.L2.PjFree (FrBaseChg ReFrame XoNumPt TanLin SClause IntRebase)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l} {c : Coeff l}
variable (Xo c)
namespace GlobalTheory.ReframeClauses
theorem _root_.solution : XoNumPt Xo c ↔ PointNumberField Xo c := by
  constructor
  · rintro ⟨L, _, _, j, x, hx⟩
    let _ := j.toAlgebra
    have : IsScalarTower ℚ c.F L := IsScalarTower.of_algebraMap_eq fun q => (map_ratCast j q).symm
    exact ⟨L, inferInstance, j.toAlgebra, Module.Finite.of_restrictScalars_finite ℚ _ _, x, hx⟩
  · rintro ⟨L, _, _, _, x, hx⟩
    exact ⟨L, inferInstance, NumberField.of_module_finite c.F L, algebraMap c.F L, x, hx⟩
end GlobalTheory.ReframeClauses
