-- Prove2me | solution 1 for GlobalTheory.ReframeClauses.reFrame_iff_reframeIntegral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T14:45:01.545463+00:00
-- url     : https://prove2.me/submissions/451cb0c0-d864-4616-bb9d-8206ad3ae5e1

import Mathlib
import Definitions.hex_9d.hex_24.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntAllProofFree
import Definitions.hex_88.hex_6a.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntFrames
import Definitions.hex_d7.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_WtFieldPfA
import Definitions.hex_fd.hex_c7.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_GeneralizedScalarsNumberField
import Definitions.hex_f1.hex_33.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ReFrameIffReframeIntegral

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
theorem _root_.solution (hS : SpreadSt Xo c) : ReFrame Xo c ↔ ReframeIntegral Xo c := by
  constructor
  · intro h T io
    let _ := io.toAlgebra
    intro y y' hy hx
    obtain ⟨t, z, hz⟩ := h T io ⟨y, hS _ y, hy⟩ y' hx
    exact ⟨t, z.1, hz, z.2.2⟩
  · intro h T io
    let _ := io.toAlgebra
    intro y y' hx
    obtain ⟨t, z, hz, hi⟩ := h T io y.1 y' y.2.2 hx
    exact ⟨t, ⟨z, hS _ z, hi⟩, hz⟩
end GlobalTheory.ReframeClauses
