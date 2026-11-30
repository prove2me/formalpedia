-- Prove2me | solution 1 for GlobalTheory.ArcQ.TanPart.IsMul.pre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:52:25.371577+00:00
-- url     : https://prove2.me/submissions/cfb249ad-a033-4e0d-bb7e-681db6322855

import Mathlib
import Definitions.hex_b4.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFramedPointChangedByLetters
import Definitions.hex_48.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TorusExtensionOverCompleteLocalDvr
import Definitions.hex_01.hex_77.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameChangeCommBaseChange
import Definitions.hex_bb.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ArcPointTangentPart
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Frames GlobalTheory.Frames.ChgBC
noncomputable section
open GlobalTheory GlobalTheory.ArcQ GlobalTheory.ArcQ.TanPart
variable {B B' Z Z' : Scheme.{0}} {G : Over B} [GrpObj G] {G' : Over B'} [GrpObj G'] {f : B' ⟶ B}
  {φ : G'.left ⟶ G.left}
namespace GlobalTheory.ArcQ.TanPart
namespace IsMul
theorem _root_.solution {a b c : Z ⟶ G.left} (h : IsMul G a b c) (k : Z' ⟶ Z) : IsMul G (k ≫ a) (k ≫ b) (k ≫ c) := by
  obtain ⟨s, x, y, rfl, rfl, rfl⟩ := h
  let D : Over.mk (k ≫ s) ⟶ Over.mk s := Over.homMk k rfl
  exact ⟨k ≫ s, D ≫ x, D ≫ y, rfl, rfl, congrArg (·.left) (MonObj.comp_mul D x y).symm⟩
end IsMul
end GlobalTheory.ArcQ.TanPart
