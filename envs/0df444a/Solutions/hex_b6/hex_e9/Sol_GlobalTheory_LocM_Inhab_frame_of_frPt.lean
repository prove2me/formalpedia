-- Prove2me | solution 1 for GlobalTheory.LocM.Inhab.frame_of_frPt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-09T18:42:35.951867+00:00
-- url     : https://prove2.me/submissions/b62c9b28-d430-44f0-aaa5-baf8509741a2

import Mathlib
import Definitions.hex_9a.hex_99.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsNatDiagIffIsDiag
import Definitions.hex_ae.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsOpenChartFramedPointTestRing
import Definitions.hex_94.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsFramedPointBaseChangeAlgebraMap
import Definitions.hex_5a.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_LawsFieldsSeparately
import Definitions.hex_03.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsTransitionUnique
import Definitions.hex_3f.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsDiscreteValuationRingPlace
import Definitions.hex_6b.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsOpenImmersionGeneric
import Theorems.hex_45.hex_10.Thm_GlobalTheory_LocM_Inhab_lift_ex
import Theorems.hex_7f.hex_67.Thm_GlobalTheory_LocM_Inhab_frame_iff
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_f9.hex_c2.Thm_GlobalTheory_FrameGen_TraitBasis_basis
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Frames
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.Inhab
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H}
variable {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
namespace GlobalTheory.LocM.Inhab
theorem _root_.solution (Y : Model Xo c β) {R : Type} [CommRing R] [Algebra c.F R] (y : FrPt Xo c R)
    (q : Sp R ⟶ Xo.XF c) (hq : q ≫ pullback.fst _ _ = y.x) :
    ∃ fr : Vecs Dw Y.t R, IsFrame Y.t (algebraMap c.F R) (q ≫ Y.j) fr := by
  have h0 : IsFrame (Dw := Dw) Xo.univ.t (algebraMap c.F R) (q ≫ pullback.fst _ _) y.u := by
    rw [hq]
    exact ⟨fun τ i => ⟨y.tan τ i, y.eig τ i⟩, fun τ w hw he => y.basis τ w hw he⟩
  choose v hv hv' using fun τ i => lift_ex Y.m0.toSABMap q (y.u τ i) (h0.1 τ i).1.1
  have h1 : IsFrame (Dw := Dw) Y.oF.t (algebraMap c.F R) q v := by
    refine (frame_iff Y.m0.toSABMap q _ v hv').2 ?_
    rw [show (fun τ i => v τ i ≫ Y.m0.toSABMap.φ) = y.u from funext fun τ => funext fun i => hv τ i]
    exact h0
  exact ⟨_, (frame_iff Y.m q _ v hv').1 h1⟩
end GlobalTheory.LocM.Inhab
