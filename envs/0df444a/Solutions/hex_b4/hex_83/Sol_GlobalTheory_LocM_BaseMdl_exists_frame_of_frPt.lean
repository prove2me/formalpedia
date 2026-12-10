-- Prove2me | solution 1 for GlobalTheory.LocM.BaseMdl.exists_frame_of_frPt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-10T10:18:50.726282+00:00
-- url     : https://prove2.me/submissions/d92174fc-e968-4d26-b618-aa0916c2dc7f

import Mathlib
import Definitions.hex_e8.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MultiplicationLatticeSecond
import Definitions.hex_64.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_SqrtNegDiscMemCoeffField
import Definitions.hex_ae.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsOpenChartFramedPointTestRing
import Definitions.hex_94.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsFramedPointBaseChangeAlgebraMap
import Definitions.hex_5a.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_LawsFieldsSeparately
import Definitions.hex_84.hex_5f.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompFin
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_07.hex_29.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalSystemBasesNonempty
import Theorems.hex_67.hex_39.Thm_GlobalTheory_LocM_BaseMdl_frame_push
import Theorems.hex_c3.hex_16.Thm_GlobalTheory_LocM_BaseMdl_frame_lift
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f9.hex_c2.Thm_GlobalTheory_FrameGen_TraitBasis_basis
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.BaseMdl
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
namespace GlobalTheory.LocM.BaseMdl
theorem _root_.solution {O : Type} [CommRing O] {β : O →+* c.F} (Y : Model Xo c β) {S : Type} [CommRing S]
    [Algebra c.F S] (jS : Sp S ⟶ Xo.XF c) (y : FrPt Xo c S) (hy : y.x = jS ≫ pullback.fst _ _) :
    ∃ u : Vecs Dw Y.t S, IsFrame Y.t (algebraMap c.F S) (jS ≫ Y.j) u := by
  have h : IsFrame Xo.univ.t (algebraMap c.F S) y.x y.u := ⟨fun τ i => ⟨y.tan τ i, y.eig τ i⟩, y.basis⟩
  rw [hy] at h
  obtain ⟨u, hu⟩ := frame_lift Y.m0.toSABMap _ _ h
  exact ⟨_, (frame_push Y.m _ u fun τ i => (hu.1 τ i).1.1).1 hu⟩
end GlobalTheory.LocM.BaseMdl
