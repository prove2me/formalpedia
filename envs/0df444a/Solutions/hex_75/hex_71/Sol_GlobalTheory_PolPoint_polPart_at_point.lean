-- Prove2me | solution 1 for GlobalTheory.PolPoint.polPart_at_point
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:22:46.282245+00:00
-- url     : https://prove2.me/submissions/4b77b7e0-0d0b-4f18-a38f-b3db14e80788

import Definitions.hex_a4.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntEmbCoe
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_00.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSemiabelianExtensionDvr
import Definitions.hex_ce.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDvrLiftOfGeometricPointStatement
import Definitions.hex_b2.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsReductionPolarizationPartStatement
import Definitions.hex_a7.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarizationPartBaseChangeStatement
import Definitions.hex_f8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarizationPartOfPulledAction
import Theorems.hex_42.hex_a0.Thm_GlobalTheory_PolPoint_polPart_of_point
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_92.hex_44.Thm_GlobalTheory_CompHt_PointOver_act
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act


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
open CategoryTheory AlgebraicGeometry Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.CurveRootGeometry
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.Mean4 GlobalTheory.Mean4O
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PolPoint
open IsLocalRing
namespace GlobalTheory.PolPoint
theorem _root_.solution : GlobalTheory.CovTop.Hypotheses2 → GlobalTheory.CovHt.HypothesesH → ∀ (D : D7) (O : Setup D), O.Core → ∀ (B : ℝ) (q : ℕ) [Fact q.Prime], q ∉ FlagAr.setB O.Y B →
  ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharP Ω q] (x : Sp Ω ⟶ O.s.T.Z.X) (G : Over (Sp Ω)) [GrpObj G]
    (i : OAct (𝓞 D.host.E) G) (φ : G.left ⟶ O.s.T.Z.t.G.left), IsActPull i O.s.T.Z.t.act x φ →
    PolPart (O.A.H.bar : 𝓞 D.host.E →+* 𝓞 D.host.E) i := by
  intro _ _ D O _ _ _ _ _ Ω _ _ _ x G _ i φ h
  exact polPart_of_point O.s.T.Z Ω x G i φ h
end GlobalTheory.PolPoint
