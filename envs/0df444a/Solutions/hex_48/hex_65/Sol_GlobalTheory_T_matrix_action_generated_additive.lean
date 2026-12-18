-- Prove2me | solution 1 for GlobalTheory.T.matrix_action_generated_additive
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T02:18:38.814742+00:00
-- url     : https://prove2.me/submissions/e40fe317-33dd-42d8-8dab-bfb03bbe2a39

import Mathlib
import Definitions.hex_69.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixActionGeneratedAdditive
import Definitions.hex_75.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrdInjective
import Definitions.hex_45.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixActionGeneratedAdditiveStatement
import Theorems.hex_60.hex_c5.Thm_GlobalTheory_ChainDesc_MapAdd_map_of_span
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_f6.hex_2c.Thm_ReciprocityTheory_L2DbarEstimates_C_mv
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_69.hex_48.Thm_ReciprocityTheory_L2DbarEstimates_mv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison
open GlobalTheory.Twist (resM)
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.GroupBplus (AffOp)
open GlobalTheory.RingChain (RChain mv baseOf Qt IsFrobLin)
open GlobalTheory.ChainPts.PullHT (pullA)
open GlobalTheory.PerfdLat (piMap)
open scoped TensorProduct Pointwise
open GlobalTheory.ChainPts
open GlobalTheory.ChainDesc
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p h o : ℕ) (A Λ : Type) [CommRing A] [CommRing Λ] (π : A) (γ : ℕ → A) (Lie Om : Type) [AddCommGroup Lie] [Module A Lie] [AddCommGroup Om] [Module A Om] (D : RChain p A h o π γ Lie Om) (M : Λ →+* Matrix (Fin h) (Fin h) ℤ) (α : Λ → Lie → Lie) (β : Λ → Om → Om) (G : Set Λ), (∀ a b y, α (a + b) y = α a y + α b y) → (∀ a b y, β (a + b) y = β a y + β b y) → Submodule.span ℤ G = ⊤ → (∀ a ∈ G, D.Map D (RingHom.id A) (M a) (α a) (β a)) → ∀ a, D.Map D (RingHom.id A) (M a) (α a) (β a) := by
  first | exact @GlobalTheory.ChainDesc.MapAdd.map_of_span | exact GlobalTheory.ChainDesc.MapAdd.map_of_span | (intros; apply GlobalTheory.ChainDesc.MapAdd.map_of_span <;> assumption)
end _root_.GlobalTheory.T
