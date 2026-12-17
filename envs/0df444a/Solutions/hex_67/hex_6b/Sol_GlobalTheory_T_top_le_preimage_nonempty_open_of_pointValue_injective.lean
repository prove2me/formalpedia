-- Prove2me | solution 1 for GlobalTheory.T.top_le_preimage_nonempty_open_of_pointValue_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T00:04:11.824333+00:00
-- url     : https://prove2.me/submissions/8ccafa12-2408-495c-af5a-14b5b54800d5

import Mathlib
import Definitions.hex_4c.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopLePreimageNonemptyOpenOfPointValueInjective
import Definitions.hex_23.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResV
import Definitions.hex_e4.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopLePreimageNonemptyOpenOfPointValueInjectiveStatement
import Theorems.hex_bd.hex_0c.Thm_GlobalTheory_GenPtOpen_top_le_preimage_of_valR_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj Matrix TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.KS (rsT pbT C1 IsCoc IsCob)
open GlobalTheory.LogKS (IsField)
open GlobalTheory.RayEv (Ray)
open GlobalTheory.Toroidal GlobalTheory.LogKS GlobalTheory.RigChart GlobalTheory.Heat
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Field K] (P₀ : Out.PolAV (Sp K)), ∀ (F : Type) [Field F] (ψ : K →+* F) (ξ : Sp F ⟶ P₀.A.left), ξ ≫ P₀.A.hom = spMap ψ → (∀ O (f : Γ(P₀.A.left, O)), ⊤ ≤ ξ ⁻¹ᵁ O → valR ξ O f = 0 → f = 0) → ∀ O : P₀.A.left.Opens, (O : Set P₀.A.left).Nonempty → ⊤ ≤ ξ ⁻¹ᵁ O := by
  first | exact @GlobalTheory.GenPtOpen.top_le_preimage_of_valR_injective | exact GlobalTheory.GenPtOpen.top_le_preimage_of_valR_injective | (intros; apply GlobalTheory.GenPtOpen.top_le_preimage_of_valR_injective <;> assumption)
end _root_.GlobalTheory.T
