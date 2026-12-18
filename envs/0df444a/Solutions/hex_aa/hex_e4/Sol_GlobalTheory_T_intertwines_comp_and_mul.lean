-- Prove2me | solution 1 for GlobalTheory.T.intertwines_comp_and_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-17T22:51:14.876486+00:00
-- url     : https://prove2.me/submissions/b074b505-43d0-4a70-970e-4536eb64b0ce

import Mathlib
import Definitions.hex_7a.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntertwinesCompAndMul
import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_12.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntertwinesCompAndMulStatement
import Theorems.hex_27.hex_56.Thm_GlobalTheory_GroupBplus_Aff_intertwines_rules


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
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField WithConv
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.PerfdLat GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff
open Coalgebra Bialgebra
open GlobalTheory.DeRham (spOver spOver_comp)
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) (R : Type) [CommRing R] (A : Over (Sp R)) [GrpObj A] [IsCommMonObj A] (GG : PDivGroup p R) (θ : TorsionMap A GG), θ.Intertwines (𝟙 A) (𝟙 GG) ∧ (∀ (f f' : A ⟶ A) [IsMonHom f] [IsMonHom f'] (g g' : GG ⟶ GG), θ.Intertwines f g → θ.Intertwines f' g' → θ.Intertwines (f ≫ f') (g ≫ g')) ∧ ∀ (f f' : A ⟶ A) [IsMonHom f] [IsMonHom f'] (g g' : GG ⟶ GG), θ.Intertwines f g → θ.Intertwines f' g' → θ.Intertwines (f * f') (g + g') := by
  first | exact @GlobalTheory.GroupBplus.Aff.intertwines_rules | exact GlobalTheory.GroupBplus.Aff.intertwines_rules | (intros; apply GlobalTheory.GroupBplus.Aff.intertwines_rules <;> assumption)
end _root_.GlobalTheory.T
