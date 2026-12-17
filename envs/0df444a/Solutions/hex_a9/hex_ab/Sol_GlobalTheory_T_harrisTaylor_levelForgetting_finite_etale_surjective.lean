-- Prove2me | solution 1 for GlobalTheory.T.harrisTaylor_levelForgetting_finite_etale_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T14:20:14.051366+00:00
-- url     : https://prove2.me/submissions/3400ad19-b9b4-4daa-9f4c-aa0184a5ace8

import Mathlib
import Definitions.hex_55.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorLevelForgettingFiniteEtaleSurjective
import Definitions.hex_22.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHeckeMap
import Definitions.hex_13.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorLevelForgettingFiniteEtaleSurjectiveStatement
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_fd.hex_5d.Thm_GlobalTheory_UPel_HT_forget_map_finite_etale_surjective
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Hecke
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (R : Type) [CommRing R] [IsNoetherianRing R] (b : Base D R) (N N' : ℕ) (hd : N ∣ N') (hc : N'.Coprime p), 3 ≤ N → ∀ (M : Model b N) (M' : Model b N') (t : M'.X ⟶ M.X), t ≫ M.s = M'.s → Nonempty (ObjMap (M'.univ.forget N hd hc) M.univ t) → IsFinite t ∧ Etale t ∧ Surjective t := by
  first | exact @GlobalTheory.UPel.HT.forget_map_finite_etale_surjective | exact GlobalTheory.UPel.HT.forget_map_finite_etale_surjective | (intros; apply GlobalTheory.UPel.HT.forget_map_finite_etale_surjective <;> assumption)
end _root_.GlobalTheory.T
