-- Prove2me | solution 1 for GlobalTheory.ZJ.CubeGen.norm_ev_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T08:58:24.947985+00:00
-- url     : https://prove2.me/submissions/0a39810a-d861-4472-9bcf-86e1227aae58

import Mathlib
import Definitions.hex_1e.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsNormalSchemeSp
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_3b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AbelianSchemeProperClosureDataBasicProperties
import Definitions.hex_b7.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_MemPadicAlgClValuationSubringIffNormLeOne
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_69.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFacOfClosedPoint
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZJ
noncomputable section
open GlobalTheory GlobalTheory.ZJ GlobalTheory.ZJ.CubeGen
variable {X Y Y' : Scheme.{0}} {L : LB X} {ν : Nrm L} {p : ℕ} [Fact p.Prime] {K K' : Type} [Fintype K] [Fintype K']
  {φ : K → (Y ⟶ X)} {ε : K → ℤ} {φ' : K' → (Y ⟶ X)} {ε' : K' → ℤ}
  {z : Sp (PadicAlgCl p)} {J : (Sp (PadicAlgCl p) ⟶ X) → L.ι}
namespace GlobalTheory.ZJ.CubeGen
theorem _root_.solution (u : K → ((Sp (PadicAlgCl p)).presheaf.stalk z)ˣ) :
    ‖ev z (∏ k, u k ^ ε k).val‖ = ∏ k, ‖ev z (u k).val‖ ^ ε k := by
  have e : ∀ v : ((Sp (PadicAlgCl p)).presheaf.stalk z)ˣ,
      ev z v.val = (Units.map (ev z).toMonoidHom v).val := fun _ => rfl
  rw [e, map_prod, Units.coe_prod, norm_prod]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [map_zpow, Units.val_zpow_eq_zpow_val, norm_zpow, e]
end GlobalTheory.ZJ.CubeGen
