-- Prove2me | solution 1 for GlobalTheory.AVTower.exists_tower_and_height_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T09:48:31.533268+00:00
-- url     : https://prove2.me/submissions/99a6da73-4fd0-48f4-9916-c6e6eafe27ae

import Mathlib
import Definitions.hex_37.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RedSurjective
import Definitions.hex_9e.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsionTowersOfDivisibleGroup
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_8e.hex_80.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_FrobFieldExists
import Definitions.hex_bd.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsPullbackBaseChange
import Definitions.hex_1b.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsoOfBijectiveAffinePts
import Definitions.hex_db.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianVarietyIntCastSmulIsogenyDegree
import Definitions.hex_72.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsogenyFlatFinrank
import Definitions.hex_d3.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorsionTowerAndHeightEqTwoDim
import Theorems.hex_35.hex_b1.Thm_GlobalTheory_AVTower_exists_tower
import Theorems.hex_6e.hex_ab.Thm_GlobalTheory_AVTower_height_eq
import Theorems.hex_6b.hex_a1.Thm_GlobalTheory_RaynaudPDiv_exists_tower
import Theorems.hex_53.hex_44.Thm_GlobalTheory_SecTower_exists_tower
import Theorems.hex_c8.hex_45.Thm_GlobalTheory_SemiAbelianTower_exists_tower
import Theorems.hex_92.hex_94.Thm_GlobalTheory_TateSeq_exists_tower
import Theorems.hex_a7.hex_76.Thm_GlobalTheory_TorsionMatrix_exists_tower


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Dieu GlobalTheory.AV GlobalTheory.AV.AbVar
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] CategoryTheory.Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi (mulN)
open GlobalTheory GlobalTheory.AVTower
namespace GlobalTheory.AVTower
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] (A : AbVar k),
    (∃ G : PDivGroup p k, Nonempty (G.TorsionTower A.X)) ∧
      ∀ (G : PDivGroup p k) (t : G.TorsionTower A.X), G.height = 2 * A.dim := by
  intro p _ k _ A
  obtain ⟨G, -, hG⟩ := exists_tower p k A
  exact ⟨⟨G, hG⟩, fun G t => height_eq A G t⟩
end GlobalTheory.AVTower
