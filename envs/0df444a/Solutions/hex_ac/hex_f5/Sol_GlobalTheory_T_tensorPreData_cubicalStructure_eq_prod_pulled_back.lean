-- Prove2me | solution 1 for GlobalTheory.T.tensorPreData_cubicalStructure_eq_prod_pulled_back
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T19:52:10.766485+00:00
-- url     : https://prove2.me/submissions/68117025-1f70-4251-b5dc-425d1d043616

import Mathlib
import Definitions.hex_d3.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorPreDataCubicalStructureEqProdPulledBack
import Mathlib
import Definitions.hex_0f.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProjOverWeierstrass
import Definitions.hex_f8.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_RatioTrans
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_07.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorPreDataCubicalStructureEqProdPulledBackStatement
import Theorems.hex_5e.hex_99.Thm_GlobalTheory_EndCalc_Rep_cub
import Theorems.hex_f4.hex_63.Thm_GlobalTheory_EvenTriv_Compat_cub
import Theorems.hex_86.hex_64.Thm_GlobalTheory_SS_FrobLB_Fix_gm
import Theorems.hex_d4.hex_c7.Thm_GlobalTheory_TensCub_cubV_tens


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalFnsSt → ∀ (R : Type) [CommRing R] [IsDomain R] (D D' : DegPre R) {r : ℕ} (W : Matrix (Fin r) (Fin r) ℤ) (T : Tens D D' W) (S : Over (Spec (CommRingCat.of R))) (z : S.left) (J : (S.left ⟶ D.P.A.left) → D.P.L.ι) (J' : (S.left ⟶ D'.P.A.left) → D'.P.L.ι), Good D.P.L z J → Good D'.P.L z J' → ∀ x x' y : S ⟶ D'.P.A, (let om := fun p : S ⟶ D'.P.A => gm p.left z _ (T.w.s (fun k => J (p.left ≫ tensφ T.pr k), J' p.left)); cubV D'.cub z J' x x' y * (om (x * x' * y) * (om (x * x'))⁻¹ * (om (x * y))⁻¹ * (om (x' * y))⁻¹ * om x * om x' * om y * (om 1)⁻¹) = ∏ k : (Fin r × Fin r) × Fin 4, cubV D.cub z J (x ≫ ![T.pr k.1.1 * T.pr k.1.2, T.pr k.1.1, T.pr k.1.2, 1] k.2) (x' ≫ ![T.pr k.1.1 * T.pr k.1.2, T.pr k.1.1, T.pr k.1.2, 1] k.2) (y ≫ ![T.pr k.1.1 * T.pr k.1.2, T.pr k.1.1, T.pr k.1.2, 1] k.2) ^ tensε W k) := by
  first | exact @GlobalTheory.TensCub.cubV_tens | exact GlobalTheory.TensCub.cubV_tens | (intros; apply GlobalTheory.TensCub.cubV_tens <;> assumption)
end _root_.GlobalTheory.T
