-- Prove2me | solution 1 for GlobalTheory.Dieu.AbVarDieu.tmap_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T04:48:11.435893+00:00
-- url     : https://prove2.me/submissions/5eb9551e-87c8-4e0a-9d94-121ce96fb520

import Mathlib
import Definitions.hex_37.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RedSurjective
import Definitions.hex_9e.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsionTowersOfDivisibleGroup
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_8e.hex_80.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_FrobFieldExists
import Definitions.hex_ce.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsogenyInducesPDivisibleGroupIsogenyPPartDegreeStatement
import Definitions.hex_91.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqPowSmulOfPDivGroupTorsionTowerMapStatement
import Definitions.hex_8d.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DieudonneColengthEqLogDegreeStatement
import Definitions.hex_ae.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DieudonneFunctorBaseFunctorPropertiesStatement
import Definitions.hex_dd.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DieudonneIntegralityAndFaithfulStatement
import Definitions.hex_8c.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsQuasiInverseIsogeny
import Definitions.hex_cd.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomTorsionFree
import Definitions.hex_d6.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNsmulEqOfKillsTorsion
import Definitions.hex_1e.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KernelKilledOfDegNeZero
import Definitions.hex_c0.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianVarietyDieudonneIntegralityFactorisation
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_06.hex_be.Thm_GlobalTheory_ArcConst_AlgZ_map
import Theorems.hex_a7.hex_5b.Thm_GlobalTheory_ArcPull_IsFibreIso_base
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_d0.hex_83.Thm_GlobalTheory_FlagEmb_LeftInv_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_a0.hex_a1.Thm_GlobalTheory_T_dieudonneFunctorBase_functor_properties
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_1a.hex_f9.Thm_GlobalTheory_ZJ_TestNorm_IsLift_base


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
open Limits MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.Obj CategoryTheory.MonObj
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Dieu GlobalTheory.Dieu.AbVarDieu
variable {p : ℕ} [Fact p.Prime]
namespace GlobalTheory.Dieu.AbVarDieu
theorem _root_.solution (T : Theory p) {k : Type} [Field k] [CharP k p] [PerfectRing k p] {G H K : PDivGroup p k}
    (f : G ⟶ H) (g : H ⟶ K) (y : T.M K) : T.map (f ≫ g) y = T.map f (T.map g y) := by
  have := (GlobalTheory.T.dieudonneFunctorBase_functor_properties p (fun _ _ _ => True) T.base k G H K trivial trivial trivial).2.1 f g
  exact LinearMap.congr_fun this y
end GlobalTheory.Dieu.AbVarDieu
