-- Prove2me | solution 1 for GlobalTheory.Dieu.AbVarDieu.map_nsmul_id
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T04:47:36.349111+00:00
-- url     : https://prove2.me/submissions/451c63b8-5d18-4cf2-b13a-abe3086e3f0f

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
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_06.hex_be.Thm_GlobalTheory_ArcConst_AlgZ_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_d0.hex_83.Thm_GlobalTheory_FlagEmb_LeftInv_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map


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
theorem _root_.solution {k : Type} [Field k] {A : AbVar k} {G : PDivGroup p k} (t : G.TorsionTower A.X) (N : ℕ) :
    t.map t ((N • 𝟙 A : A ⟶ A).hom) = (N : ℤ_[p]) • 𝟙 G := by
  have : IsMonHom (𝟙 A.X ^ N) := inferInstanceAs (IsMonHom ((N • 𝟙 A : A ⟶ A).hom))
  exact t.map_pow_id N
end GlobalTheory.Dieu.AbVarDieu
