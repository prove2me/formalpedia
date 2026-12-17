-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Plug.SlopeVol.vLa_prod_ge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:51:19.359336+00:00
-- url     : https://prove2.me/submissions/4fa59ebe-f6f5-45e8-bd0c-95f1970e2678

import Mathlib
import Definitions.hex_99.hex_b8.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__NefRR_f3eaf21d18fd7df8
import Definitions.hex_63.hex_41.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ModelSmall
import Definitions.hex_34.hex_d0.Def_Development_AutomorphicSpectrum_Statements_TowerExistence_GoodTowerExistsX
import Definitions.hex_cb.hex_cb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_VolumeInputs
import Definitions.hex_4e.hex_0f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_OverLaUnique
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_46.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFlatSecRankZero
import Definitions.hex_e9.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TowerOriginComponentBoundStatement
import Definitions.hex_f8.hex_03.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_UniformNormDegreeBoundStatement
import Definitions.hex_3d.hex_43.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericFrameComponentBoundStatement
import Definitions.hex_0e.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FullIntersectionWeightBoundStatement
import Definitions.hex_52.hex_48.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_UniformNormAllTowerBoundStatement
import Definitions.hex_b9.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LowHeightOfGivenStatement
import Definitions.hex_24.hex_76.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ModelSmallSectionsMulStatement
import Definitions.hex_7b.hex_86.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CountVolumePowerComparisonStatement
import Definitions.hex_a9.hex_00.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TowerWeightOfZeroStatement
import Definitions.hex_31.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_UniformAllNormHeightBound
import Theorems.hex_09.hex_11.Thm_GlobalTheory_CompanionTheory_Ar_Plug_SlopeVol_vLa_mul
import Theorems.hex_6b.hex_74.Thm_GlobalTheory_CompanionTheory_Ar_Plug_SlopeVol_vLa_pow
import Theorems.hex_4c.hex_0e.Thm_GlobalTheory_CompanionTheory_Ar_Plug_SlopeVol_vLa_natCast_nonneg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Rec GlobalTheory.CompanionTheory.Ar.Plug
attribute [-instance] GlobalTheory.CompHt.fintypePsi
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Plug GlobalTheory.CompanionTheory.Ar.Plug.SlopeVol
open scoped ENNReal
variable {K : Type} [Field K] [NumberField K] (la : HeightOneSpectrum (𝓞 K))
namespace GlobalTheory.CompanionTheory.Ar.Plug.SlopeVol
theorem _root_.solution {S : Finset ℕ} (hS : ∀ p ∈ S, p ≠ 0) (e : ℕ → ℕ) {q : ℕ} (hq : q ∈ S) :
    (e q : ℤ) * vLa la (q : K) ≤ vLa la (((∏ p ∈ S, p ^ e p : ℕ)) : K) := by
  have hM : (∏ p ∈ S.erase q, p ^ e p) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun p hp => pow_ne_zero _ (hS p (Finset.mem_of_mem_erase hp))
  have hq0 : (q : K) ≠ 0 := Nat.cast_ne_zero.2 (hS q hq)
  rw [← Finset.mul_prod_erase S _ hq, Nat.cast_mul, Nat.cast_pow,
    vLa_mul la (pow_ne_zero _ hq0) (Nat.cast_ne_zero.2 hM), vLa_pow la hq0]
  have := vLa_natCast_nonneg (K := K) la hM
  omega
end GlobalTheory.CompanionTheory.Ar.Plug.SlopeVol
