-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.Rep.frame_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:55:21.031472+00:00
-- url     : https://prove2.me/submissions/c2e6bcfe-1ecb-44b8-a19f-bb786aeb6f0c

import Mathlib
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f0.hex_20.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__GagaSections_c8ce35651d051f04
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_d3.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_WedgeEqSpanOfIsFrameAt
import Definitions.hex_c0.hex_05.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordDegreeBoundOfFlag
import Definitions.hex_ed.hex_da.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenLatticeVectorBundleStatement
import Definitions.hex_0b.hex_c9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsValFam
import Definitions.hex_a0.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsCombMatrixMulStatement
import Definitions.hex_4e.hex_09.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsCombIdentityMatrixStatement
import Definitions.hex_a5.hex_36.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenvectorLinearCombinationStatement
import Definitions.hex_9d.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsCombFieldExtensionStatement
import Definitions.hex_7c.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenFrameFieldExtensionStatement
import Definitions.hex_66.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MemSpanOfIotaMultiProportionalStatement
import Definitions.hex_ac.hex_52.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IotaMultiChangeOfBasisDetStatement
import Definitions.hex_bd.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IotaMultiNeZeroOfLinIndepStatement
import Definitions.hex_e0.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComponentSpecializationTangentCombStatement
import Definitions.hex_a3.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComponentSpecializationFieldExtStatement
import Definitions.hex_0f.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComponentPointCmEigenFrameStatement
import Definitions.hex_f6.hex_79.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_WedgeEigenLineGenerator
import Theorems.hex_89.hex_5d.Thm_GlobalTheory_CompanionTheory_Ar_Flat_Rep_comb_mul
import Theorems.hex_0d.hex_8f.Thm_GlobalTheory_CompanionTheory_Ar_Flat_Rep_comb_self
import Theorems.hex_65.hex_e0.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_unique
import Theorems.hex_58.hex_a7.Thm_GlobalTheory_CompanionTheory_Ar_Flat_OrderAt_unique
import Theorems.hex_20.hex_74.Thm_GlobalTheory_CompanionTheory_Ar_Flat_SameVec_unique
import Theorems.hex_d2.hex_b9.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_Extends_unique
import Theorems.hex_96.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_ValAt_unique
import Theorems.hex_c7.hex_93.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_unique
import Theorems.hex_c8.hex_33.Thm_GlobalTheory_CompanionTheory_Ar_ValAt_unique
import Theorems.hex_66.hex_da.Thm_GlobalTheory_UU_CubWeil_unique
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat Filter Topology Metric
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.Rep
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
variable {S : Scheme.{0}} {G : Over S} [GrpObj G] [IsCommMonObj G] {F : Type} [Field F] {x : Sp F ⟶ S}
namespace GlobalTheory.CompanionTheory.Ar.Flat.Rep
theorem _root_.solution {P : Type} [CommRing P] {act : OAct P G} {σ : P →+* F} {n : ℕ} {v v' : Fin n → (epsAt x ⟶ G)}
    {A : Matrix (Fin n) (Fin n) F} (hv : IsEigFrame act x σ v) (hv' : IsEigFrame act x σ v')
    (hA : ∀ i, IsComb (A i) v (v' i)) : A.det ≠ 0 := by
  have : ∀ i, ∃ cf, IsComb cf v' (v i) := fun i => (hv'.2 _ (hv.1 i)).exists
  choose C hC using this
  have ht : ∀ i, IsTanAt G x (v i) := fun i => (hv.1 i).1
  have h1 := comb_mul (C := A) (A := Matrix.of C) ht hA hC
  have h2 := comb_self (F := F) ht
  have h3 : Matrix.of C * A = 1 := by
    ext i j
    have := (hv.2 _ (hv.1 i)).unique (h1 i) (h2 i)
    exact congrFun this j
  intro h0
  have := congrArg Matrix.det h3
  rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at this
  exact zero_ne_one this
end GlobalTheory.CompanionTheory.Ar.Flat.Rep
