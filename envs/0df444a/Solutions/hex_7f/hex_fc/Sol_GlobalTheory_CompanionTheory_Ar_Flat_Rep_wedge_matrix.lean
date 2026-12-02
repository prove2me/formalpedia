-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.Rep.wedge_matrix
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T02:14:43.63948+00:00
-- url     : https://prove2.me/submissions/20b9b730-743b-48ba-b6c5-59989c3b183d

import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_0f.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComponentPointCmEigenFrameStatement
import Definitions.hex_a3.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComponentSpecializationFieldExtStatement
import Definitions.hex_e0.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComponentSpecializationTangentCombStatement
import Definitions.hex_c0.hex_05.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordDegreeBoundOfFlag
import Definitions.hex_7c.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenFrameFieldExtensionStatement
import Definitions.hex_ed.hex_da.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenLatticeVectorBundleStatement
import Definitions.hex_a5.hex_36.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenvectorLinearCombinationStatement
import Definitions.hex_ac.hex_52.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IotaMultiChangeOfBasisDetStatement
import Definitions.hex_bd.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IotaMultiNeZeroOfLinIndepStatement
import Definitions.hex_9d.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsCombFieldExtensionStatement
import Definitions.hex_4e.hex_09.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsCombIdentityMatrixStatement
import Definitions.hex_a0.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsCombMatrixMulStatement
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_0b.hex_c9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsValFam
import Definitions.hex_66.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MemSpanOfIotaMultiProportionalStatement
import Definitions.hex_f6.hex_79.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_WedgeEigenLineGenerator
import Definitions.hex_d3.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_WedgeEqSpanOfIsFrameAt
import Definitions.hex_f0.hex_20.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__GagaSections_c8ce35651d051f04
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Mathlib
import Mathlib.Tactic
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
set_option maxHeartbeats 1000000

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
theorem _root_.solution {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] {n : ℕ} (e : Fin n → V)
    (P : Matrix (Fin n) (Fin n) Ω) :
    exteriorPower.ιMulti Ω n (fun i => ∑ j, P i j • e j) = P.det • exteriorPower.ιMulti Ω n e  := by
  classical
  let Lm : (Fin n → Ω) →ₗ[Ω] V := ∑ j, (LinearMap.proj j : (Fin n → Ω) →ₗ[Ω] Ω).smulRight (e j)
  let G := (exteriorPower.ιMulti Ω n).compLinearMap Lm
  have hLm : ∀ c : Fin n → Ω, Lm c = ∑ j, c j • e j := by
    intro c
    simp [Lm]
  rw [← sub_eq_zero]
  rw [← Module.forall_dual_apply_eq_zero_iff Ω]
  intro φ
  have h1 := AlternatingMap.eq_smul_basis_det (Pi.basisFun Ω (Fin n)) (φ.compAlternatingMap G)
  let rows : Fin n → Fin n → Ω := fun i j => P i j
  have hbasis : ∀ i, Lm (Pi.basisFun Ω (Fin n) i) = e i := by
    intro i
    rw [hLm]
    simp [Pi.single_apply]
  have hbasis2 : ∀ i, Lm (Pi.single i (1 : Ω)) = e i := by
    intro i
    rw [hLm]
    simp [Pi.single_apply]
  have hdet : (Pi.basisFun Ω (Fin n)).det rows = P.det := by
    rw [Pi.basisFun_det]
    rfl
  have h2 := congrArg (fun F => F rows) h1
  simp only [AlternatingMap.smul_apply, hdet] at h2
  have h3 : (φ.compAlternatingMap G) rows = φ (exteriorPower.ιMulti Ω n (fun i => ∑ j, P i j • e j)) := by
    simp [G, hLm]
    rfl
  have h4 : (φ.compAlternatingMap G) (⇑(Pi.basisFun Ω (Fin n))) = φ (exteriorPower.ιMulti Ω n e) := by
    simp [G, hbasis2]
  rw [map_sub, map_smul, ← h3, ← h4, h2, smul_eq_mul]
  ring

