-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.Rep.isGen_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T03:36:31.444008+00:00
-- url     : https://prove2.me/submissions/2da59d7b-4720-498a-a816-14f2311090b3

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
import Theorems.hex_dd.hex_df.Thm_GlobalTheory_CompanionTheory_Ar_Flat_Rep_comb_eig
import Theorems.hex_55.hex_4f.Thm_GlobalTheory_CompanionTheory_Ar_Flat_Rep_spMap_inj
import Theorems.hex_e3.hex_f0.Thm_GlobalTheory_CompanionTheory_Ar_Flat_Rep_rat_cocycle
import Theorems.hex_65.hex_e0.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_unique
import Theorems.hex_58.hex_a7.Thm_GlobalTheory_CompanionTheory_Ar_Flat_OrderAt_unique
import Theorems.hex_20.hex_74.Thm_GlobalTheory_CompanionTheory_Ar_Flat_SameVec_unique
import Theorems.hex_d2.hex_b9.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_Extends_unique
import Theorems.hex_96.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_ValAt_unique
import Theorems.hex_c7.hex_93.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_unique
import Theorems.hex_c8.hex_33.Thm_GlobalTheory_CompanionTheory_Ar_ValAt_unique
import Theorems.hex_66.hex_da.Thm_GlobalTheory_UU_CubWeil_unique
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
variable {Y : Model Xo c β} {U : Set (Xo.XF c)}
variable (Z : CptOver Y U) (τ : E →+* ℂ) (a : ⋀[Z.Ω]^D.p Z.V) (b : ⋀[Z.Ω]^D.q Z.V)
variable {Z τ a b}
variable (hβ : Function.Injective β ∧ IsNoetherianRing O ∧ ∀ x : c.F, ∃ a b : O, β b ≠ 0 ∧ x * β b = β a)
  (hτ : τ (H.rt : E) = H.rt0)
  (hg : IsLineGenOn (Z.eig τ) (Z.eig (ComplexEmbedding.conjugate τ)) D.p D.q a b Z.genFib)
include hβ hτ hg
namespace GlobalTheory.CompanionTheory.Ar.Flat.Rep
theorem _root_.solution {F : Type} [Field F] {y : Sp F ⟶ Xo.XF c} {v : Vecs y D.p} {w : Vecs y D.q} {r r' : F}
    (h : IsGen Z τ a b y v w r) (h' : IsGen Z τ a b y v w r') : r = r' := by
  obtain ⟨v₀, w₀, r₀, A, B, hR, hA, hB, hd, e⟩ := h
  obtain ⟨v₁, w₁, r₁, A₁, B₁, hR₁, hA₁, hB₁, hd₁, e₁⟩ := h'
  have hR' := hR
  have hR₁' := hR₁
  obtain ⟨βF, -, -, -, -, hfr, -⟩ := hR'
  obtain ⟨βF', -, -, -, -, hfr₁, -⟩ := hR₁'
  obtain rfl : βF = βF' := spMap_inj (hfr.1.symm.trans hfr₁.1)
  have : ∀ i, ∃ cf, IsComb cf v₀ (v₁ i) := fun i => (hfr.2.2.1.2 _ (hfr₁.2.2.1.1 i)).exists
  choose C hC using this
  have : ∀ i, ∃ cf, IsComb cf w₀ (w₁ i) := fun i => (hfr.2.2.2.2 _ (hfr₁.2.2.2.1 i)).exists
  choose P hP using this
  have K := rat_cocycle hβ hτ hg (A := Matrix.of C) (B := Matrix.of P) hR hR₁ hC hP
  have eA : A = A₁ * Matrix.of C := by
    ext i j
    exact congrFun ((hfr.2.2.1.2 _ (comb_eig _ _ hfr.2.2.1.1 (hA i))).unique (hA i)
      (comb_mul (fun k => (hfr.2.2.1.1 k).1) hC hA₁ i)) j
  have eB : B = B₁ * Matrix.of P := by
    ext i j
    exact congrFun ((hfr.2.2.2.2 _ (comb_eig _ _ hfr.2.2.2.1 (hB i))).unique (hB i)
      (comb_mul (fun k => (hfr.2.2.2.1 k).1) hP hB₁ i)) j
  subst eA eB
  rw [Matrix.det_mul] at hd e
  rw [Matrix.det_mul] at e
  refine mul_right_cancel₀ hd ?_
  linear_combination e - (Matrix.of C).det * e₁ - B₁.det * K
end GlobalTheory.CompanionTheory.Ar.Flat.Rep
