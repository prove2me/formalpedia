-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.Rep.exists_isGen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:14:43.744716+00:00
-- url     : https://prove2.me/submissions/533cbc85-63c5-41ef-9822-d05b5f0b073c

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
import Theorems.hex_78.hex_54.Thm_GlobalTheory_CompanionTheory_Ar_Flat_Rep_frame_det
import Theorems.hex_3d.hex_04.Thm_GlobalTheory_CompanionTheory_Ar_Flat_Rep_exists_chart
import Theorems.hex_5f.hex_e7.Thm_GlobalTheory_CompanionTheory_Ar_LieVB_exists_chart
import Theorems.hex_ea.hex_6f.Thm_P2M_GroundTheory_Heights__Heights_ArithVariety_exists_chart_5599c818fd08
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart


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
theorem _root_.solution {F : Type} [Field F] {βF : c.F →+* F} {y : Sp F ⟶ Xo.XF c} {v : Vecs y D.p}
    {w : Vecs y D.q} (hfr : IsFramed U τ βF y v w) : ∃ r, r ≠ 0 ∧ IsGen Z τ a b y v w r := by
  obtain ⟨h0, c₁, c₂, α₀, κ₀, v₀, w₀, r₀, f₁, f₂, ea₀, eb₀, hv₀, hw₀, hfr₀, hr₀, hne⟩ :=
    exists_chart Z τ a b hβ hτ hg βF y hfr.1 hfr.2.1
  have : ∀ i, ∃ cf, IsComb cf v₀ (v i) := fun i => (hfr₀.2.2.1.2 _ (hfr.2.2.1.1 i)).exists
  choose A hA using this
  have : ∀ i, ∃ cf, IsComb cf w₀ (w i) := fun i => (hfr₀.2.2.2.2 _ (hfr.2.2.2.1 i)).exists
  choose B hB using this
  have dA : (Matrix.of A).det ≠ 0 := frame_det hfr₀.2.2.1 hfr.2.2.1 hA
  have dB : (Matrix.of B).det ≠ 0 := frame_det hfr₀.2.2.2 hfr.2.2.2 hB
  refine ⟨r₀ * (Matrix.of B).det / (Matrix.of A).det, div_ne_zero (mul_ne_zero hne dB) dA, v₀, w₀, r₀, Matrix.of A,
    Matrix.of B, ⟨βF, c₁, c₂, α₀, κ₀, hfr₀, ea₀, eb₀, hv₀, hw₀, hr₀⟩, hA, hB, dA, ?_⟩
  field_simp
end GlobalTheory.CompanionTheory.Ar.Flat.Rep
