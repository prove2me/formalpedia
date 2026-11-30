-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Sandwich.exists_eigen_op
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T10:03:05.952235+00:00
-- url     : https://prove2.me/submissions/a60b702b-3a2c-4e63-b64d-a775160e9467

import Mathlib
import Definitions.hex_f1.hex_68.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SlopeBoundSt
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f2.hex_e2.Def_Development_AbelianVarietyTheory_PublishedTheorems_SemiabelianTori_GeometricallyConnectedSplitTorusAff
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_12.hex_63.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StalkClosedPointToGermTop
import Definitions.hex_97.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeVectorBundleOfSmoothStatement
import Definitions.hex_54.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagLabelBasesExist
import Theorems.hex_ec.hex_87.Thm_GlobalTheory_CompanionTheory_Ar_Sandwich_scal_apply
import Theorems.hex_18.hex_72.Thm_GlobalTheory_CompanionTheory_Ar_Sandwich_exists_product
import Theorems.hex_4e.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_Extends_add
import Theorems.hex_92.hex_8d.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_Extends_smul
import Theorems.hex_05.hex_4b.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_ValAt_add
import Theorems.hex_84.hex_93.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_ValAt_smul
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_da.hex_97.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_smul
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_86.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_smul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sandwich
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open Polynomial
variable {E : Type} [Field E] [NumberField E] {Ω : Type} [Field Ω] {V : Type} [AddCommGroup V] [Module Ω V]
namespace GlobalTheory.CompanionTheory.Ar.Sandwich
theorem _root_.solution [CharZero Ω] (ρ : 𝓞 E →+* Module.End Ω V) (σ : 𝓞 E →+* Ω) :
    ∃ D : ℕ, 0 < D ∧ ∃ T ∈ opRing ρ σ, (∀ v, T v ∈ eigSp ρ σ) ∧ ∀ v ∈ eigSp ρ σ, T v = (D : Ω) • v := by
  classical
  obtain ⟨W, hW⟩ := (Module.Finite.fg_top : (⊤ : Submodule ℤ (𝓞 E)).FG)
  obtain ⟨T, hT, x, hx, h1, h2⟩ := exists_product ρ σ W
  have hall : ∀ y, (ρ y - scal V σ y) * T = 0 := by
    intro y
    have hy : y ∈ Submodule.span ℤ (W : Set (𝓞 E)) := hW ▸ Submodule.mem_top
    induction hy using Submodule.span_induction with
    | mem w hw => exact h1 w hw
    | zero => simp
    | add a b _ _ ha hb =>
      have : ρ (a + b) - scal V σ (a + b) = (ρ a - scal V σ a) + (ρ b - scal V σ b) := by
        rw [map_add, map_add]; abel
      rw [this, add_mul, ha, hb, add_zero]
    | smul n a _ ha =>
      have : ρ (n • a) - scal V σ (n • a) = n • (ρ a - scal V σ a) := by
        rw [map_zsmul, map_zsmul, smul_sub]
      rw [this, smul_mul_assoc, ha, smul_zero]
  have hn : Ideal.absNorm (Ideal.span {x}) ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]; exact hx
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 (Ideal.absNorm_mem (Ideal.span {x}))
  refine ⟨_, Nat.pos_of_ne_zero hn, scal V σ y * T, Subring.mul_mem _ (Subring.subset_closure (Or.inr ⟨_, rfl⟩)) hT, ?_, ?_⟩
  · intro v
    refine (Submodule.mem_iInf _).2 fun a => ?_
    have h3 : ((ρ a - scal V σ a) * T) v = 0 := by rw [hall a]; rfl
    simp only [Module.End.mul_apply, LinearMap.sub_apply, scal_apply] at h3
    simp only [LinearMap.mem_ker, Module.End.mul_apply, LinearMap.sub_apply, scal_apply, LinearMap.smul_apply,
      LinearMap.id_apply, map_smul]
    rw [sub_eq_zero.1 h3, sub_self, smul_zero]
  · intro v hv
    rw [Module.End.mul_apply, h2 v hv, scal_apply, ← mul_smul, ← map_mul, hy]
    simp
end GlobalTheory.CompanionTheory.Ar.Sandwich
