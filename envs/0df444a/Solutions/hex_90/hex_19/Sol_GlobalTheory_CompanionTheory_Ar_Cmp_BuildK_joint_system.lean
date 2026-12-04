-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cmp.BuildK.joint_system
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T14:13:27.870161+00:00
-- url     : https://prove2.me/submissions/11de0a40-57be-4df6-9dff-341f2fe9480a

import Mathlib
import Definitions.hex_84.hex_e1.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CmpSt
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_d7.hex_62.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Proportional
import Definitions.hex_7d.hex_bb.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_DegreeInhab
import Definitions.hex_b9.hex_67.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BlockExtensionArithVar
import Definitions.hex_8e.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LineIsomorphismGroupoidLawsStatement
import Definitions.hex_a6.hex_85.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LineIsomorphismDefectFunctionStatement
import Definitions.hex_fd.hex_57.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BlockJoinInclusionsCompatStatement
import Definitions.hex_0f.hex_69.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BlockPullbackHermLineStatement
import Definitions.hex_e8.hex_ec.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_RCombine
import Definitions.hex_15.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogResolutionCoversComplexPointsStatement
import Definitions.hex_14.hex_58.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_DenseNonvan
import Definitions.hex_02.hex_08.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_CmpBuild
import Theorems.hex_f1.hex_70.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_BuildK_isMultiHomog_rename
import Theorems.hex_c0.hex_9c.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_BuildK_isMultiHomog_mul
import Theorems.hex_05.hex_46.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_BuildK_exists_bdry_form
import Theorems.hex_f6.hex_ba.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_BuildK_assemble
import Theorems.hex_a6.hex_be.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_Good_exists_good_model
import Theorems.hex_e0.hex_84.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_SncRes_Dehom_isMultiHomog_mul
import Theorems.hex_e7.hex_9f.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_SncRes_Dict_isMultiHomog_mul
import Theorems.hex_5f.hex_9e.Thm_GlobalTheory_CompanionTheory_Ar_PB_Inputs_pullback
import Theorems.hex_d7.hex_04.Thm_GlobalTheory_T_block_join_inclusions_compat
import Theorems.hex_35.hex_29.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_isMultiHomog_rename_fd9a6cb3fd55
import Theorems.hex_21.hex_41.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_isMultiHomog_mul_0d39b8f19b1f


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Cmp.BuildK
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.PB Filter Topology
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap pullDeg)
namespace GlobalTheory.CompanionTheory.Ar.Cmp.BuildK
theorem _root_.solution : Inputs → ReciprocityTheory.ChartRestriction.G.Geo.ResK.ResKStatement → ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (K₁ : Type) [Fintype K₁] (ι₁ : K₁ → Type) [∀ k, Fintype (ι₁ k)] (K₂ : Type) [Fintype K₂] (ι₂ : K₂ → Type) [∀ k, Fintype (ι₂ k)] (κ₁ : K₁ → K) (v₁ : (Σ k, ι₁ k) → Σ k, ι k) (κ₂ : K₂ → K) (v₂ : (Σ k, ι₂ k) → Σ k, ι k) (Ω : Type) [Field Ω] [CharZero Ω] (y : (Σ k, ι k) → Ω) (D : ℕ) (σ : Type) [Fintype σ] (S₁ S₂ : AnSys D σ) (Re₁ : Realis S₁ (mCoordIdeal (y ∘ v₁))) (Re₂ : Realis S₂ (mCoordIdeal (y ∘ v₂))) (β : MRing ι) (b : K → ℕ), IsBlockMap κ₁ v₁ → IsBlockMap κ₂ v₂ → IsArithVar (mCoordIdeal y) (D + 1) → IsMultiHomog β b → β ∉ mCoordIdeal y → AlgOver Re₁ → AlgOver Re₂ → (∀ a, SameSing Re₁ Re₂ (mCoordIdeal y) κ₁ v₁ κ₂ v₂ β a a) → ∃ (K' : Type) (_ : Fintype K') (ι' : K' → Type) (_ : ∀ k, Fintype (ι' k)) (κ : K → K') (v : (Σ k, ι k) → Σ k, ι' k) (y' : (Σ k, ι' k) → Ω) (S : AnSys D (σ ⊕ σ)) (Re : Realis S (mCoordIdeal y')) (f g : σ → MRing ι') (d : σ → S.X → ℝ), IsBlockMap κ v ∧ y' ∘ v = y ∧ blockFnField y' = blockFnField y ∧ Re.deg = 1 ∧ S.t₀ ≤ S₁.t₀ ∧ S.t₀ ≤ S₂.t₀ ∧ (∀ a t, IsPullHerm (κ ∘ κ₁) (v ∘ v₁) (Re₁.line a t) (Re.line (Sum.inl a) t) ∧ IsPullHerm (κ ∘ κ₂) (v ∘ v₂) (Re₂.line a t) (Re.line (Sum.inr a) t)) ∧ (∀ a, IsLineIso (mCoordIdeal y') (Re.ref (Sum.inl a)).a (Re.ref (Sum.inr a)).a (f a) (g a)) ∧ (∀ a, S.A.Smooth (d a)) ∧ (∀ a, ∀ x ∈ S.open', S.ph (Sum.inl a) x = S.ph (Sum.inr a) x + d a x) ∧ ∀ a x, ∀ u w : MRing ι', u * f a - w * g a ∈ mCoordIdeal y' → evC (Re.R.lift x x) u ≠ 0 → d a (Re.π x) = Real.log (‖evC (Re.R.lift x x) w‖ / ‖evC (Re.R.lift x x) u‖ * (Re.ref (Sum.inr a)).h (Re.R.lift x x) / (Re.ref (Sum.inl a)).h (Re.R.lift x x)) := by
  intro hI hK K _ ι _ K₁ _ ι₁ _ K₂ _ ι₂ _ κ₁ v₁ κ₂ v₂ Ω _ _ y D σ _ S₁ S₂ Re₁ Re₂ β b hb₁ hb₂ har hβ hβn alg₁ alg₂ hS
  obtain ⟨γ₁, c₁, hγ₁, hγn₁, hz₁⟩ := exists_bdry_form Re₁ alg₁
  obtain ⟨γ₂, c₂, hγ₂, hγn₂, hz₂⟩ := exists_bdry_form Re₂ alg₂
  have hjb := GlobalTheory.T.block_join_inclusions_compat
  have hprime : (mCoordIdeal y).IsPrime := har.2.1.1
  have hn₁ : rename v₁ γ₁ ∉ mCoordIdeal y := fun h => hγn₁ (by
    rw [← hjb.2.1 K₁ ι₁ K ι κ₁ v₁ Ω y hb₁]
    exact h)
  have hn₂ : rename v₂ γ₂ ∉ mCoordIdeal y := fun h => hγn₂ (by
    rw [← hjb.2.1 K₂ ι₂ K ι κ₂ v₂ Ω y hb₂]
    exact h)
  have hBn : β * rename v₁ γ₁ * rename v₂ γ₂ ∉ mCoordIdeal y := fun h => by
    rcases hprime.mem_or_mem h with h | h
    · rcases hprime.mem_or_mem h with h | h
      exacts [hβn h, hn₁ h]
    · exact hn₂ h
  have hB := isMultiHomog_mul (isMultiHomog_mul hβ (isMultiHomog_rename hb₁ hγ₁)) (isMultiHomog_rename hb₂ hγ₂)
  obtain ⟨K', _, ι', _, κ, v, y', J, R, Amp, hb, hy, hfield, har', -, -, hpot, hpos, hbad⟩ :=
    GlobalTheory.CompanionTheory.Ar.Cmp.Good.exists_good_model hK K ι Ω y D _ _ har hB hBn
  obtain ⟨S, Re, f, g, d, h⟩ := assemble hI.pullback Re₁ Re₂ hb₁ hb₂ har alg₁ alg₂ hS hγ₁ hz₁ hγ₂ hz₂ rfl hB hBn
    R Amp hb hy har' hpot hpos hbad
  exact ⟨K', _, ι', _, κ, v, y', S, Re, f, g, d, hb, hy, hfield, h⟩
end GlobalTheory.CompanionTheory.Ar.Cmp.BuildK
