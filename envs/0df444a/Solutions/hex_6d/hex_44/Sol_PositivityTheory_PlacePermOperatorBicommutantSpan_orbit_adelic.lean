-- Prove2me | solution 1 for PositivityTheory.PlacePermOperatorBicommutantSpan.orbit_adelic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:22:50.594133+00:00
-- url     : https://prove2.me/submissions/518cb7e2-f29b-493d-9b70-2e733fa95909

import Definitions.hex_7c.hex_6c.Def_Development_WeilBound_CoreStatements_ThetaDilations_SqPosOfNe
import Definitions.hex_46.hex_a1.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FiniteAdeleTopologyStatement
import Definitions.hex_0f.hex_91.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicHaarMeasureScalingStatement
import Definitions.hex_01.hex_40.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicHaarMeasureLinearChangeStatement
import Definitions.hex_2e.hex_fe.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_WeilRepresentationQuadraticDatumStatement
import Definitions.hex_ad.hex_eb.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_IwasawaDecompositionAdelicSL2Statement
import Definitions.hex_72.hex_8e.Def_Development_WeilBound_CoreStatements_ThetaDilations_OrbitAdelic
import Theorems.hex_14.hex_19.Thm_PositivityTheory_PlacePermOperatorBicommutantSpan_oh_mul
import Theorems.hex_fc.hex_24.Thm_PositivityTheory_PlacePermOperatorBicommutantSpan_oh_nat
import Theorems.hex_aa.hex_0c.Thm_PositivityTheory_PlacePermOperatorBicommutantSpan_co_LN
import Theorems.hex_dc.hex_85.Thm_PositivityTheory_PlacePermOperatorBicommutantSpan_LN_small
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_9a.hex_9f.Thm_GlobalTheory_CompanionTheory_SW_Core_SelfDual_oh_mul
import Theorems.hex_b4.hex_04.Thm_PositivityTheory_PlacePermOperatorBicommutantSpan_co_cpt
import Theorems.hex_a1.hex_3f.Thm_PositivityTheory_PlacePermOperatorBicommutantSpan_co_perp
import Theorems.hex_2b.hex_8f.Thm_PositivityTheory_PlacePermOperatorBicommutantSpan_orbit_bd
import Theorems.hex_c6.hex_1d.Thm_PositivityTheory_PlacePermOperatorBicommutantSpan_sb_level


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology GlobalTheory.CompanionTheory.SW.Core
open scoped ENNReal NNReal MatrixGroups
noncomputable section
open PositivityTheory PositivityTheory.PlacePermOperatorBicommutantSpan
variable {F : Type} [Field F] [NumberField F] {ι : Type} [Fintype ι]
namespace PositivityTheory.PlacePermOperatorBicommutantSpan
theorem _root_.solution [MeasurableSpace (A F)] {ψ : AddChar (A F) ℂ} {h : A F} {B : Matrix ι ι (A F)}
    {μ : Measure (ι → A F)} (H : NAQuad ψ h B μ) {φ : (ι → A F) → ℂ} (hφ : SB φ) :
    ∃ (L' : AddSubgroup (ι → A F)) (s : Finset (ι → A F)) (C : ℝ), CO L' ∧ ∀ k : SL(2, A F), (∀ i j, k i j ∈ Oh F) →
      ∀ T, Impl ψ h B μ k T → (∀ u, ‖T φ u‖ ≤ C) ∧
        ∃ c : (ι → A F) → ℂ, (∀ a, ‖c a‖ ≤ C) ∧ T φ = ∑ a ∈ s, c a • ind a L' := by
  have hD := H.2.2.2.2.2
  obtain ⟨L, L', hL, hL', -, h0, hinv⟩ := sb_level hD hφ
  obtain ⟨L₂, hL₂, hK⟩ := co_cpt hD ((co_LN (F := F) (ι := ι) one_pos).1.image (continuous_const_smul h))
  obtain ⟨N, hN, hsub⟩ := LN_small (((hL'.2.inter (co_perp hD hL).2).inter (co_perp hD hL₂).2).mem_nhds
    ⟨⟨L'.zero_mem, (perpG hD L).zero_mem⟩, (perpG hD L₂).zero_mem⟩)
  refine orbit_bd H (Oh F) (co_LN hN) (fun a ha x hx i => ?_) hφ fun x hx y hy => funext fun u => ?_
  · obtain ⟨y, hy, e⟩ := hx i
    exact ⟨a * y, oh_mul ha hy, by rw [Pi.smul_apply, e, smul_eq_mul, mul_left_comm]⟩
  · have h1 : chiB ψ B (h • x) y = 1 := (hsub hy).2 _ (hK ⟨x, fun i => by
      obtain ⟨z, hz, e⟩ := hx i
      exact ⟨N * z, oh_mul (oh_nat N) hz, by rw [e, Nat.cast_one, one_mul]⟩, rfl⟩)
    rw [chiB, smul_dotProduct, smul_eq_mul] at h1
    rw [Heisenberg₂, hinv u x (hsub hx).1.1, AddChar.map_add_eq_mul, h1, mul_one]
    by_cases hu : u ∈ L
    · rw [show ψ (u ⬝ᵥ (B *ᵥ y)) = 1 from (hsub hy).1.2 u hu, one_mul]
    · rw [h0 u hu, mul_zero]
end PositivityTheory.PlacePermOperatorBicommutantSpan
