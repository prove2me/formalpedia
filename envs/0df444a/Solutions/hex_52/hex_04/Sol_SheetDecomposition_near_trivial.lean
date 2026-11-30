-- Prove2me | solution 1 for SheetDecomposition.near_trivial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:51:59.748443+00:00
-- url     : https://prove2.me/submissions/582d65a2-839c-42db-b41b-ed94a2402596

import Definitions.hex_73.hex_89.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsFundSet
import Definitions.hex_a3.hex_45.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ContinuousHermitianMatrixFamily
import Definitions.hex_fa.hex_58.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsometryPreservesHermitianAndAction
import Definitions.hex_53.hex_50.Def_Development_WeilBound_CoreStatements_VolumeEquality_LocInjA
import Theorems.hex_5f.hex_61.Thm_SheetDecomposition_rigid_of_congr
import Theorems.hex_4a.hex_0a.Thm_SheetDecomposition_reForm_pos
import Theorems.hex_df.hex_c7.Thm_SheetDecomposition_reForm_cont
import Theorems.hex_1a.hex_ef.Thm_SheetDecomposition_short_finite
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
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
open SheetDecomposition
open NumberField Matrix Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {g : ℕ} {Λ : Type} [AddCommGroup Λ] [Module (𝓞 E) Λ]
namespace SheetDecomposition
theorem _root_.solution {X : Type} [TopologicalSpace X] (R : X → RiemLat E g Λ) (hP : ∀ v, Continuous fun x => (R x).P v)
    (hH : Continuous fun x => (R x).Hm) (x₀ : X) (M : ℕ) (hM : 3 ≤ M) :
    ∀ᶠ p : X × X in 𝓝 (x₀, x₀), ∀ γ : Λ ≃ₗ[𝓞 E] Λ, (∀ v, ∃ e, γ v = v + M • e) →
      (∀ u v, reForm (R p.2) (γ u) (γ v) = reForm (R p.1) u v) → γ = 1 := by
  have := (R x₀).free
  have := (R x₀).fin
  let b := Module.finBasisOfFinrankEq ℤ Λ (R x₀).rank
  obtain ⟨C, hC⟩ := Finite.exists_le fun i => reForm (R x₀) (b i) (b i)
  obtain ⟨S, hS, hS'⟩ := short_finite R hP hH x₀ (C + 1)
  have h1 : ∀ᶠ x in 𝓝 x₀, ∀ i, reForm (R x) (b i) (b i) < C + 1 :=
    eventually_all.2 fun i => (isOpen_lt (reForm_cont R hP hH _ _) continuous_const).mem_nhds
      (lt_of_le_of_lt (hC i) (lt_add_one C))
  let G : Set (Λ ≃ₗ[𝓞 E] Λ) := (fun γ i => γ (b i)) ⁻¹' {f | ∀ i, f i ∈ S}
  have hG : G.Finite := (Set.Finite.pi' fun _ => hS).preimage fun γ _ γ' _ h => by
    ext v
    rw [← b.sum_equivFun v]
    simp only [map_sum, map_zsmul]
    exact Finset.sum_congr rfl fun i _ => by rw [show γ (b i) = γ' (b i) from congrFun h i]
  have h2 : ∀ᶠ p : X × X in 𝓝 (x₀, x₀), ∀ γ ∈ G, (∀ v, ∃ e, γ v = v + M • e) →
      (∀ u v, reForm (R p.2) (γ u) (γ v) = reForm (R p.1) u v) → γ = 1 := by
    refine (eventually_all_finite hG).2 fun γ _ => ?_
    by_cases h : ∀ u v, reForm (R x₀) (γ u) (γ v) = reForm (R x₀) u v
    · refine Eventually.of_forall fun p hγ _ => ?_
      ext v
      refine rigid_of_congr (reForm (R x₀)) (reForm_pos _) (fun C' => ?_) γ.toLinearMap.toAddMonoidHom h M hM hγ v
      obtain ⟨S', hS₁, hS₂⟩ := short_finite R hP hH x₀ C'
      exact hS₁.subset hS₂.self_of_nhds
    · push Not at h
      obtain ⟨u, v, huv⟩ := h
      have : ∀ᶠ p : X × X in 𝓝 (x₀, x₀), reForm (R p.2) (γ u) (γ v) ≠ reForm (R p.1) u v :=
        (isOpen_ne_fun ((reForm_cont R hP hH _ _).comp continuous_snd)
          ((reForm_cont R hP hH _ _).comp continuous_fst)).mem_nhds huv
      filter_upwards [this] with p hp _ h using absurd (h u v) hp
  have h3 := (continuous_fst.tendsto (x₀, x₀)).eventually h1
  have h4 := (continuous_snd.tendsto (x₀, x₀)).eventually hS'
  filter_upwards [h2, h3, h4] with p a2 a3 a4 γ hγ h
  exact a2 γ (fun i => a4 _ ((h _ _).trans_le (a3 i).le)) hγ h
end SheetDecomposition
