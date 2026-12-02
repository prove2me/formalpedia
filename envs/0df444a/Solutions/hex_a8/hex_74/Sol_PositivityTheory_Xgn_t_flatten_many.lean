-- Prove2me | solution 1 for PositivityTheory.Xgn.t_flatten_many
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T18:06:53.441144+00:00
-- url     : https://prove2.me/submissions/d434d9ef-06d7-4273-b451-d17ce957a347

import Mathlib
import Definitions.hex_88.hex_8c.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsLatticeFamily
import Definitions.hex_53.hex_d7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_BundleChernComparison
import Definitions.hex_49.hex_fd.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XChartNoethFrac
import Definitions.hex_34.hex_01.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XCoherentGens
import Definitions.hex_15.hex_43.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_X_join_model
import Definitions.hex_07.hex_d8.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XFlattenMany
import Theorems.hex_5d.hex_04.Thm_PositivityTheory_Xgn_A_flatten_many_locFree_of_minor
import Theorems.hex_47.hex_af.Thm_PositivityTheory_Xgn_A_flatten_many_exists_minor
import Theorems.hex_06.hex_e4.Thm_PositivityTheory_Xgn_A_flatten_many_span_top
import Theorems.hex_4d.hex_37.Thm_PositivityTheory_Xgn_A_chart_noeth_frac_ratio_eq
import Theorems.hex_8f.hex_63.Thm_PositivityTheory_Xgn_t_chart_noeth_frac
import Theorems.hex_6a.hex_47.Thm_PositivityTheory_Xgn_t_coherent_gens
import Theorems.hex_ed.hex_ab.Thm_PositivityTheory_Xgn_t_join_model


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.CompanionTheory.Ar.Num GroundTheory.Heights₂.Heights.NumbersDVR
open ReciprocityTheory.ChartRestriction.G.Geo (ChartBundle chartRing)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg mcIdeal chartMon joinCoord bcCoord pullDeg restrictChart fnField ck rootNum SameGeneric LatLE IsPull IsPullBC)
open PositivityTheory.Xgn.A_flatten_many
namespace PositivityTheory.Xgn
theorem _root_.solution : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (Ω : Type) [Field Ω] [Algebra O Ω] (K : Type) [Fintype K] [DecidableEq K] (ι : K → Type) [∀ k, Fintype (ι k)] (x : (Σ k, ι k) → Ω) (d : ℕ), GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles.IsModelOver O (mcIdeal O x) d → fnField O x = ⊤ → ∀ (I : Type) [Fintype I] (N : I → ℕ) (V : I → Type) [∀ j, AddCommGroup (V j)] [∀ j, Module Ω (V j)] (Γ : ∀ j, (∀ k, ι k) → AddSubgroup (V j)), (∀ j, Module.finrank Ω (V j) = N j ∧ IsLatFamily O x (Γ j) ∧ ∀ c, mseg x c ≠ 0 → ∃ S : Finset (V j), Γ j c = spanOver (chartRing O (mseg x) c) (S : Set (V j)) ∧ Submodule.span Ω (S : Set (V j)) = ⊤) → ∃ (K' : Type) (_ : Fintype K') (_ : DecidableEq K') (ι' : K' → Type) (_ : ∀ k, Fintype (ι' k)) (z : (Σ k, ι' k) → Ω), GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles.IsModelOver O (mcIdeal O (joinCoord x z)) d ∧ ∀ j c, mseg (joinCoord x z) c ≠ 0 → LocFree (chartRing O (mseg (joinCoord x z)) c) (N j) (spanOver (chartRing O (mseg (joinCoord x z)) c) (Γ j (restrictChart c) : Set (V j))) := by
  intro O _ _ _ Ω _ _ K _ _ ι _ x d hM hF I _ N V _ _ Γ hΓ
  classical
  have hjoin : ∀ (K' : Type) [Fintype K'] [DecidableEq K'] (ι' : K' → Type) [∀ k, Fintype (ι' k)]
      (z : (Σ k, ι' k) → Ω), (∀ k, ∃ i, z ⟨k, i⟩ ≠ 0) →
      GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles.IsModelOver O (mcIdeal O (joinCoord x z)) d := by
    intro K' _ _ ι' _ z hz
    refine PositivityTheory.Xgn.t_join_model O Ω K ι x d 0 hM K' ι' z hz Fin.elim0
      algebraicIndependent_empty_type (fun i => i.elim0) fun v _ => ?_
    have hv : v ∈ fnField O x := hF ▸ Subfield.mem_top v
    exact isAlgebraic_algebraMap
      (⟨v, IntermediateField.algebraMap_mem _ (⟨v, hv⟩ : fnField O x)⟩ :
        IntermediateField.adjoin (fnField O x) (Set.range (Fin.elim0 : Fin 0 → Ω)))
  have hch := (PositivityTheory.Xgn.t_chart_noeth_frac O Ω K ι x).2.2
  by_cases h0 : ∃ c₀, mseg x c₀ ≠ 0
  · obtain ⟨c₀, hc₀⟩ := h0
    have hg : ∀ j, ∃ (a : K → ℤ) (M : ℕ) (v : Fin M → V j) (B : Module.Basis (Fin (N j)) Ω (V j)),
        (∃ J : Fin (N j) → Fin M, B.det (v ∘ J) ≠ 0) ∧ ∀ c, mseg x c ≠ 0 →
          Γ j c = spanOver (chartRing O (mseg x) c) (Set.range fun l => (chartMon x c a)⁻¹ • v l) := by
      intro j
      obtain ⟨h1, h2, h3⟩ := hΓ j
      obtain ⟨a, ha⟩ := PositivityTheory.Xgn.t_coherent_gens O Ω K ι x (V j) (Γ j) h2
        fun c hc => (h3 c hc).imp fun _ h => h.1
      obtain ⟨M, v, hv⟩ := ha a le_rfl
      obtain ⟨S, hS, hS'⟩ := h3 c₀ hc₀
      obtain ⟨B, J, hJ⟩ := exists_minor h1 v (span_top _ _ hS' v _ (hS.symm.trans (hv c₀ hc₀)))
      exact ⟨a, M, v, B, ⟨J, hJ⟩, hv⟩
    choose a M v B hJ hv using hg
    let ι' : I → Type := fun j => Fin (N j) → Fin (M j)
    let z : (Σ j, ι' j) → Ω := fun q => (B q.1).det (v q.1 ∘ q.2)
    refine ⟨I, inferInstance, inferInstance, ι', inferInstance, z, hjoin I ι' z hJ, fun j c hc => ?_⟩
    obtain ⟨hc1, hle⟩ := (hch I ι' z).2 c hc
    rw [hv j _ hc1]
    have hk : ∀ k, x ⟨k, restrictChart c k⟩ ≠ 0 :=
      fun k => Finset.prod_ne_zero_iff.1 hc1 k (Finset.mem_univ k)
    refine locFree_of_minor _ _ hle (B j) (v j) _ (inv_ne_zero ?_) (c (.inr j))
      (Finset.prod_ne_zero_iff.1 hc (.inr j) (Finset.mem_univ _)) fun J => ?_
    · exact Finset.prod_ne_zero_iff.2 fun k _ => zpow_ne_zero _ (hk k)
    · have h := PositivityTheory.Xgn.A_chart_noeth_frac.ratio_eq (joinCoord x z) c hc (.inr j) J
      change joinCoord x z ⟨.inr j, J⟩ / joinCoord x z ⟨.inr j, c (.inr j)⟩ ∈ _
      rw [← h]
      exact ReciprocityTheory.ChartRestriction.G.Geo.div_mem_chartRing (o := O) _ _ _
  · let ι' : Empty → Type := fun _ => Empty
    let z : (Σ k, ι' k) → Ω := fun _ => 0
    refine ⟨Empty, inferInstance, inferInstance, ι', inferInstance, z, hjoin Empty ι' z (fun k => k.elim),
      fun j c hc => ?_⟩
    exact absurd ⟨_, ((hch Empty ι' z).2 c hc).1⟩ h0
end PositivityTheory.Xgn
