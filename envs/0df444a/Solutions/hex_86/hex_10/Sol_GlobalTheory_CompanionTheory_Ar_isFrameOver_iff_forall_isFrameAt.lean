-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.isFrameOver_iff_forall_isFrameAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:25:05.669981+00:00
-- url     : https://prove2.me/submissions/4373ed8c-bdc8-44df-898e-163873bad90d

import Mathlib
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_d7.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Metric
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_28.hex_74.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIffChartLocalization
import Definitions.hex_f6.hex_23.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GermGenPtInjectiveRangeRegAt
import Definitions.hex_52.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SegreChartBundle
import Theorems.hex_d2.hex_2e.Thm_GlobalTheory_CompanionTheory_Ar_TieFrame_unitAt_pow
import Theorems.hex_3f.hex_29.Thm_GlobalTheory_CompanionTheory_Ar_TieFrame_regAt_genPt
import Theorems.hex_73.hex_be.Thm_GlobalTheory_CompanionTheory_Ar_TieFrame_chart_le_regAt
import Theorems.hex_3c.hex_c3.Thm_GlobalTheory_CompanionTheory_Ar_TieFrame_exists_pow_mul_mem
import Theorems.hex_9a.hex_ec.Thm_GlobalTheory_CompanionTheory_Ar_TieFrame_mem_of_smul_mem
import Theorems.hex_fa.hex_f4.Thm_GlobalTheory_CompanionTheory_Ar_TieFrame_smul_mem_reg
import Theorems.hex_ac.hex_ef.Thm_GlobalTheory_CompanionTheory_Ar_TieFrame_coords_mem
import Theorems.hex_48.hex_ee.Thm_GlobalTheory_CompanionTheory_Ar_TieFrame_exists_pow_smul_mem
import Theorems.hex_c1.hex_6f.Thm_GlobalTheory_CompanionTheory_Ar_TieFrame_exists_uniform

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar
namespace GlobalTheory.CompanionTheory.Ar
theorem _root_.solution : ∀ (X : Scheme.{0}) (Ω : Type) [Field Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X) (K : Type) [Fintype K] (J : K → Type) [∀ k, Fintype (J k)] (y : (Σ k, J k) → Ω) (E : Type) [AddCommGroup E] [Module Ω E] (r : ℕ) (W : ChartBundle ℤ (GroundTheory.Heights₂.Heights.LowerBoundFree.segreCoord y) r E) (L : Lat ξ E), CoordTie ℤ ξ (GroundTheory.Heights₂.Heights.LowerBoundFree.segreCoord y) → L.IsVB r ⊤ → L.IsChartOf (GroundTheory.Heights₂.Heights.LowerBoundFree.segreCoord y) W.lat → ∀ (c : (k : K) → J k) (f : Ω) (b : Fin r → E), GroundTheory.Heights₂.Heights.LowerBoundFree.segreCoord y c ≠ 0 → f ∈ chartRing ℤ (GroundTheory.Heights₂.Heights.LowerBoundFree.segreCoord y) c → f ≠ 0 → (GroundTheory.Heights₂.Heights.LowerBoundFree.IsFrameOver y W c f b ↔ ∀ p : Cpt ξ, InChart ξ (GroundTheory.Heights₂.Heights.LowerBoundFree.segreCoord y) c p → unitAt ξ p f → L.IsFrameAt b p) := by
  intro X Ω _ ξ K _ J _ y E _ _ r W L hT hVB hch c f b hc hf hf0
  constructor
  · rintro ⟨-, -, -, hli, hb⟩ p hp hu
    refine ⟨hli, le_antisymm (fun e he => ?_) (Submodule.span_le.2 ?_)⟩
    · obtain ⟨s, -, hsu, hse⟩ := TieFrame.exists_uniform hT hVB hc hp he
      obtain ⟨a, ha, hsum⟩ := (hb (s • e)).1 ⟨0, by simpa using (hch c hc _).2 hse⟩
      refine TieFrame.mem_of_smul_mem _ hsu ?_
      rw [hsum]
      refine sum_mem fun q _ => TieFrame.smul_mem_reg _ ?_ (Submodule.subset_span ⟨q, rfl⟩)
      obtain ⟨n, hn⟩ := ha q
      have h1 : a q = (f⁻¹) ^ n * (f ^ n * a q) := by
        rw [← _root_.mul_assoc, ← mul_pow, inv_mul_cancel₀ hu.1, one_pow, _root_.one_mul]
      rw [h1]
      exact mul_mem (pow_mem hu.2.2 n) (TieFrame.chart_le_regAt hT hp hn)
    · rintro _ ⟨q, rfl⟩
      obtain ⟨n, hn⟩ := (hb (b q)).2 ⟨Pi.single q 1, fun q' => ⟨0, by
        rw [pow_zero, _root_.one_mul]
        by_cases h : q' = q
        · subst h; simp only [Pi.single_eq_same]; exact one_mem _
        · rw [Pi.single_eq_of_ne h]; exact zero_mem _⟩, by simp [Pi.single_apply]⟩
      exact TieFrame.mem_of_smul_mem _ (TieFrame.unitAt_pow hu n) ((hch c hc _).1 hn p hp)
  · intro hfr
    let p₀ : Cpt ξ := ⟨genPt ξ, specializes_rfl⟩
    have hreg : ∀ a : Ω, a ∈ regAt ξ p₀ := TieFrame.regAt_genPt hT.gen
    have hp₀ : InChart ξ (GroundTheory.Heights₂.Heights.LowerBoundFree.segreCoord y) c p₀ :=
      ⟨hc, fun c' => hreg _⟩
    have hu₀ : unitAt ξ p₀ f := ⟨hf0, hreg _, hreg _⟩
    have h₀ := hfr p₀ hp₀ hu₀
    refine ⟨hc, hf, hf0, h₀.1, fun e => ⟨?_, ?_⟩⟩
    · rintro ⟨n, hn⟩
      have heL : ∀ p : Cpt ξ, InChart ξ (GroundTheory.Heights₂.Heights.LowerBoundFree.segreCoord y) c p →
          unitAt ξ p f → e ∈ L p := fun p hp hu =>
        TieFrame.mem_of_smul_mem (L p) (TieFrame.unitAt_pow hu n) ((hch c hc _).1 hn p hp)
      have he0 : e ∈ Submodule.span (regAt ξ p₀) (Set.range b) := by
        rw [← h₀.2]
        exact heL p₀ hp₀ hu₀
      obtain ⟨a', ha'⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 he0
      have hsum : ∑ i, (a' i : Ω) • b i = e := by simpa [Subring.smul_def] using ha'
      refine ⟨fun q => (a' q : Ω), fun q => TieFrame.exists_pow_mul_mem hT hc hf fun p hp hu => ?_, hsum.symm⟩
      refine TieFrame.coords_mem (hfr p hp hu).1 (a := fun q => (a' q : Ω)) ?_ q
      rw [hsum, ← (hfr p hp hu).2]
      exact heL p hp hu
    · rintro ⟨a, ha, rfl⟩
      have hM : ∀ p : Cpt ξ, InChart ξ (GroundTheory.Heights₂.Heights.LowerBoundFree.segreCoord y) c p →
          unitAt ξ p f → ∑ q, a q • b q ∈ L p := fun p hp hu => by
        rw [(hfr p hp hu).2]
        refine sum_mem fun q _ => TieFrame.smul_mem_reg _ ?_ (Submodule.subset_span ⟨q, rfl⟩)
        obtain ⟨n, hn⟩ := ha q
        have h1 : a q = (f⁻¹) ^ n * (f ^ n * a q) := by
          rw [← _root_.mul_assoc, ← mul_pow, inv_mul_cancel₀ hu.1, one_pow, _root_.one_mul]
        rw [h1]
        exact mul_mem (pow_mem hu.2.2 n) (TieFrame.chart_le_regAt hT hp hn)
      obtain ⟨n, hn⟩ := TieFrame.exists_pow_smul_mem hT hVB hc hf hM
      exact ⟨n, (hch c hc _).2 hn⟩
end GlobalTheory.CompanionTheory.Ar
