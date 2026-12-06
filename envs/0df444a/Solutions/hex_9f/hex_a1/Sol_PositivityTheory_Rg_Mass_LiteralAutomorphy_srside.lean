-- Prove2me | solution 1 for PositivityTheory.Rg.Mass.LiteralAutomorphy.srside
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T00:23:34.225656+00:00
-- url     : https://prove2.me/submissions/ba918d52-148c-4594-966a-1bbd37bb1c64

import Definitions.hex_1a.hex_c3.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BinaryMassMeans_MeanVal
import Definitions.hex_41.hex_81.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanBinaryGramIntegralStatement
import Definitions.hex_a7.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanBinaryGramDensityStatement
import Definitions.hex_db.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalBinaryGramIntegralStatement
import Definitions.hex_5c.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalBinaryGramDensityStatement
import Definitions.hex_cc.hex_26.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BinaryMassMeans_SingleRowSide_Srside
import Theorems.hex_e9.hex_40.Thm_GlobalTheory_T_archimedean_binary_gram_density
import Theorems.hex_f1.hex_65.Thm_GlobalTheory_T_archimedean_binary_gram_integral
import Theorems.hex_a4.hex_aa.Thm_GlobalTheory_T_local_binary_gram_density
import Theorems.hex_62.hex_1d.Thm_GlobalTheory_T_local_binary_gram_integral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology Filter
open scoped TensorProduct ENNReal NNReal
noncomputable section
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Mass PositivityTheory.Rg.Mass.LiteralAutomorphy
open PositivityTheory.Rg.Mass
theorem solution : MeanVal → LocMass → RSide := by
  intro hMV hLM F E _ _ _ _ _ σ J d b li lam μ 𝓕 mi m hCM hJ hAn hli hlam hμ h𝓕 hmi hm θ hθ
  obtain ⟨C, hC⟩ := hLM F E σ J d b li lam μ 𝓕 mi m hCM hJ hAn hli hlam hμ h𝓕 hmi hm
  have hfin := Filter.eventually_cofinite.1 hC
  refine ⟨hfin.toFinset, fun S hS φ A hT => ?_⟩
  obtain ⟨hφc, hφs, hφ0, hφU, hAS, hAL⟩ := hT
  obtain ⟨hGc, hGs, hGl, hGi⟩ := GlobalTheory.T.archimedean_binary_gram_density F E σ hCM J hJ d b li hli mi hmi φ hφc hφs hφ0 hφU
  have hG0 : ∀ y : Ainf F, 0 ≤ ∫ X, φ X ∂(mi (hermScal (Ainf F) σ y)) := fun y => integral_nonneg fun X => hφ0 X
  have hP := fun v (hv : v ∉ S) => not_not.1 (fun h => hv (hS (hfin.mem_toFinset.2 h)))
  have key := hMV F hCM.1 θ hθ li lam hli hlam S (fun s => ∫ X, φ X ∂(mi (hermScal (Ainf F) σ s)))
    (fun v s => (m v (hermScal (Fv F v) σ s) (A v)).toReal) C hGc hGs hG0 (fun v y => ENNReal.toReal_nonneg)
    (fun v hv => by
      obtain ⟨h1, h2, h3⟩ := hAS v hv
      obtain ⟨c1, c2, -⟩ := GlobalTheory.T.local_binary_gram_integral F E σ hCM J hJ d b v (lam v) (hlam v) (m v) (hm v) (A v) h1 h2 h3
      exact ⟨c1, c2⟩)
    (fun v hv => by
      obtain ⟨p1, p2, p3⟩ := hP v hv
      obtain ⟨l1, l2⟩ := GlobalTheory.T.local_binary_gram_density F E σ hCM J hJ d b v (lam v) (hlam v) (m v) (hm v)
      simp only [hAL v hv]
      refine ⟨l1, fun s hs => ?_, p2, p3, l2⟩
      have hs0 : s ≠ 0 := fun h => hs (h ▸ (v.adicCompletionIntegers F).zero_mem)
      rw [p1 s hs hs0]
      rfl)
  beta_reduce at key
  have hlim : ENNReal.ofReal ((∫ y, (∫ X, φ X ∂(mi (hermScal (Ainf F) σ y))) ∂li) *
      ∏ v ∈ S, ∫ s, (m v (hermScal (Fv F v) σ s) (A v)).toReal ∂(lam v)) = vol b li lam S φ A := by
    rw [ENNReal.ofReal_mul (integral_nonneg fun s => hG0 s),
      ENNReal.ofReal_prod_of_nonneg (fun v _ => integral_nonneg fun s => ENNReal.toReal_nonneg), hGi]
    unfold vol
    congr 1
    refine Finset.prod_congr rfl fun v hv => ?_
    obtain ⟨h1, h2, h3⟩ := hAS v hv
    exact (GlobalTheory.T.local_binary_gram_integral F E σ hCM J hJ d b v (lam v) (hlam v) (m v) (hm v) (A v) h1 h2 h3).2.2
  rw [hlim] at key
  have hsq : Tendsto (fun ε : ℝ => ε ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h0 : Tendsto (fun ε : ℝ => ε ^ 2) (𝓝 0) (𝓝 ((0 : ℝ) ^ 2)) := (continuous_pow 2).tendsto 0
      simpa using h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : (0 : ℝ) < ε) using Set.mem_Ioi.2 (pow_pos hε 2)
  refine (key.comp hsq).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : (0 : ℝ) < ε)
  simp only [Function.comp_apply]
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun β => ?_
  have h1 := GlobalTheory.T.archimedean_binary_gram_integral F E σ hCM J hJ d b li hli mi hmi θ hθ ε hε (algebraMap F (Ainf F) β.1) φ hφc
  rw [← mul_assoc, h1, hGl, mul_assoc, ← ENNReal.ofReal_mul (hG0 _), map_pow]
