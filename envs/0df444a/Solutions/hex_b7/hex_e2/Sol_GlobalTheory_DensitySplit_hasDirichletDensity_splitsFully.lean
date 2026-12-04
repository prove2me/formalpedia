-- Prove2me | solution 1 for GlobalTheory.DensitySplit.hasDirichletDensity_splitsFully
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T06:36:58.151839+00:00
-- url     : https://prove2.me/submissions/444f9440-56db-4171-892f-1256af175025

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_a0.hex_c0.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_TrivialOfDensityOne
import Definitions.hex_72.hex_8b.Def_GroundTheory_GlobalFields_TateThesis_DegreeOneDensity
import Definitions.hex_08.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullySplitPrimesDensityOne
import Theorems.hex_f5.hex_b6.Thm_GlobalTheory_DensitySplit_finite_under_mem
import Theorems.hex_81.hex_01.Thm_GlobalTheory_DensitySplit_ncard_primesOver_int
import Theorems.hex_5f.hex_2e.Thm_GlobalTheory_DensitySplit_hasDirichletDensity_one_of_subset
import Theorems.hex_b1.hex_96.Thm_GroundTheory_Global_hasDirichletDensity_iff_of_subset_of_isBoundedUnder
import Theorems.hex_57.hex_f1.Thm_GroundTheory_Global_hasDirichletDensity_primesAbove_iff
import Theorems.hex_ff.hex_36.Thm_GroundTheory_Global_hasDirichletDensity_setOf_splitsCompletely
import Theorems.hex_11.hex_b2.Thm_GroundTheory_Global_isBoundedUnder_primeIdealZetaSum_of_finite


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.DensitySplit
open Filter Topology Set GroundTheory.Global
namespace GlobalTheory.DensitySplit
theorem _root_.solution (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] (hG : IsGalois ℚ E) (T : Finset (HeightOneSpectrum (𝓞 F))) :
    NumberField.Set.HasDirichletDensity {w : HeightOneSpectrum (𝓞 E) | w.under (𝓞 F) ∉ T ∧
      GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.SplitsFully E (w.under (𝓞 F))} 1 := by
  set Spl := {v : HeightOneSpectrum (𝓞 ℚ) | SplitsCompletely E v}
  have hT : ∀ v ∈ Spl, SplitsCompletely E v := fun v hv => hv
  have hn : (Module.finrank ℚ E : ℝ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := E)).ne'
  have h1 : (primesAbove E Spl).HasDirichletDensity 1 := by
    have := (hasDirichletDensity_primesAbove_iff hT _).mpr
      (hasDirichletDensity_setOf_splitsCompletely ℚ E)
    rwa [mul_one_div_cancel hn] at this
  set Bad := {w : HeightOneSpectrum (𝓞 E) | w.under (𝓞 F) ∈ T}
  have h2 : (primesAbove E Spl \ Bad).HasDirichletDensity 1 := by
    refine (hasDirichletDensity_iff_of_subset_of_isBoundedUnder diff_subset
      (isBoundedUnder_primeIdealZetaSum_of_finite ((finite_under_mem (E := E) T).subset ?_)) 1).mpr h1
    intro w hw
    by_contra h
    exact hw.2 ⟨hw.1, h⟩
  refine hasDirichletDensity_one_of_subset ?_ h2
  rintro w ⟨hw, hbad⟩
  refine ⟨hbad, ?_⟩
  unfold GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.SplitsFully
  have : (w.under (𝓞 F)).asIdeal.under ℤ = w.asIdeal.under ℤ := Ideal.under_under w.asIdeal
  rw [this]
  exact ncard_primesOver_int w hw
end GlobalTheory.DensitySplit
