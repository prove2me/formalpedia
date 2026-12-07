-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.MajHeightK.finPart_le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:14:06.063565+00:00
-- url     : https://prove2.me/submissions/82585edf-41c0-45ba-8a91-5607dfadafd3

import Mathlib
import Definitions.hex_e2.hex_68.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteAdelicGaussians_UpperRightUnipotentInvariance
import Definitions.hex_ba.hex_80.Def_GroundTheory_AutomorphicForms_ReductionFinite
import Definitions.hex_68.hex_ce.Def_GroundTheory_AutomorphicForms_ReductionMahler
import Definitions.hex_ce.hex_34.Def_GroundTheory_GlobalFields_TateThesis_AdelePoissonUniform
import Definitions.hex_df.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ImaginaryQuadraticAdelicNormBound
import Theorems.hex_66.hex_0c.Thm_GlobalTheory_CompanionTheory_MajHeightK_norm_coe_le_one
import Theorems.hex_6c.hex_9b.Thm_GroundTheory_Automorphic_Reduction_finComp_ratVec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.GA
open scoped NumberField.AdeleRing Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MajHeightK
variable {K : Type} [Field K] [NumberField K]
namespace GlobalTheory.CompanionTheory.MajHeightK
theorem _root_.solution (y : Fin 3 → K) (hy : ∀ i, ∃ a : 𝓞 K, (a : K) = y i) :
    ∏ᶠ v : HeightOneSpectrum (𝓞 K), ‖Reduction.finComp v (Reduction.ratVec y)‖ ≤ 1 := by
  have := finprod_induction (f := fun v : HeightOneSpectrum (𝓞 K) =>
      ‖Reduction.finComp v (Reduction.ratVec y)‖) (fun x : ℝ => 0 ≤ x ∧ x ≤ 1)
    ⟨zero_le_one, le_rfl⟩
    (fun a b ha hb => ⟨mul_nonneg ha.1 hb.1, mul_le_one₀ ha.2 hb.1 hb.2⟩)
    (fun v => ⟨norm_nonneg _, (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
      obtain ⟨a, ha⟩ := hy i
      have h := norm_coe_le_one v a
      rw [Reduction.finComp_ratVec] at h
      rw [Reduction.finComp_ratVec, ← ha]
      exact h⟩)
  exact this.2
end GlobalTheory.CompanionTheory.MajHeightK
