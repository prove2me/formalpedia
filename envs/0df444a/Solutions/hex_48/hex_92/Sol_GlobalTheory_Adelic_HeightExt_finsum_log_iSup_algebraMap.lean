-- Prove2me | solution 1 for GlobalTheory.Adelic.HeightExt.finsum_log_iSup_algebraMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T02:01:44.971005+00:00
-- url     : https://prove2.me/submissions/79cb27ba-e38b-4a5a-a359-39bb00d0f347

import Mathlib
import Definitions.hex_dd.hex_99.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHeightIffOfDegreeEq
import Definitions.hex_97.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalizedPointHeightLatticeAlgebraMap
import Theorems.hex_00.hex_3b.Thm_GlobalTheory_Adelic_HeightExt_mk_algebraMap
import Theorems.hex_56.hex_a0.Thm_GlobalTheory_Adelic_HeightExt_finsum_locDeg_mul
import Theorems.hex_3c.hex_d8.Thm_GlobalTheory_Adelic_HeightExt_iSup_pow
import Theorems.hex_92.hex_c3.Thm_GlobalTheory_Adelic_HeightExt_finite_support_log_iSup
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Adelic GlobalTheory.Adelic.HeightExt
open NumberField IsDedekindDomain GlobalTheory.ChowHt GlobalTheory.Adelic
namespace GlobalTheory.Adelic.HeightExt
theorem _root_.solution {K L ι : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [Finite ι] {z : ι → K} (hz : z ≠ 0) :
    ∑ᶠ w : FinitePlace L, Real.log (⨆ k, w (algebraMap K L (z k))) =
      Module.finrank K L * ∑ᶠ v : FinitePlace K, Real.log (⨆ k, v (z k)) := by
  obtain ⟨k₀, -⟩ := Function.ne_iff.1 hz
  have : Nonempty ι := ⟨k₀⟩
  rw [← finsum_comp_equiv (FinitePlace.equivHeightOneSpectrum (K := L)).symm,
    ← finsum_comp_equiv (FinitePlace.equivHeightOneSpectrum (K := K)).symm,
    ← finsum_locDeg_mul _ ((finite_support_log_iSup hz).preimage
      (FinitePlace.equivHeightOneSpectrum (K := K)).symm.injective.injOn)]
  refine finsum_congr fun w => ?_
  rw [← Real.log_pow, ← iSup_pow _ fun _ => apply_nonneg _ _]
  exact congrArg Real.log (iSup_congr fun k => mk_algebraMap w (z k))
end GlobalTheory.Adelic.HeightExt
