-- Prove2me | solution 1 for GlobalTheory.NL.WDiv.dense
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T15:55:38.85312+00:00
-- url     : https://prove2.me/submissions/e7b91126-2d36-4c55-946e-ea57b578acaf

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_44.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ProdPrimePowDvd
import Definitions.hex_37.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegersCompleteDVR
import Definitions.hex_e4.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachWeierstrassTestAndDensity
import Theorems.hex_6f.hex_9b.Thm_GlobalTheory_NL_WDiv_powerSeries_expansion_image_dense_with_denominator
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.WDiv
variable {O : Type} [CommRing O] {L : Type} [Field L] [Algebra O L]
namespace GlobalTheory.NL.WDiv
theorem _root_.solution [IsDomain O] [IsFractionRing O L] (ev : PowerSeries O →ₐ[O] PowerSeries L) (x : O)
    {w : PowerSeries L} (hw : IsUnit w)
    (hev : ev PowerSeries.X = PowerSeries.C (algebraMap O L x) + PowerSeries.X * w) (m : ℕ)
    (f : PowerSeries L) : ∃ (a : PowerSeries O) (c : L), c ≠ 0 ∧
      PowerSeries.X ^ m ∣ c • ev a - f := by
  obtain ⟨a, d, hd, h⟩ := powerSeries_expansion_image_dense_with_denominator ev x hw hev m f
  have hd' : algebraMap O L d ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective O L)).2 hd
  refine ⟨a, (algebraMap O L d)⁻¹, inv_ne_zero hd', ?_⟩
  have h2 := h.mul_left (PowerSeries.C (algebraMap O L d)⁻¹)
  rwa [mul_sub, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hd', map_one, one_mul,
    ← PowerSeries.smul_eq_C_mul] at h2
end GlobalTheory.NL.WDiv
