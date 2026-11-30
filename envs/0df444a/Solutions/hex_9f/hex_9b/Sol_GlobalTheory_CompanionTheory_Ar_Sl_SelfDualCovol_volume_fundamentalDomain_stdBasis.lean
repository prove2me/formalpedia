-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Sl.SelfDualCovol.volume_fundamentalDomain_stdBasis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:36:57.881493+00:00
-- url     : https://prove2.me/submissions/4fe175a5-113a-4f50-9b07-62f92a989509

import Mathlib
import Definitions.hex_5d.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FundamentalDomainRiemannForm
import Theorems.hex_f4.hex_0c.Thm_GlobalTheory_CompanionTheory_Ar_Sl_SelfDualCovol_stdBasis_repr_zero
import Theorems.hex_60.hex_cb.Thm_GlobalTheory_CompanionTheory_Ar_Sl_SelfDualCovol_stdBasis_repr_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl GlobalTheory.CompanionTheory.Ar.Sl.SelfDualCovol
namespace GlobalTheory.CompanionTheory.Ar.Sl.SelfDualCovol
theorem _root_.solution (g : ℕ) :
    volume.real (ZSpan.fundamentalDomain (stdBasis g)) = 1 := by
  have hset : ZSpan.fundamentalDomain (stdBasis g) =
      Set.pi Set.univ fun _ : Fin g => Complex.reProdIm (Set.Ico 0 1) (Set.Ico 0 1) := by
    ext z
    simp only [ZSpan.mem_fundamentalDomain, Set.mem_pi, Set.mem_univ, true_implies,
      Complex.mem_reProdIm]
    constructor
    · intro h j
      exact ⟨by simpa [stdBasis_repr_zero] using h ⟨j, 0⟩,
        by simpa [stdBasis_repr_one] using h ⟨j, 1⟩⟩
    · rintro h ⟨j, a⟩
      fin_cases a
      · simpa [stdBasis_repr_zero] using (h j).1
      · simpa [stdBasis_repr_one] using (h j).2
  have hsq : volume (Complex.reProdIm (Set.Ico (0 : ℝ) 1) (Set.Ico (0 : ℝ) 1)) = 1 := by
    have h := Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv
      ((Set.Ico (0 : ℝ) 1) ×ˢ (Set.Ico (0 : ℝ) 1))
    have h2 : Complex.measurableEquivRealProd ⁻¹' ((Set.Ico (0 : ℝ) 1) ×ˢ (Set.Ico (0 : ℝ) 1)) =
        Complex.reProdIm (Set.Ico (0 : ℝ) 1) (Set.Ico (0 : ℝ) 1) := by
      ext z
      simp [Complex.mem_reProdIm, Complex.measurableEquivRealProd]
    rw [h2] at h
    rw [h, Measure.volume_eq_prod, Measure.prod_prod]
    simp
  rw [hset, measureReal_def, volume_pi_pi]
  simp [hsq]
end GlobalTheory.CompanionTheory.Ar.Sl.SelfDualCovol
