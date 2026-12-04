-- Prove2me | solution 1 for GlobalTheory.NL.EvdR.exists_lim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:27:46.057843+00:00
-- url     : https://prove2.me/submissions/0873f6af-b787-406f-bd1a-884d8a3c2cb8

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_dc.hex_68.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemRangeOfIsIntegral
import Definitions.hex_ee.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInvFilD
import Definitions.hex_15.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemFilPIffEvPt
import Definitions.hex_7a.hex_75.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowerSeriesEvaluation
import Theorems.hex_a8.hex_91.Thm_GlobalTheory_NL_EvdR_dvd_part_sub
import Theorems.hex_7a.hex_92.Thm_GlobalTheory_NL_EvdR_mem_iff
import Theorems.hex_3c.hex_12.Thm_SpanPowerIntegral_Bridge_RingBasics_SpanPowerIntegralLemmas_mem_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL GlobalTheory.MemLoc
open scoped Formalism.Per
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.EvdR
variable {L A : Type*} [Field L] [CommRing A] (c : L →+* A) (t : A)
variable [IsAdicComplete (Ideal.span {t}) A]
namespace GlobalTheory.NL.EvdR
theorem _root_.solution (f : PowerSeries L) : ∃ x : A, ∀ M, t ^ M ∣ x - part c t M f := by
  obtain ⟨x, hx⟩ := IsPrecomplete.prec (I := Ideal.span {t}) inferInstance
    (f := fun M => part c t M f) fun {m n} h => by
      rw [SModEq.sub_mem, mem_iff]
      exact dvd_part_sub c t m f _ fun k hk => by
        rw [PowerSeries.coeff_trunc, if_pos (hk.trans_le h)]
  exact ⟨x, fun M => by rw [← mem_iff, ← SModEq.sub_mem]; exact (hx M).symm⟩
end GlobalTheory.NL.EvdR
