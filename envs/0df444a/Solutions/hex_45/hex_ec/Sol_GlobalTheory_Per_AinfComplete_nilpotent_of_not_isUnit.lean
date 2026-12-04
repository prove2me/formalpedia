-- Prove2me | solution 1 for GlobalTheory.Per.AinfComplete.nilpotent_of_not_isUnit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T09:46:58.031601+00:00
-- url     : https://prove2.me/submissions/aab96dad-f6ff-4904-bef2-6cb8395989df

import Mathlib
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_15.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NilpotentOfNotIsUnit
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Per Ideal Finset
open GlobalTheory GlobalTheory.Per GlobalTheory.Per.AinfComplete
namespace GlobalTheory.Per.AinfComplete
theorem _root_.solution (l : ℕ) [hl : Fact l.Prime] (x : ModP (OC l) l)
    (hx : ¬ IsUnit x) : IsNilpotent x := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective (I := span {((l : ℕ) : OC l)}) x
  have hv := PadicComplexInt.integers l
  have h1 : Valued.v (algebraMap (OC l) (PadicComplex l) a) < 1 :=
    lt_of_le_of_ne (hv.map_le_one a) fun e => hx ((hv.isUnit_of_one' e).map _)
  have h2 : 0 < Valued.v (algebraMap (OC l) (PadicComplex l) ((l : ℕ) : OC l)) := by
    rw [map_natCast, PadicComplex.valuation_p]
    have := hl.out.pos
    positivity
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one h2 h1
  refine ⟨m, ?_⟩
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, mem_span_singleton, ← hv.le_iff_dvd, map_pow,
    map_pow]
  exact hm.le
end GlobalTheory.Per.AinfComplete
