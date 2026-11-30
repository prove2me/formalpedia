-- Prove2me | solution 1 for Formalism.MainNotions.N.Pv.LocalLengthBound.OLC.complete_max
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:32:06.143343+00:00
-- url     : https://prove2.me/submissions/d0ce9b06-8dac-4a02-9f67-b3c64e7733ae

import Mathlib
import Definitions.hex_b3.hex_fb.Def_Formalism_SharpRestriction_LevelLetterCocycles_RingConditionOfDeltaInvariants
import Definitions.hex_c9.hex_6d.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NDLocE
import Definitions.hex_2b.hex_0a.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_LMemMaxOL
import Definitions.hex_f0.hex_ae.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_IsAdicCompleteOfLe
import Theorems.hex_2d.hex_16.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_OLC_isAdicComplete_of_le
import Theorems.hex_11.hex_d1.Thm_Formalism_MainNotions_WachCoordinates_Br_complete_OL


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Pv Formalism.MainNotions.N.Pv.LocalLengthBound Formalism.MainNotions.N.Pv.LocalLengthBound.OLC
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
namespace Formalism.MainNotions.N.Pv.LocalLengthBound.OLC
theorem _root_.solution {l : ℕ} [Fact l.Prime] (LL : FinExt l) :
    IsAdicComplete (IsLocalRing.maximalIdeal ↥(OL LL)) ↥(OL LL) := by
  have := Formalism.MainNotions.WachCoordinates.Br.complete_OL LL
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible ↥(OL LL)
  have hlm := Formalism.BasicNotions.Examples₂.LB.l_mem_max LL
  have hl0 : ((l : ℕ) : ↥(OL LL)) ≠ 0 := by
    intro h
    have h' : ((((l : ℕ) : ↥(OL LL)) : ↥LL.1) : Om l) = 0 := by rw [h]; rfl
    norm_cast at h'
    exact (Fact.out : l.Prime).ne_zero h'
  obtain ⟨e, u, hle⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hl0 hϖ
  have hmax := (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ
  have he : 1 ≤ e := by
    by_contra h0
    push Not at h0
    have : e = 0 := by omega
    rw [this, pow_zero, mul_one] at hle
    rw [hle] at hlm
    exact (IsLocalRing.mem_maximalIdeal _).mp hlm u.isUnit
  refine isAdicComplete_of_le _ (Ideal.span {((l : ℕ) : ↥(OL LL))}) e he ?_ ?_
  · rw [hmax, Ideal.span_singleton_pow, hle, Ideal.span_singleton_mul_left_unit u.isUnit]
  · rw [Ideal.span_le]; rintro _ rfl; exact hlm
end Formalism.MainNotions.N.Pv.LocalLengthBound.OLC
