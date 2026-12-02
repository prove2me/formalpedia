-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartLatQCech_eq_zero_of_val_75d155bdabb7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T18:04:19.16115+00:00
-- url     : https://prove2.me/submissions/f4e22bd8-7206-481e-8c5c-d0ea48fa774e

import Mathlib
import Definitions.hex_b0.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsChartLatQCech
import Definitions.hex_39.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenOnFibres
import Definitions.hex_93.hex_cd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PZeroCocycleSection
import Definitions.hex_cc.hex_e1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChartLatQCech
import Theorems.hex_37.hex_c2.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartLatQCech_mem_idealOverQ_874aebf21ed7
import Theorems.hex_d9.hex_32.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZeroCocycleSection_locPart_eq_mk_b59ce0c99bf2
import Theorems.hex_07.hex_b1.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZeroCocycleSection_quotPart_eq_mk_930bf9424cec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.ChartLatQCech
set_option linter.unusedSectionVars false
open GenOnFibres ZeroCocycleSection
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {Ω : Type} [Field Ω] [CharZero Ω] {y : (Σ k, ι k) → Ω}
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.ChartLatQCech
theorem _root_.solution {T : Submonoid (MRingOver ℚ ι)} (hT : ∀ t ∈ T, aeval y t ≠ 0) {b : K → ℤ}
    {x : LocalizedModule T (MRingOver ℚ ι ⧸ idealOver y ℚ)}
    (hx : x ∈ KH.locPart ι (KH.quotPart ℚ (idealOver y ℚ)) T b) (h0 : val y T x = 0) : x = 0 := by
  obtain ⟨m, t, β, -, hm, rfl⟩ := locPart_eq_mk hx
  by_cases hm0 : m = 0
  · rw [hm0, LocalizedModule.zero_mk]
  · exfalso
    obtain ⟨-, p, hp, rfl⟩ := quotPart_eq_mk hm hm0
    rw [val_mk hT, evQ_mk, div_eq_zero_iff] at h0
    rcases h0 with h0 | h0
    · exact hm0 (Ideal.Quotient.eq_zero_iff_mem.mpr (mem_idealOverQ hp h0))
    · exact hT _ t.2 h0
end GroundTheory.Heights₂.Heights.HilbertSamuel.ChartLatQCech
