-- Prove2me | solution 1 for PositivityTheory.NCmp.sat_conj_of_isCsd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T06:05:26.03864+00:00
-- url     : https://prove2.me/submissions/40fea421-d843-42fb-8c3c-ce8c395eb18f

import Definitions.hex_b8.hex_b6.Def_Development_WeilBound_CoreStatements_SatakeConjugation_CsdDefs
import Definitions.hex_67.hex_84.Def_Development_WeilBound_CoreStatements_SatakeConjugation_CsdIff
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open PositivityTheory PositivityTheory.NCmp
open GlobalTheory.CuspRep
variable {L : Type} [Field L] [NumberField L] [IsCMField L]
namespace PositivityTheory.NCmp
theorem _root_.solution (hS : SatFlip) {a : ℕ} (π : CG L a) (h : π.IsCsd) (w : HeightOneSpectrum (𝓞 L))
    (B : Multiset ℂˣ) (hB : π.HasSat w B) : π.HasSat (conjSrc (cc L) w) (B.map (·⁻¹)) := by
  induction π using Quotient.inductionOn with
  | _ π0 =>
    obtain ⟨T, hT⟩ := h
    exact hS L a π0 π0 T hT w B hB
end PositivityTheory.NCmp
