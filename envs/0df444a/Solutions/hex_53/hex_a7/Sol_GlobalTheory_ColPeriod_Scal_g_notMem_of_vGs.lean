-- Prove2me | solution 1 for GlobalTheory.ColPeriod.Scal.g_notMem_of_vGs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T02:09:15.624479+00:00
-- url     : https://prove2.me/submissions/e682b840-e626-4ca6-9699-56acf9576270

import Mathlib
import Definitions.hex_fd.hex_10.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_JetOpIntegral
import Definitions.hex_61.hex_19.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CharacterValueAtT
import Definitions.hex_5f.hex_47.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsUnitaryCarries
import Definitions.hex_2b.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemZmuOfPowPred
import Definitions.hex_6a.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ValLocCharUnit
import Theorems.hex_d1.hex_79.Thm_GlobalTheory_ColPeriod_Scal_g_mem_of_vG
import Theorems.hex_09.hex_13.Thm_GlobalTheory_CharVal_natCast_notMem_of_ne
import Theorems.hex_65.hex_c8.Thm_GlobalTheory_ColPeriod_natCast_notMem_of_ne
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ColPeriod GlobalTheory.ColPeriod.Scal
open NumberField IsDedekindDomain Formalism.L2.Col Formalism.HermitianLatticesTheory Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Ker
open GlobalTheory.IndefiniteRowSideFullHecke.CharacterValuation (StdOver IsFrames)
variable {X : Fields} {Pr : Primes X}
namespace GlobalTheory.ColPeriod.Scal
theorem _root_.solution (hPr : Pr.Ok) {i : Fin 2} {P : HeightOneSpectrum (𝓞 X.E)} (h : P ∈ Pr.vGs) (h' : P ∉ Pr.vG i) :
    ((Pr.g i : ℕ) : 𝓞 X.E) ∉ P.asIdeal := by
  classical
  have h2 : ∃ k, P ∈ Pr.vG k := by
    rcases Finset.mem_union.1 h with h2 | h2
    exacts [⟨0, h2⟩, ⟨1, h2⟩]
  obtain ⟨k, hk⟩ := h2
  have hne : Pr.g i ≠ Pr.g k := by
    have h0 := hPr.g_ne
    fin_cases i <;> fin_cases k
    · exact absurd hk h'
    · exact h0
    · exact h0.symm
    · exact absurd hk h'
  exact natCast_notMem_of_ne (hPr.g_prime i) (hPr.g_prime k) hne P (g_mem_of_vG hPr hk)
end GlobalTheory.ColPeriod.Scal
