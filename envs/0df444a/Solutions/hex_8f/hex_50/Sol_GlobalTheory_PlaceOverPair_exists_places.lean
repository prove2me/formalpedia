-- Prove2me | solution 1 for GlobalTheory.PlaceOverPair.exists_places
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T12:50:24.575078+00:00
-- url     : https://prove2.me/submissions/e67c635e-332d-45e5-b766-d87f14634a1c

import Mathlib
import Definitions.hex_f6.hex_19.Def_Formalism_LocalToGlobal_Divisibility_QLocTied
import Definitions.hex_03.hex_44.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_HostPins
import Definitions.hex_d8.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnderSmulOfFix
import Definitions.hex_87.hex_00.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMemPvSet
import Theorems.hex_a4.hex_aa.Thm_GlobalTheory_PlaceOverPair_exists_mem_pvSet

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix NumberField IsDedekindDomain Formalism.BasicNotions Formalism.DoubleCosetMeasures Formalism.L2.Host Formalism.L2.DIV Formalism.L2.DIV.QLoc GlobalTheory.Mem.HD
open GlobalTheory GlobalTheory.PlaceOverPair
namespace GlobalTheory.PlaceOverPair
theorem _root_.solution : ∀ (R : Ranks) (H : Formalism.BasicNotions.Host R) (𝔭 𝔭' : HeightOneSpectrum (𝓞 H.K)),
    ((H.pde : ℕ) : 𝓞 H.K) ∈ 𝔭.asIdeal → ((H.pde' : ℕ) : 𝓞 H.K) ∈ 𝔭'.asIdeal →
      ∃ B : PlacesOverCommonPrime H, B.pK = 𝔭 ∧ B.pK' = 𝔭' := by
  intro R H 𝔭 𝔭' h h'
  choose P hP using exists_mem_pvSet H H.pde_prime 𝔭 h
  choose P' hP' using exists_mem_pvSet H H.pde'_prime 𝔭' h'
  exact ⟨⟨𝔭, 𝔭', h, h', P, P', hP, hP'⟩, rfl, rfl⟩
end GlobalTheory.PlaceOverPair
