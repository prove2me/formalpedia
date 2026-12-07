-- Prove2me | solution 1 for GlobalTheory.T.cuspidal_satake_almost_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:09:01.331975+00:00
-- url     : https://prove2.me/submissions/0adc56e4-1853-434b-a8b4-f2dc8e1b36ec

import Mathlib
import Definitions.hex_fa.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalSatakeAlmostAll
import Definitions.hex_b9.hex_1b.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_GelfandKazhdanDuality_IsCuspFormDualMap
import Definitions.hex_94.hex_15.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalSatakeAlmostAllStatement
import Theorems.hex_2e.hex_53.Thm_GlobalTheory_CompanionTheory_SatAe_eventually_exists_hasSat
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.ContraPair GlobalTheory.DiscSpec PositivityTheory.PRW.GKD
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}, ∀ (π : CuspSub E a), ∀ᶠ w : HeightOneSpectrum (𝓞 E) in Filter.cofinite, ∃ B : Multiset ℂˣ, (CG.mk π).HasSat w B := by
  first | exact @GlobalTheory.CompanionTheory.SatAe.eventually_exists_hasSat | exact GlobalTheory.CompanionTheory.SatAe.eventually_exists_hasSat | (intros; apply GlobalTheory.CompanionTheory.SatAe.eventually_exists_hasSat <;> assumption)
end _root_.GlobalTheory.T
