-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RatDisc.ratDisc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T06:16:34.910895+00:00
-- url     : https://prove2.me/submissions/852c05cb-8de5-4d12-8c79-575d4a88f73e

import Mathlib
import Definitions.hex_0a.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_NonEllFlag
import Definitions.hex_39.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteTwConjOfIsTest
import Definitions.hex_b5.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableSdot
import Theorems.hex_f1.hex_76.Thm_GlobalTheory_CompanionTheory_RatDisc_ratCent_le
import Theorems.hex_75.hex_94.Thm_GlobalTheory_CompanionTheory_RatDisc_discrete_ratIn
import Theorems.hex_c3.hex_96.Thm_GlobalTheory_CompanionTheory_RatDisc_isClosed_adCent
import Theorems.hex_72.hex_74.Thm_GlobalTheory_CompanionTheory_RatDisc_measurable_gam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RatDisc
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
namespace GlobalTheory.CompanionTheory.RatDisc
theorem _root_.solution : PositivityTheory.Rg.BcB.D4.RatDisc :=
  ⟨fun _ _ _ _ _ d => ⟨ratCent_le d, discrete_ratIn d, isClosed_adCent d⟩, measurable_gam⟩
end GlobalTheory.CompanionTheory.RatDisc
