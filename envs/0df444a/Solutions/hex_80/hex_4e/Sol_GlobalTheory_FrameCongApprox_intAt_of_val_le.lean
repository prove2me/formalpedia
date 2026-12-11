-- Prove2me | solution 1 for GlobalTheory.FrameCongApprox.intAt_of_val_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-10T21:01:22.864485+00:00
-- url     : https://prove2.me/submissions/d24aeb8d-45a3-4332-a2ef-cdb5a70e7939

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_cf.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsVectorSameCouplingCosetAllBadPrimes
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.Ker Formalism.L2.DIV GlobalTheory.TwU GlobalTheory.TwV
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.FrameCongApprox
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.FrameCongApprox
theorem _root_.solution {P : HeightOneSpectrum (𝓞 E)} {a : E} (h : P.valuation E a ≤ 1) : IntAt P a := by
  obtain ⟨r, s, hs⟩ := P.exists_primeCompl_mul_eq_of_integer a h
  exact ⟨r, s, s.2, by rw [mul_comm]; exact hs⟩
end GlobalTheory.FrameCongApprox
