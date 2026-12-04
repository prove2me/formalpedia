-- Prove2me | solution 1 for Formalism.L2.Col.ciUnitV_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T23:25:52.341916+00:00
-- url     : https://prove2.me/submissions/6c094e76-1307-44b5-9b70-f99ccf3bb4b4

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_f8.hex_ab.Def_Formalism_LocalToGlobal_Columns_NonDeg
import Definitions.hex_f1.hex_20.Def_Formalism_LocalToGlobal_Columns_CyclotomicIsCyclotomicExtension
import Definitions.hex_18.hex_a3.Def_Formalism_LocalToGlobal_Columns_AtTOwedC
import Definitions.hex_18.hex_90.Def_Formalism_LocalToGlobal_Columns_ChainInst

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution (χ : (𝓞 E ⧸ P.asIdeal)ˣ →* Kˣ) {a a' : E} (h : redP P a' = redP P a) :
    LocE.unitV χ a' = LocE.unitV χ a := by
  unfold LocE.unitV
  by_cases hu : IsUnit (redP P a)
  · rw [dif_pos hu, dif_pos (h ▸ hu)]
    congr 2
    exact Units.ext (by rw [IsUnit.unit_spec, IsUnit.unit_spec, h])
  · rw [dif_neg hu, dif_neg (fun h' => hu (h ▸ h'))]
end Formalism.L2.Col
