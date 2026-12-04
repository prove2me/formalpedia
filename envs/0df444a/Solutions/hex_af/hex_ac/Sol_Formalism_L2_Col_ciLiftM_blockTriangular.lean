-- Prove2me | solution 1 for Formalism.L2.Col.ciLiftM_blockTriangular
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T23:32:28.556083+00:00
-- url     : https://prove2.me/submissions/bb8797bf-f1f9-4eaf-9742-3edde6992543

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_f8.hex_ab.Def_Formalism_LocalToGlobal_Columns_NonDeg
import Definitions.hex_f1.hex_20.Def_Formalism_LocalToGlobal_Columns_CyclotomicIsCyclotomicExtension
import Definitions.hex_18.hex_a3.Def_Formalism_LocalToGlobal_Columns_AtTOwedC
import Definitions.hex_18.hex_90.Def_Formalism_LocalToGlobal_Columns_ChainInst
import Theorems.hex_27.hex_5b.Thm_Formalism_L2_Col_ciLift_zero
import Theorems.hex_95.hex_5e.Thm_Formalism_L2_Col_ciLiftM_apply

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
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution {n : ℕ} {β : Fin n → ℕ} {M : Matrix (Fin n) (Fin n) (𝓞 E ⧸ P.asIdeal)} (h : M.BlockTriangular β) :
    (ciLiftM P M).BlockTriangular β := by
  intro i j hij
  rw [ciLiftM_apply, h hij, ciLift_zero, map_zero]
end Formalism.L2.Col
