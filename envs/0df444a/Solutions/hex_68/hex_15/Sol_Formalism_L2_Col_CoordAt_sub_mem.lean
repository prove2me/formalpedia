-- Prove2me | solution 1 for Formalism.L2.Col.CoordAt.sub_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T10:45:34.870379+00:00
-- url     : https://prove2.me/submissions/c6734dd5-d6cb-4479-8f7b-479faa961f9d

import Mathlib
import Definitions.hex_a8.hex_e5.Def_Formalism_LocalToGlobal_Columns_SmulMemTrpSet
import Definitions.hex_2f.hex_54.Def_Formalism_LocalToGlobal_Columns_LocWLemmas
import Definitions.hex_71.hex_23.Def_Formalism_LocalToGlobal_Columns_AtTLemmas
import Definitions.hex_36.hex_3b.Def_Formalism_LocalToGlobal_Columns_DiamondPreservesRamified
import Definitions.hex_6c.hex_39.Def_Formalism_LocalToGlobal_Columns_AtTRank
import Definitions.hex_81.hex_72.Def_Formalism_LogVandermondeBounds_LogVandermondeProofs_RamifiedLatticeOperatorIdentity
import Definitions.hex_a7.hex_c7.Def_Formalism_LogVandermondeBounds_LogVandermondeProofs_FourierIsometryOnNormKernel
import Definitions.hex_24.hex_d0.Def_Formalism_LocalToGlobal_Columns_AdjointFrobeniusPreservesRamified
import Theorems.hex_15.hex_5d.Thm_Formalism_L2_Col_CoordAt_sub
import Theorems.hex_a0.hex_5e.Thm_Formalism_L2_Col_IsFrameMod_sub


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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.LogVandermondeBounds
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {P : HeightOneSpectrum (𝓞 E)}
  {N : Submodule (𝓞 E) (Sp E n)}
variable {co : Sp E n → (Fin n → 𝓞 E ⧸ P.asIdeal)}
namespace Formalism.L2.Col
namespace CoordAt
theorem _root_.solution (h : CoordAt P N co) {x y : Sp E n} (hx : x ∈ N) (hy : y ∈ N) (e : co x = co y) :
    x - y ∈ P.asIdeal • N :=
  h.ker _ (N.sub_mem hx hy) (by rw [h.sub (le_locP _ _ hx) (le_locP _ _ hy), e, sub_self])
end CoordAt
end Formalism.L2.Col
