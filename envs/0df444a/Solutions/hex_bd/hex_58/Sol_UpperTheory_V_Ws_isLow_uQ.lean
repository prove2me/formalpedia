-- Prove2me | solution 1 for UpperTheory.V.Ws.isLow_uQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:47:46.078478+00:00
-- url     : https://prove2.me/submissions/82c820de-4a7a-4dab-b227-f421389ee3fb

import Definitions.hex_6b.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_NearSplit
import Definitions.hex_78.hex_1e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_EntryMem
import Definitions.hex_91.hex_9c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_RamifiedLineCharacters_MemRamLine
import Theorems.hex_99.hex_14.Thm_UpperTheory_V_Ws_uQ_mul
import Theorems.hex_6d.hex_b7.Thm_UpperTheory_V_Ws_uQ_zero
import Theorems.hex_4e.hex_7a.Thm_UpperTheory_V_Ws_adj_uQ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal UpperTheory.V.GradeZeroInterpolatingElement
open UpperTheory UpperTheory.V UpperTheory.V.Ws
variable {R : Type} [CommRing R]
namespace UpperTheory.V.Ws
theorem _root_.solution (x y t : R) : IsLow (uQ x y t) := by
  refine ⟨?_, fun i => by fin_cases i <;> rfl, fun i j hij => ?_⟩
  · rw [IsGSp, adj_uQ, uQ_mul, one_smul]
    convert uQ_zero (R := R) using 2 <;> ring
  · fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (by decide)
end UpperTheory.V.Ws
