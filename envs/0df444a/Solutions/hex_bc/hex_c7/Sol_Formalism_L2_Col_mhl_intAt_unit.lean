-- Prove2me | solution 1 for Formalism.L2.Col.mhl_intAt_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-09T17:37:54.032816+00:00
-- url     : https://prove2.me/submissions/fb9a37da-a91f-4872-9607-9bc9534b7a95

import Mathlib
import Definitions.hex_3b.hex_18.Def_Formalism_LocalToGlobal_Columns_TiedUpDnLoc
import Definitions.hex_c8.hex_08.Def_Formalism_LocalToGlobal_Columns_HeckeSpCount
import Definitions.hex_a3.hex_ce.Def_Formalism_LocalToGlobal_Columns_TiedUpDnA
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
import Definitions.hex_76.hex_6a.Def_Formalism_LocalToGlobal_Columns_MtHeckeKv
import Definitions.hex_32.hex_37.Def_Formalism_LocalToGlobal_Columns_MtHeckeLoc
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.UG Formalism.UG.P
open Formalism.L2.DIV (Pl kP St redAt redFn resS)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
namespace Formalism.L2.Col
theorem _root_.solution {Q : Pl E} {w : 𝓞 E} (hw : w ∉ Q.asIdeal) (u : E ⊗[F] Formalism.L2.Herm.Af F) :
    IntAtA Q (iA F E (algebraMap (𝓞 E) E w) * u) ↔ IntAtA Q u := by
  constructor
  · rintro ⟨s, hs, h⟩
    refine ⟨s * w, fun hm => (Q.isPrime.mem_or_mem hm).elim hs hw, ?_⟩
    rw [map_mul, map_mul, mul_assoc]
    exact h
  · rintro ⟨s, hs, h⟩
    refine ⟨s, hs, ?_⟩
    rw [mul_left_comm]
    exact mul_mem (iA_mem w) h
end Formalism.L2.Col
