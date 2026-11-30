-- Prove2me | solution 1 for GlobalTheory.LocGL.IrrGL.tw_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T04:49:23.236259+00:00
-- url     : https://prove2.me/submissions/3b894afe-5308-4747-b33e-388bc1513984

import Mathlib
import Definitions.hex_8f.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_NotInSupportOfSubsingleton
import Definitions.hex_fa.hex_be.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ValuationDetOfMemKO
import Definitions.hex_fe.hex_62.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCuspidalIffCompositions
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_4e.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivOfRangeEq
import Definitions.hex_ad.hex_78.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_EmbedsLevelZeroDepthZero
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_aa.hex_17.Thm_GlobalTheory_LocGL_clTwist_cl
import Theorems.hex_64.hex_05.Thm_GlobalTheory_SmGL_isSmooth_twist


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Matrix
open GlobalTheory.Parabolic (Embeds isIrreducible_of_equiv mem_fixed)
open GlobalTheory GlobalTheory.LocGL
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
open GlobalTheory.LocGL.IrrGL
namespace GlobalTheory.LocGL.IrrGL
theorem _root_.solution {N : ℕ} (π : Representation ℂ (GL (Fin N) k) V) (hs : IsSmooth π) (hi : π.IsIrreducible)
    (χ : kˣ →* ℂˣ) (hχ : IsSmoothChar χ) : (of π hs hi).tw χ hχ =
      of (twist π (detChar _ χ)) (isSmooth_twist hs hχ.detChar) (isIrreducible_twist hi _) := Sigma.ext rfl (heq_of_eq (clTwist_cl _ _ _))
end GlobalTheory.LocGL.IrrGL
