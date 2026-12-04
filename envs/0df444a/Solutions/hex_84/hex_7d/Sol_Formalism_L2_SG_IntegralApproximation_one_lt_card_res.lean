-- Prove2me | solution 1 for Formalism.L2.SG.IntegralApproximation.one_lt_card_res
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T19:59:26.901792+00:00
-- url     : https://prove2.me/submissions/3260c25f-4936-4f3b-b270-d3aff620010a

import Mathlib
import Definitions.hex_e5.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_DataInst
import Definitions.hex_e6.hex_85.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_IntegralApproximation

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsDedekindDomain NumberField ValuativeRel
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.IntegralApproximation
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {sig : E →ₐ[F] E} {p : HeightOneSpectrum (𝓞 F)}
namespace Formalism.L2.SG.IntegralApproximation
theorem _root_.solution (L : Formalism.MainNotions.S.Loc.LocAt F E sig p) :
    1 < Nat.card (IsLocalRing.ResidueField 𝒪[L.Fp]) := by
  have := L.lf
  exact Finite.one_lt_card_iff_nontrivial.mpr inferInstance
end Formalism.L2.SG.IntegralApproximation
