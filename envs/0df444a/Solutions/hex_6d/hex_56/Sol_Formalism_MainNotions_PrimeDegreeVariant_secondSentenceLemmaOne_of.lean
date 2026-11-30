-- Prove2me | solution 1 for Formalism.MainNotions.PrimeDegreeVariant.secondSentenceLemmaOne_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:52:08.307133+00:00
-- url     : https://prove2.me/submissions/4b4663ec-7117-4ed1-8ad8-09ca34a34b47

import Mathlib
import Definitions.hex_63.hex_e7.Def_Formalism_LocalRingCardinality_PrincipalHermitianLattice
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_6f.hex_90.Def_Formalism_CyclotomicNorms_NonsquarefreeBounds_NonsquarefreeMonicBoundHolds
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Theorems.hex_78.hex_50.Thm_Formalism_MainNotions_PrimeDegreeVariant_serSupp_cancel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.PrimeDegreeVariant
open Formalism.BasicNotions MvPolynomial
open NumberField IsDedekindDomain
attribute [local instance] finiteLevelGroupFintype
attribute [instance] GSp.nacg GSp.ips GSp.fd
attribute [instance] Prov.nacgEE Prov.ipsEE Prov.fdEE
variable {D : D7} {X : BaseLevelRowSide D}
namespace Formalism.MainNotions.PrimeDegreeVariant
theorem _root_.solution (D : D7) (h : SecondSentenceInputs D) : ErrorFirstTermSize D := by
  obtain ⟨h1, h2⟩ := h
  exact ⟨fun μ j hj1 hj2 σ' k v f F hF hne => serSupp_cancel D _ _ _ _ (h1 μ j hj1 hj2) σ' k v f F hF hne,
    fun μ σ' k v f F hF hne => serSupp_cancel D _ _ _ _ (h2 μ) σ' k v f F hF hne⟩
end Formalism.MainNotions.PrimeDegreeVariant
