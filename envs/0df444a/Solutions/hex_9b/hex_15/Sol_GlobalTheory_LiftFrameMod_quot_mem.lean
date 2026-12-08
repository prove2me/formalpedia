-- Prove2me | solution 1 for GlobalTheory.LiftFrameMod.quot_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T00:02:29.53656+00:00
-- url     : https://prove2.me/submissions/9d67213d-350e-4921-a672-7ccf6fe2f0a5

import Mathlib
import Definitions.hex_3b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagLevelCharacterEqPsiDivN
import Definitions.hex_2d.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsTransportAdelicCorrection
import Definitions.hex_68.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatSelfDualOfUnimod
import Definitions.hex_1f.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AbsNormCoprimeOfSup
import Definitions.hex_b2.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsLatticeFrameLiftingSpanningVectorsMod
import Theorems.hex_44.hex_3a.Thm_GlobalTheory_LiftFrameMod_valued_natCast_lt_one_iff
import Theorems.hex_c8.hex_5e.Thm_GlobalTheory_LiftFrameMod_val_quot_le
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_fd.hex_a2.Thm_GlobalTheory_StdFrames_mem_OA_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.DIV Formalism.L2.SG.InstExistsPf GlobalTheory.FlagBasis
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LiftFrameMod
open GlobalTheory.StdFrames GlobalTheory.IndefiniteRowSideFullHecke.ChainMatrices
namespace GlobalTheory.LiftFrameMod
theorem _root_.solution {D : D7} {g : ℕ} {c e : Ef D} (hc : (g : Ef D) * c = 1)
    (he1 : ∀ Q : Pl D.host.E, (g : 𝓞 D.host.E) ∈ Q.asIdeal → cpt Q e = 1)
    (he0 : ∀ Q : Pl D.host.E, (g : 𝓞 D.host.E) ∉ Q.asIdeal → cpt Q e = 0) : c * (1 - e) ∈ OA D :=
  (mem_OA_iff _).2 fun Q => by
    refine (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).2 (val_quot_le Valued.v (cpt Q) hc ?_)
    by_cases hQ : (g : 𝓞 D.host.E) ∈ Q.asIdeal
    · exact Or.inl (he1 Q hQ)
    · exact Or.inr ⟨he0 Q hQ, le_antisymm ((HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).1
        (natCast_mem (Q.adicCompletionIntegers D.host.E) g))
        (not_lt.1 fun h => hQ ((valued_natCast_lt_one_iff Q g).1 h))⟩
end GlobalTheory.LiftFrameMod
