-- Prove2me | solution 1 for PI.HostPsiFactsWork.emb_mem_cmType
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T18:54:19.779004+00:00
-- url     : https://prove2.me/submissions/046af856-bf71-4834-9230-122b0ac0988a

import Definitions.hex_1b.hex_04.Def_Formalism_PeriodIntegrals_EtaHostFacts
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_05.hex_3c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CMTypeEmbeddings_EmbMemCmType
import Theorems.hex_cf.hex_4b.Thm_PI_HostPsiFactsWork_galE_sigmaOf
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_0a.hex_5e.Thm_Formalism_FrobeniusOrbits_Final_cmType
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.L2.Host Formalism.BasicNotions Formalism.FrobeniusOrbits
open PI PI.HostPsiFactsWork
variable {R : Ranks}
namespace PI.HostPsiFactsWork
theorem _root_.solution (H : Host R) (g : R.GG) (hg : g ∈ R.Psi) :
    H.emb g ∈ H.cmType := by
  have key := H.der.cmType.2.2
    H.φ₀ H.φ₀_mem (H.sigmaOf g)
  exact key.2 (by
    have e : H.gal (H.sigmaOf g) = g := galE_sigmaOf H g
    rw [e]; exact hg)
end PI.HostPsiFactsWork
