-- Prove2me | solution 1 for Formalism.L2.Fam.DivCQ.delAt_unr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T18:09:18.169169+00:00
-- url     : https://prove2.me/submissions/ede47e81-4df4-4e26-a04f-77c1b60c24ae

import Definitions.hex_6b.hex_1b.Def_Formalism_LocalToGlobal_UnitaryNorms_CharDiv
import Definitions.hex_70.hex_16.Def_Formalism_LocalToGlobal_UnitaryNorms_UnrAEPf
import Definitions.hex_29.hex_8e.Def_Formalism_LocalToGlobal_NumberFieldFamilies_RamifiedPrimesTrivialTuple
import Theorems.hex_03.hex_7a.Thm_Formalism_L2_Fam_DivCQ_overP_unique

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.Fam Formalism.L2.Fam.DivCQ
open Formalism.BasicNotions Formalism.L2.Host
variable {D : D7} {C : CharFrame D} {nch : NChoice D}
namespace Formalism.L2.Fam.DivCQ
theorem _root_.solution (l : ℕ) (hl : l.Prime) (w : HeightOneSpectrum (𝓞 D.host.E)) (hw : OverP D.host l w) :
    (C.delAt l).UnrAt w := by
  unfold CharFrame.delAt
  split_ifs with h
  · refine C.isDel'.unr w fun h' => D.host.pde_ne ?_
    rw [← h]
    exact overP_unique hl D.host.pde'_prime hw h'
  · refine C.isDel.unr w fun h' => h ?_
    exact overP_unique hl D.host.pde_prime hw h'
end Formalism.L2.Fam.DivCQ
