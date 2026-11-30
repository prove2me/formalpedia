-- Prove2me | solution 1 for CompanionTheory.CapEig.coefEig_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T08:39:08.956568+00:00
-- url     : https://prove2.me/submissions/7137b163-948a-405f-9a51-a3d69389fc07

import Definitions.hex_d9.hex_74.Def_CompanionTheory_AutomorphicTheory_ZuckermanCommutation_CapelliEigenvalues_FunAct
import Definitions.hex_0a.hex_93.Def_CompanionTheory_AutomorphicTheory_SchurLimitBounds_ZuckermanDuality_ZuckDualTOfZuckDual
import Definitions.hex_bc.hex_6b.Def_CompanionTheory_AutomorphicTheory_ZuckermanCommutation_CapelliEigenvalues_CoefEig
import Theorems.hex_29.hex_74.Thm_CompanionTheory_CapEig_capC_vec
import Theorems.hex_d2.hex_9c.Thm_CompanionTheory_CapEig_capelli_eigenvalue_transfer

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PI.UpqRep Formalism.FourierDecayAlt
open scoped InnerProductSpace
noncomputable section
open CompanionTheory CompanionTheory.CapEig
namespace CompanionTheory.CapEig
theorem _root_.solution (hI : PI.DSInfCharCap.DSInfCharCap) (hK : PI.KFinSmooth) : CompanionTheory.LimBd.Main.CoefEig := by
  intro k r ε μ φ Wp Wq _ _ _ _ _ _ T hφ Y g hg
  obtain ⟨H, _, _, _, σ, v, w, hμ, hσ, hv, -, he⟩ := hφ
  rw [capelli_eigenvalue_transfer]
  exact capC_vec hI hμ hσ ((innerSL ℂ w).smulRight T) (hK k r ε μ H σ hμ hσ v hv)
    (F := fun x => φ x • T) (fun x hx => by simp [he x hx]) Y hg
end CompanionTheory.CapEig
