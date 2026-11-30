-- Prove2me | solution 1 for Formalism.MainNotions.N.PlaceLabelTeichmuller.idempotent_action_on_forms
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:19:20.658587+00:00
-- url     : https://prove2.me/submissions/5d71ad9a-5a12-4730-a7fc-5d3ef2b93fe4

import Mathlib
import Definitions.hex_7b.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_PrimesEffectiveChebotarev
import Definitions.hex_b1.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ArithmeticCylinders
import Definitions.hex_f8.hex_13.Def_Formalism_PadicSubsetSums_StableGradedCounts_FixedByAutomorphismInField
import Definitions.hex_d8.hex_14.Def_Formalism_PadicSubsetSums_StableGradedCounts_IRRGoodDualStable
import Definitions.hex_83.hex_d9.Def_Formalism_SharpRestriction_LevelLetterCocycles_PlaceLabelTeichmuller
import Theorems.hex_63.hex_ed.Thm_Formalism_MainNotions_N_PlaceLabelTeichmuller_onC_eGood
import Theorems.hex_b5.hex_ca.Thm_Formalism_MainNotions_N_PlaceLabelTeichmuller_monicOf_inj
import Theorems.hex_5b.hex_28.Thm_Formalism_MainNotions_N_PlaceLabelTeichmuller_ESer_idem
import Theorems.hex_01.hex_16.Thm_Formalism_MainNotions_N_PlaceLabelTeichmuller_ESer_central
import Theorems.hex_0a.hex_fb.Thm_Formalism_MainNotions_N_PlaceLabelTeichmuller_ESer_sum
import Theorems.hex_84.hex_4e.Thm_Formalism_MainNotions_N_PlaceLabelTeichmuller_e0_eq
import Theorems.hex_17.hex_48.Thm_Formalism_MainNotions_N_PlaceLabelTeichmuller_atPlace_eq
import Theorems.hex_f8.hex_6a.Thm_Formalism_MainNotions_N_PlaceLabelTeichmuller_monicOf_labVec
import Theorems.hex_a5.hex_32.Thm_Formalism_MainNotions_N_PlaceLabelTeichmuller_goodVec_labVec
import Theorems.hex_4d.hex_72.Thm_Formalism_ResultantValuation_AdjugateJacobi_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.PlaceLabelTeichmuller
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Polynomial
variable (D : D7)
attribute [local instance] Formalism.MainNotions.N.PlaceLabelTeichmuller.factG'
attribute [local instance] Formalism.MainNotions.N.PlaceLabelTeichmuller.neZeroG'
namespace Formalism.MainNotions.N.PlaceLabelTeichmuller
theorem _root_.solution {W : Type} [AddCommGroup W] [Module ℂ W]
    (Φ : Subalgebra.center ℂ (MonoidAlgebra ℂ (G0g D.nd)) →ₐ[ℂ] Module.End ℂ W) (σ' : D.ntypes.Par) (F : W)
    (h : ∀ (k : Fin 2) (v : D.nd.PlG k) (f : (ZMod (D.host.g k))[X]),
      onC Φ (ArithmeticCylinders.atPlace D k v (D.ntypes.eSer k f)) F ≠ 0 → f = D.ntypes.labPar k σ' v) :
    (D.ntypes.goodPar σ' → onC Φ D.ntypes.e0 F = F) ∧ (¬ D.ntypes.goodPar σ' → onC Φ D.ntypes.e0 F = 0) := by
  classical
  have key := onC_eGood (ESer D) (goodVec D) (ESer_idem D) (ESer_central D) (ESer_sum D) Φ F
    (labVec D σ') ?_
  · rw [e0_eq D]
    rw [goodVec_labVec] at key
    exact key
  · rintro ⟨k, v⟩ p hp
    by_contra hne
    apply hp
    have h' := h k v (Formalism.CyclotomicNorms.monicOf p) (by rwa [atPlace_eq])
    apply monicOf_inj
    rw [h', monicOf_labVec]
end Formalism.MainNotions.N.PlaceLabelTeichmuller
