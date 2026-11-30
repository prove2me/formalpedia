-- Prove2me | solution 1 for Formalism.IndefR.principalLevelFrame.finTypOf_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T18:44:59.07742+00:00
-- url     : https://prove2.me/submissions/821a8c7e-84f1-491a-97d4-18fc74ad715f

import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_fc.hex_8f.Def_Formalism_LocalToGlobal_GaloisLevelStructure_DefsFinTyp
import Definitions.hex_0a.hex_9b.Def_Formalism_LocalToGlobal_IndefiniteReal_PrincipalLevelFrame
import Theorems.hex_65.hex_8a.Thm_Formalism_IndefR_principalLevelFrame_mc_heckeG
import Theorems.hex_cd.hex_80.Thm_Formalism_IndefR_principalLevelFrame_mc_typeVec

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
open Formalism.L2.Theta
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S
open scoped TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.principalLevelFrame
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
namespace Formalism.IndefR.principalLevelFrame
theorem _root_.solution (f : Formalism.AUTREP.GAf L n → ℂ) (hf : f ≠ 0) (hsm : ∀ g ∈ cyc f, IsSmoothF g) :
    qOf f hf f ∈ (finTypOf f hf hsm).S ∧ qOf f hf f ≠ 0 ∧
      (∀ (J' : Set (Formalism.AUTREP.GAf L n)) (χ' : Formalism.AUTREP.GAf L n → ℂ), IsTypeVec J' χ' f → IsTypeVec J' χ' (qOf f hf f)) ∧
      ∀ {ι : Type} (s : Finset ι) (γ : ι → Formalism.AUTREP.GAf L n) (a : ℂ), heckeG s γ f = a • f →
        heckeG s γ (qOf f hf f) = a • qOf f hf f := by
  refine ⟨qOf_self_mem f hf, qOf_self_ne f hf, fun J' χ' ht => mc_typeVec _ ht, fun s γ a ha => ?_⟩
  show heckeG s γ (mc (lOf f hf) f) = a • mc (lOf f hf) f
  rw [← mc_heckeG, ha, map_smul]
end Formalism.IndefR.principalLevelFrame
