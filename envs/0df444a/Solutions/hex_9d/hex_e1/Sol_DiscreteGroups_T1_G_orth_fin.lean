-- Prove2me | solution 1 for DiscreteGroups.T1.G.orth_fin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:43:42.487681+00:00
-- url     : https://prove2.me/submissions/73fe2297-be48-4beb-ad61-3704fc1d2f42

import Definitions.hex_7d.hex_02.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RSplitCore2
import Definitions.hex_7e.hex_d2.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_OnlyIsotropic
import Definitions.hex_ab.hex_44.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_IntegralMulRightFd
import Theorems.hex_69.hex_1a.Thm_DiscreteGroups_T1_G_orth_rt
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_09.hex_86.Thm_GlobalTheory_Doubling_HasIwasawa_fin
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC Formalism.L2.Host PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.Desc
open DiscreteGroups DiscreteGroups.T1 DiscreteGroups.T1.G
attribute [local instance] borelH
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
namespace DiscreteGroups.T1.G
theorem _root_.solution (D : Dom E n 0) (π : CuspSub E n) {φ : Sm E n} (hφ : IsAutForm φ) (h : Orth D π φ)
    (k : GL (Fin n) (Af E)) : Orth D π (act (Op.fin k) φ) := by
  refine orth_rt D π (finGL E n k) (fun ψ hψ => ?_) hφ h
  have e : rt E n ((finGL E n k)⁻¹) ψ = act (Op.fin k⁻¹) ψ := by
    show rt E n ((finGL E n k)⁻¹) ψ = rt E n (finGL E n k⁻¹) ψ
    rw [map_inv (finGL E n) k]
  rw [e]
  exact π.stable _ ψ hψ
end DiscreteGroups.T1.G
