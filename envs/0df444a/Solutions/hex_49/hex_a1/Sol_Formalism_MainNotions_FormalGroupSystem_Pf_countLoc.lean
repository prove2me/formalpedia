-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.countLoc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:52:18.837139+00:00
-- url     : https://prove2.me/submissions/571c8a66-9b2a-4d93-94f1-3b47a0c3b581

import Definitions.hex_37.hex_f5.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_SmulMemLatOf
import Definitions.hex_48.hex_29.Def_Formalism_SubspaceCounting_SubspaceCountingProofs_TypeIIDown
import Definitions.hex_8d.hex_23.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_SmulPsiGUp
import Theorems.hex_b3.hex_65.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Cnt_core
import Theorems.hex_50.hex_bb.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Rep_ne_zero
import Theorems.hex_de.hex_ec.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vEqK_ne_zero
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution : CountLoc := by
  intro p n' W Qq _ _ _ _ _ hfr hirr hcard N N' g i hN A B hA hB x
  subst hN
  obtain ⟨gA, hgA, rfl⟩ := hA
  obtain ⟨gB, hgB, rfl⟩ := hB
  haveI := hfr
  haveI : (Ideal.span {(p : W)}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hirr
  letI : Field (W ⧸ Ideal.span {(p : W)}) := Ideal.Quotient.field _
  have hres : Cnt.Res (p : W) (W ⧸ Ideal.span {(p : W)}) :=
    { surj := by rw [Ideal.Quotient.algebraMap_eq]; exact Ideal.Quotient.mk_surjective
      ker := fun w => by
        rw [Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      ne := hirr.ne_zero }
  exact Cnt.core p n' hres hcard N g i gA hgA gB hgB x
end Formalism.MainNotions.FormalGroupSystem.Pf
