-- Prove2me | solution 1 for UpperTheory.V.Cm.center_UC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:00:45.866819+00:00
-- url     : https://prove2.me/submissions/2c9ed9d7-8736-4a58-9a15-8c6e99319219

import Definitions.hex_c4.hex_af.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ArchimedeanCompact_GrpEqMemArchCompact
import Definitions.hex_19.hex_25.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SiegelHeights_MultiCentre
import Definitions.hex_9f.hex_a4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WignerHighestWeights_SLApply
import Definitions.hex_af.hex_b2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WignerHighestWeights_LieDecomp
import Definitions.hex_5b.hex_2e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ArchimedeanCompact_OneTmulMemCenter
import Theorems.hex_4f.hex_09.Thm_UpperTheory_V_Cm_glRel_genC
import Theorems.hex_bb.hex_b9.Thm_UpperTheory_V_Cm_commute_genC
import Theorems.hex_c5.hex_15.Thm_UpperTheory_V_Cm_adjoin_genC
import Theorems.hex_b2.hex_d6.Thm_UpperTheory_V_Cm_capC_mem_center
import Theorems.hex_c2.hex_74.Thm_UpperTheory_V_Fb_multiCentre


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open scoped TensorProduct
open UpperTheory UpperTheory.V UpperTheory.V.Cm
attribute [local instance 100] LieRing.ofAssociativeRing
variable (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ)
variable {E a}
namespace UpperTheory.V.Cm
theorem _root_.solution : Subalgebra.center ℂ (UC E a) = Algebra.adjoin ℂ {z | ∃ τ u, z = capC τ u} := by
  refine le_antisymm (fun z hz => ?_) (Algebra.adjoin_le ?_)
  · refine Algebra.adjoin_mono ?_ (Fb.multiCentre (genC (E := E) (a := a)) glRel_genC (fun _ _ h => commute_genC h)
      (adjoin_genC (E := E) (a := a) ▸ Algebra.mem_top) fun τ i j => Subalgebra.mem_center_iff.1 hz _)
    rintro _ ⟨τ, u, rfl⟩
    exact ⟨τ, u - ((a : ℂ) - 1) / 2, by rw [capC, sub_add_cancel]⟩
  · rintro _ ⟨τ, u, rfl⟩
    exact capC_mem_center τ u
end UpperTheory.V.Cm
