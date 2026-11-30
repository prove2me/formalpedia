-- Prove2me | solution 1 for Formalism.IndefR.Eqv.G5.tns_cocompact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:36:33.379931+00:00
-- url     : https://prove2.me/submissions/45f59704-ada3-4ab2-968e-a7071d21db07

import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_f0.hex_70.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_AdlEqZeroOfMemNbhd
import Definitions.hex_1f.hex_e8.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_TnsIsTopologicalAddGroup
import Theorems.hex_99.hex_19.Thm_Formalism_IndefR_Eqv_G5_tnsCoord_symm_continuous
import Theorems.hex_0c.hex_36.Thm_Formalism_IndefR_Eqv_G5_tnsCoord_inclR
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_11.hex_fe.Thm_Formalism_IndefR_Eqv_G5_adl_cocompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open scoped TensorProduct
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
noncomputable section
namespace Formalism.IndefR.Eqv.G5
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
attribute [local instance] tns_isModuleTopology
section Basis
variable {d : ℕ} (b : Module.Basis (Fin d) F E)
end Basis
private theorem module_finite_F_E : Module.Finite F E := by
  first
    | infer_instance
    | exact Module.Finite.of_restrictScalars_finite ℚ F E
end Formalism.IndefR.Eqv.G5
end
end

set_option autoImplicit false
open scoped TensorProduct
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.Eqv Formalism.IndefR.Eqv.G5
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
attribute [local instance] tns_isModuleTopology
namespace Formalism.IndefR.Eqv.G5
theorem _root_.solution : ∃ K : Set (AF F ⊗[F] E), IsCompact K ∧
    ∀ y, ∃ e : E, y - inclR (AF F) e ∈ K := by
  obtain ⟨K0, hK0, hx⟩ : ∃ K : Set (AF F), IsCompact K ∧
      ∀ x, ∃ a : F, x - algebraMap F (AF F) a ∈ K := adl_cocompact
  haveI := module_finite_F_E (F := F) (E := E)
  have b := Module.finBasis F E
  refine ⟨(tnsCoord b).symm '' Set.univ.pi (fun _ => K0),
    (isCompact_univ_pi fun _ => hK0).image (tnsCoord_symm_continuous b), fun y => ?_⟩
  choose a ha using fun k => hx (tnsCoord b y k)
  refine ⟨b.equivFun.symm a, tnsCoord b (y - inclR (AF F) (b.equivFun.symm a)), ?_,
    (tnsCoord b).symm_apply_apply _⟩
  rw [Set.mem_univ_pi]
  intro k
  have hr : b.repr (b.equivFun.symm a) k = a k := by
    have h := congrFun (b.equivFun.apply_symm_apply a) k
    first
      | (rwa [Module.Basis.equivFun_apply] at h)
      | exact h
  rw [map_sub, Pi.sub_apply, tnsCoord_inclR, hr]
  exact ha k
end Formalism.IndefR.Eqv.G5
