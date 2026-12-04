-- Prove2me | solution 1 for Formalism.IndefR.Eqv.isCompact_GinfC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T18:05:56.003036+00:00
-- url     : https://prove2.me/submissions/a3133b61-c6b0-4117-a864-947681092673

import Definitions.hex_86.hex_03.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_LevelA
import Definitions.hex_1a.hex_d4.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_MeasFr
import Definitions.hex_c1.hex_3a.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_LevelADef
import Theorems.hex_d3.hex_d6.Thm_Formalism_IndefR_Eqv_brg_mem_GinfC
import Theorems.hex_14.hex_40.Thm_Formalism_IndefR_Eqv_ginf_compact
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_2a.hex_cc.Thm_Formalism_IndefR_Eqv_MF_frA_nonempty
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.Eqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D}
namespace Formalism.IndefR.Eqv
theorem _root_.solution (hS : V.SigOK) (hD : V.IsDefinite) : IsCompact (GinfC V : Set (GA D V)) := by
  obtain ⟨F⟩ := MF.frA_nonempty hS
  haveI := ginf_compact F hD
  have e : (GinfC V : Set (GA D V)) = UI.brg (MF.toFrames F) '' (Set.univ ×ˢ {1}) := by
    ext h
    obtain ⟨x, rfl⟩ := (UI.brg (MF.toFrames F)).surjective h
    rw [SetLike.mem_coe, brg_mem_GinfC]
    constructor
    · intro hx
      exact ⟨x, ⟨trivial, hx⟩, rfl⟩
    · rintro ⟨x', ⟨-, hx'⟩, e'⟩
      have := (UI.brg (MF.toFrames F)).injective e'
      subst this
      exact hx'
  rw [e]
  exact (isCompact_univ.prod isCompact_singleton).image (UI.brg (MF.toFrames F)).continuous
end Formalism.IndefR.Eqv
