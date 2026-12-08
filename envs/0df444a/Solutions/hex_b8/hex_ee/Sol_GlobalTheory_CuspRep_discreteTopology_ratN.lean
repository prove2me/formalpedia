-- Prove2me | solution 1 for GlobalTheory.CuspRep.discreteTopology_ratN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-08T02:12:49.306402+00:00
-- url     : https://prove2.me/submissions/62a123b9-9668-4193-87ca-16dbc43502d1

import Mathlib
import Definitions.hex_29.hex_37.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspRapidDecaySiegelGL_ef5aadc944433f57
import Definitions.hex_b0.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfMemSpanK
import Definitions.hex_56.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCuspidalLieActionOfIsCuspForm
import Definitions.hex_64.hex_02.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsIsFundamentalDomainAndQuotMeasureEq
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_7f.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFundamentalDomainRationalBlockUnipotentGL
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_4d.hex_f9.Thm_Formalism_IndefR_Eqv_G5_adl_eq_zero_of_mem_nbhd
import Theorems.hex_cc.hex_54.Thm_Formalism_IndefR_Eqv_G5_adl_isOpen_nbhd
import Theorems.hex_de.hex_99.Thm_Formalism_IndefR_Eqv_G5_adl_zero_mem_nbhd
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep GlobalTheory.CuspQuot GlobalTheory.AutGrowth MeasureTheory GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.Reduction
open Topology
open GlobalTheory GlobalTheory.CuspRep
namespace GlobalTheory.CuspRep
theorem _root_.solution (E : Type) [Field E] [NumberField E] (a s : ℕ) :
    DiscreteTopology (ratN E a s) := by
  refine discreteTopology_of_isOpen_singleton_zero ?_
  have hU : IsOpen (Set.univ.pi fun _ : BlockIx a s => Formalism.IndefR.Eqv.G5.adlNbhd E) :=
    isOpen_set_pi Set.finite_univ fun _ _ => Formalism.IndefR.Eqv.G5.adl_isOpen_nbhd
  have h : ({0} : Set (ratN E a s)) =
      Subtype.val ⁻¹' (Set.univ.pi fun _ : BlockIx a s => Formalism.IndefR.Eqv.G5.adlNbhd E) := by
    ext ⟨x, q, hq⟩
    constructor
    · intro hx p _
      have : x = 0 := congrArg Subtype.val hx
      subst this
      exact Formalism.IndefR.Eqv.G5.adl_zero_mem_nbhd
    · intro hx
      subst hq
      apply Subtype.ext
      funext p
      have h0 : q p = 0 := Formalism.IndefR.Eqv.G5.adl_eq_zero_of_mem_nbhd (q p) (hx p (Set.mem_univ _))
      show algebraMap E (Ad E) (q p) = 0
      rw [h0, map_zero]
  rw [h]
  exact hU.preimage continuous_subtype_val
end GlobalTheory.CuspRep
