-- Prove2me | solution 1 for Formalism.MainNotions.N.KBKa.homeoK_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T18:46:03.07855+00:00
-- url     : https://prove2.me/submissions/4b81ff81-aa3a-40b6-ac1c-1b281e881f51

import Definitions.hex_3b.hex_d5.Def_Formalism_AdmissibleDesigns_CycMatchRec
import Definitions.hex_4f.hex_b6.Def_Formalism_SharpRestriction_LevelLetterCocycles_IsobaricMultiplicityOne
import Definitions.hex_01.hex_d1.Def_Formalism_AdmissibleDesigns_HomeoKOf
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_54.Thm_Formalism_MainNotions_N_KHf_eK_apply
import Theorems.hex_4d.hex_25.Thm_Formalism_MainNotions_N_T2_litGoodO


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Classical Topology
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.KBKa
open Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.KHf
variable {l : ℕ} [Fact l.Prime] {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω]
  {Gw : Subgroup (Ω ≃ₐ[E] Ω)} {O : Type} [CommRing O] [IsDomain O] [Algebra ℤ_[l] O] [TopologicalSpace O]
  (Bw : LocBridge l E Ω Gw O) [TopologicalSpace (FractionRing O)] [IsTopologicalAddGroup (FractionRing O)]
namespace Formalism.MainNotions.N.KBKa
theorem _root_.solution (hF : IsOpenEmbedding (algebraMap O (FractionRing O))) : HomeoK (eK Bw) := by
  have hG := (T2.litGoodO l Bw.LL)
  have hOpen : IsOpen ((OL Bw.LL : Subalgebra ℤ_[l] (Br.LLw Bw)) : Set (Br.LLw Bw)) := by
    have h := hG.2.2.2.2
    rwa [show Set.range (algebraMap ↥(OL Bw.LL) ↥Bw.LL.1) = ((OL Bw.LL : Subalgebra ℤ_[l] (Br.LLw Bw)) : Set (Br.LLw Bw))
      from Subtype.range_coe] at h
  have hOL : IsOpenEmbedding (Subtype.val : ↥(OL Bw.LL) → Br.LLw Bw) := hOpen.isOpenEmbedding_subtypeVal
  constructor
  · refine continuous_of_continuousAt_zero (eK Bw) ?_
    have hc : Continuous fun x : O => eK Bw (algebraMap O (FractionRing O) x) := by
      have h1 : (fun x : O => eK Bw (algebraMap O (FractionRing O) x)) = fun x => ((Bw.eO x : ↥(OL Bw.LL)) : Br.LLw Bw) :=
        funext fun x => Br.toLLK_alg Bw x
      rw [h1]
      exact continuous_subtype_val.comp Bw.eO_cont
    show Filter.Tendsto (eK Bw) (𝓝 0) (𝓝 (eK Bw 0))
    rw [← map_zero (algebraMap O (FractionRing O)), ← hF.map_nhds_eq, Filter.tendsto_map'_iff]
    exact hc.tendsto 0
  · refine continuous_of_continuousAt_zero (eK Bw).symm ?_
    have hc : Continuous fun y : ↥(OL Bw.LL) => (eK Bw).symm (y : Br.LLw Bw) := by
      have h1 : (fun y : ↥(OL Bw.LL) => (eK Bw).symm (y : Br.LLw Bw)) =
          fun y => algebraMap O (FractionRing O) (Bw.eO.symm y) := by
        funext y
        apply (eK Bw).injective
        rw [RingEquiv.apply_symm_apply, eK_apply, Br.toLLK_alg, RingEquiv.apply_symm_apply]
        rfl
      rw [h1]
      exact hF.continuous.comp Bw.eO_symm_cont
    show Filter.Tendsto (eK Bw).symm (𝓝 0) (𝓝 ((eK Bw).symm 0))
    rw [show (0 : Br.LLw Bw) = ((0 : ↥(OL Bw.LL)) : Br.LLw Bw) from rfl, ← hOL.map_nhds_eq,
      Filter.tendsto_map'_iff]
    exact hc.tendsto 0
end Formalism.MainNotions.N.KBKa
