-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_BirationalModelExists_mCoordIdeal_birPoint_209b22ddd412
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:23:43.584756+00:00
-- url     : https://prove2.me/submissions/5de65813-e5c2-4078-acbd-d2ae9339e115

import Mathlib
import Definitions.hex_5d.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBirationalModelExists
import Definitions.hex_10.hex_0c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_IsMultiHomogX
import Definitions.hex_72.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBirationalModelExists
import Theorems.hex_f1.hex_37.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BirationalModelExists_aeval_scale_39b841fa8e25
import Theorems.hex_97.hex_e5.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BirationalModelExists_hom_aeval_c3b1f91fcd8c
import Theorems.hex_6b.hex_b9.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BirationalModelExists_coe_aeval_birPoint_7d1dfcf3360e
import Theorems.hex_62.hex_5c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BirationalModelExists_eval_mConeMap_birPoint_ab44e1f1e5b8
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.BirationalModelExists
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable (P : Ideal (MRing ι)) [P.IsPrime]
variable {P}
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.BirationalModelExists
theorem _root_.solution (hP : IsMultiHomogIdeal P) (c : ∀ k, ι k)
    (hc : ∀ k, (X ⟨k, c k⟩ : MRing ι) ∉ P) : mCoordIdeal (birPoint c hc) = P := by
  apply le_antisymm
  · intro f hf
    rw [mCoordIdeal, RingHom.mem_ker] at hf
    have h := eval_mConeMap_birPoint c hc f
    rw [hf, eval₂_zero] at h
    exact (aeval_coordClass_eq_zero P f).1 h.symm
  · obtain ⟨S, hS, rfl⟩ := hP
    rw [Ideal.span_le]
    intro g hgS
    obtain ⟨a, ha⟩ := hS g hgS
    have hgP : aeval (coordClass (Ideal.span S)) g = 0 :=
      (aeval_coordClass_eq_zero _ g).2 (Ideal.subset_span hgS)
    have hy : aeval (birPoint c hc) g = 0 := by
      apply Subtype.ext
      rw [coe_aeval_birPoint c hc ha, hgP, zero_mul]
      rfl
    show g ∈ RingHom.ker (mConeMap (birPoint c hc))
    rw [RingHom.mem_ker]
    show aeval (fun p => C (birPoint c hc p) * X p.1) g = 0
    refine (aeval_scale ha (fun p => C (birPoint c hc p)) X).trans ?_
    rw [← hom_aeval C, hy, map_zero, zero_mul]
end GroundTheory.Heights₂.Heights.HilbertSamuel.BirationalModelExists
