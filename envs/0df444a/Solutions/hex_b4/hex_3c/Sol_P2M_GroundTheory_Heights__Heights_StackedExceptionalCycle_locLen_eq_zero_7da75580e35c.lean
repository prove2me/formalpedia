-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_StackedExceptionalCycle_locLen_eq_zero_7da75580e35c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:54:37.435783+00:00
-- url     : https://prove2.me/submissions/137fac48-3134-4577-9958-cabb13c4ce70

import Mathlib
import Definitions.hex_b6.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcReduced
import Definitions.hex_85.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedGraphHorizontal
import Definitions.hex_d0.hex_cb.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualArithVar
import Definitions.hex_fa.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_MemDivSuppOfDivCycleNeZero
import Definitions.hex_40.hex_0c.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcCycle

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial NumberField
noncomputable section
open GroundTheory.Heights₂.Heights.StackedExceptionalCycle
variable {A : Type*} [CommRing A]
namespace GroundTheory.Heights₂.Heights.StackedExceptionalCycle
theorem _root_.solution {J W : Ideal A} [hW : W.IsPrime] {s : A} (hs : s ∈ J) (hsW : s ∉ W) :
    ReciprocityTheory.ChartRestriction.G.AI.locLen (A ⧸ J) ⟨W, hW⟩ = 0 := by
  have hz : ∀ z : LocalizedModule W.primeCompl (A ⧸ J), z = 0 := by
    intro z
    induction z using LocalizedModule.induction_on with
    | h m t =>
      obtain ⟨r, rfl⟩ := Submodule.mkQ_surjective J m
      rw [← LocalizedModule.zero_mk 1, LocalizedModule.mk_eq]
      refine ⟨⟨s, hsW⟩, ?_⟩
      rw [smul_zero, smul_zero, one_smul, Submonoid.smul_def, Submodule.mkQ_apply, ← Submodule.Quotient.mk_smul,
        Submodule.Quotient.mk_eq_zero, smul_eq_mul]
      exact J.mul_mem_right r hs
  have : Subsingleton (LocalizedModule W.primeCompl (A ⧸ J)) := ⟨fun x y => (hz x).trans (hz y).symm⟩
  exact Module.length_eq_zero_iff.mpr inferInstance
end GroundTheory.Heights₂.Heights.StackedExceptionalCycle
