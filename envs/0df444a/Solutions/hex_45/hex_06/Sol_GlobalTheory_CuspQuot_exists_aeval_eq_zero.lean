-- Prove2me | solution 1 for GlobalTheory.CuspQuot.exists_aeval_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T00:25:43.294459+00:00
-- url     : https://prove2.me/submissions/6f163c31-7956-4a86-b8e2-59290ca523de

import Mathlib
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_12.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFiniteMeasureQuotMeasure
import Definitions.hex_39.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousSplitCentre
import Definitions.hex_26.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsChiDetSplitCentre
import Theorems.hex_f7.hex_d4.Thm_GlobalTheory_AutMult_Contains_of_injective
import Theorems.hex_33.hex_c3.Thm_GlobalTheory_CuspRep_Central_lie_mem_Zalg
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_CuspRep_RankOne_lie_mem_Zalg
import Theorems.hex_5d.hex_19.Thm_GlobalTheory_SmGL_IsSubquotient_of_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix Polynomial Formalism.L2.Host
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.UnitaryBC GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.CuspRep.Central
open GlobalTheory.IndefiniteRowSideFullHecke.UnitaryHeckeCharacterIdele GlobalTheory.IdeleCovolume
open GlobalTheory GlobalTheory.CuspQuot
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace GlobalTheory.CuspQuot
theorem _root_.solution {f : Sm E a} (h : IsAutForm f) : ∃ p : ℂ[X], p ≠ 0 ∧ aeval (dSplit E a) p f = 0 := by
  have := h.zfin
  let L : ℂ[X] →ₗ[ℂ] Submodule.span ℂ ((fun z : Module.End ℂ (Sm E a) => z f) '' Zalg E a) :=
    LinearMap.codRestrict _ (LinearMap.applyₗ f ∘ₗ (aeval (dSplit E a)).toLinearMap) fun p =>
      Submodule.subset_span ⟨_, (Algebra.adjoin_le (S := Zalg E a) (Set.singleton_subset_iff.2 (lie_mem_Zalg 1)))
        (Polynomial.aeval_mem_adjoin_singleton ℂ _), rfl⟩
  by_contra! hc
  have hi : Function.Injective L := (injective_iff_map_eq_zero L).2 fun p hp => by
    by_contra h0
    exact hc p h0 (congrArg Subtype.val hp)
  exact Polynomial.not_finite (Module.Finite.of_injective L hi)
end GlobalTheory.CuspQuot
