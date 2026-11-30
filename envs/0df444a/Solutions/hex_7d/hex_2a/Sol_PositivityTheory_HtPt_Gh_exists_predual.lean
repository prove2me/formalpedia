-- Prove2me | solution 1 for PositivityTheory.HtPt.Gh.exists_predual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:34:10.566818+00:00
-- url     : https://prove2.me/submissions/3700d3a2-f38b-4a02-ba8d-e39151384ebf

import Mathlib
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_1e.hex_d0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LieModel
import Definitions.hex_cb.hex_ef.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GhModelAlg
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Gh
open Module NumberField GlobalTheory.CompanionTheory.Ar
namespace PositivityTheory.HtPt.Gh
theorem _root_.solution {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] {r : ℕ}
    (b : Fin r → Module.Dual K V) (hli : LinearIndependent K b) (hsp : Submodule.span K (Set.range b) = ⊤) :
    ∃ f : Fin r → V, (∀ i j, b i (f j) = if i = j then 1 else 0) ∧ ∀ e, e = ∑ j, b j e • f j := by
  let B : Basis (Fin r) K (Module.Dual K V) := Basis.mk hli hsp.ge
  let F := B.dualBasis.map (Module.evalEquiv K V).symm
  refine ⟨F, fun i j => ?_, fun e => ?_⟩
  · have : b i = B i := by simp [B]
    rw [this]
    simp only [F, Basis.map_apply, Module.apply_evalEquiv_symm_apply, Basis.dualBasis_apply_self]
  · conv_lhs => rw [← F.sum_repr e]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    simp [F, B, Basis.dualBasis_repr]
end PositivityTheory.HtPt.Gh
