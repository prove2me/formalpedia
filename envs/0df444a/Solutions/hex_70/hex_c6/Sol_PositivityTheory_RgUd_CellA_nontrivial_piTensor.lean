-- Prove2me | solution 1 for PositivityTheory.RgUd.CellA.nontrivial_piTensor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:13:44.574135+00:00
-- url     : https://prove2.me/submissions/4f9156bc-6711-49ff-a1d8-e15837ce3eb9

import Mathlib
import Definitions.hex_10.hex_8e.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_OpenCellDecomposition_OpenCellUnipotents_LevZZero
import Definitions.hex_56.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivProdIrrTw
import Definitions.hex_6c.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedJacquetTensorProductEquivStatement
import Definitions.hex_28.hex_85.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_OpenCellDecomposition_OpenCellUnipotents_Bridge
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
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.CompanionTheory.Rodier
open scoped TensorProduct
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.CellA
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {r m : ℕ} {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
namespace PositivityTheory.RgUd.CellA
theorem _root_.solution {ι : Type} [Fintype ι] {X : ι → Type} [∀ a, AddCommGroup (X a)] [∀ a, Module ℂ (X a)]
    (h : ∀ a, Nontrivial (X a)) : Nontrivial (⨂[ℂ] a, X a) := by
  let b := fun a => Module.Basis.ofVectorSpace ℂ (X a)
  have hne : ∀ a, Nonempty (Module.Basis.ofVectorSpaceIndex ℂ (X a)) := fun a => (b a).index_nonempty
  let p : ∀ a, Module.Basis.ofVectorSpaceIndex ℂ (X a) := fun a => (hne a).some
  exact nontrivial_of_ne _ 0 ((Basis.piTensorProduct b).ne_zero p)
end PositivityTheory.RgUd.CellA
