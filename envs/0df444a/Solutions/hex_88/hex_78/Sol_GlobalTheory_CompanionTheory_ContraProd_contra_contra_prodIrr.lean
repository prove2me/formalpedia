-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ContraProd.contra_contra_prodIrr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-19T00:19:09.163252+00:00
-- url     : https://prove2.me/submissions/a798a324-22a9-41bb-915b-afeadb32c6b8

import Mathlib
import Definitions.hex_3f.hex_21.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_GenericUnlinkedGL_UnlinkedRealize
import Definitions.hex_7d.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContragredientProductIrreducible
import Definitions.hex_e5.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DualClassInvolutive
import Definitions.hex_fe.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SmoothContragredientIrreducibleAndReflexive
import Definitions.hex_64.hex_a9.Def_BuildAid_D3
import Definitions.hex_79.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DoubleContragredientOfInducedProduct
import Theorems.hex_57.hex_ce.Thm_GlobalTheory_CompanionTheory_ContraProd_contra_contra_of_equiv
import Theorems.hex_70.hex_c8.Thm_GlobalTheory_CompanionTheory_ContraProd_prodIrr_equiv_of_eq
import Theorems.hex_06.hex_10.Thm_GlobalTheory_CompanionTheory_ContraProd_contra_prodIrr
import Theorems.hex_39.hex_6b.Thm_GlobalTheory_CompanionTheory_Zcore_dualCl_dualCl



-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.RgGu
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ContraProd
namespace GlobalTheory.CompanionTheory.ContraProd
theorem _root_.solution : ∀ {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k], GlobalTheory.Published.IrreducibleAdmissibleGL → ∀ {h N : ℕ} (x : Fin h → IrrGL k) (hd : ∑ a, (x a).1 = N), Nonempty ((contra (contra (prodIrr x hd))).Equiv (prodIrr x hd)) := by
  intro k _ _ _ _ hA h N x hd
  refine Exists.elim (contra_prodIrr hA x hd) fun hd₁ H₁ => H₁.elim fun E₁ => ?_
  refine Exists.elim (contra_prodIrr hA (fun a => Zc.dualCl (x a)) hd₁) fun hd₂ H₂ => H₂.elim fun E₂ => ?_
  refine (prodIrr_equiv_of_eq (funext fun a => GlobalTheory.CompanionTheory.Zcore.dualCl_dualCl hA (x a)) hd₂ hd).elim fun E₃ => ?_
  exact contra_contra_of_equiv E₁ E₂ E₃
end GlobalTheory.CompanionTheory.ContraProd
set_option allowUnsafeReducibility true in
attribute [local instance_reducible] solution
