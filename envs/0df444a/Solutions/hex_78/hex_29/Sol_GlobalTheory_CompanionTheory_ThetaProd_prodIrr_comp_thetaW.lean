-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ThetaProd.prodIrr_comp_thetaW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T05:29:04.761812+00:00
-- url     : https://prove2.me/submissions/4b5325df-3359-4976-9dbb-9444b8a6d3b0

import Mathlib
import Definitions.hex_48.hex_f7.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_ZelevinskyCosocles_GKLocal
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_10.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormalisedParabolicInductionReindexEquiv
import Definitions.hex_d0.hex_45.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TransposeInverseInvolutionApply
import Definitions.hex_aa.hex_73.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandKazhdanContragredient
import Definitions.hex_e5.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DualClassInvolutive
import Definitions.hex_96.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductTransposeInverseDualReverse
import Theorems.hex_10.hex_86.Thm_GlobalTheory_CompanionTheory_ThetaProd_dualRev_eq
import Theorems.hex_d3.hex_97.Thm_GlobalTheory_CompanionTheory_ThetaProd_product_compose_transpose_inverse
import Theorems.hex_13.hex_37.Thm_GlobalTheory_CompanionTheory_ThetaProd_exists_equiv_prodIrr_of_eq
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.Cos
open scoped Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ThetaProd
variable {A : Type} [CommRing A]
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.CompanionTheory.ThetaProd
theorem _root_.solution : ∀ {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k], GlobalTheory.Published.IrreducibleAdmissibleGL → GKLocal k →
    ∀ {h N : ℕ} (x : Fin h → IrrGL k) (hd : ∑ a, (x a).1 = N),
      ∃ hd' : ∑ a, (dualCl (x (Fin.rev a))).1 = N,
        Nonempty (Representation.Equiv ((prodIrr x hd).comp (thetaW k N))
          (prodIrr (fun a => dualCl (x (Fin.rev a))) hd')) := by
  intro k _ _ _ _ hA hGK h N x hd
  exact exists_equiv_prodIrr_of_eq (dualRev_eq hA x) _ (product_compose_transpose_inverse hA hGK x hd)
end GlobalTheory.CompanionTheory.ThetaProd
