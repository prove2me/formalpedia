-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BZPsiPG.Hand.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T19:24:32.966631+00:00
-- url     : https://prove2.me/submissions/3c489f8f-90f7-4112-bdea-7f4a72b32761

import Mathlib
import Definitions.hex_95.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUMOfMem
import Definitions.hex_cc.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousLeviUnipotentProjStatement
import Definitions.hex_c0.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FibreFunctionLocallyConstantCompactStatement
import Definitions.hex_da.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FibreIntegralIntertwinesUnipotentStatement
import Definitions.hex_00.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FibreIntegralIntertwinesLeviStatement
import Definitions.hex_06.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemTwKerOfFibIntEqZero
import Definitions.hex_52.hex_14.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothRightInv
import Definitions.hex_43.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivativeOfProductInducedIsoStatement
import Definitions.hex_2b.hex_4c.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_HighestDerivativeProducts_IsSmoothCharDpowM
import Theorems.hex_97.hex_fb.Thm_GlobalTheory_CompanionTheory_BZPsiPG_Hand_twKer_le_ker
import Theorems.hex_bc.hex_f7.Thm_GlobalTheory_CompanionTheory_BZPsiPG_Hand_ker_le_twKer
import Theorems.hex_a8.hex_5c.Thm_GlobalTheory_CompanionTheory_BZPsiPG_Hand_phiLin_surj
import Theorems.hex_af.hex_96.Thm_GlobalTheory_CompanionTheory_BZPsiPG_Hand_phiLin_levi
import Theorems.hex_a2.hex_c2.Thm_GlobalTheory_CompanionTheory_BZPsiPG_Hand_twAct_equiv_of_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.Rodier
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZPsiPG GlobalTheory.CompanionTheory.BZPsiPG.Hand
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {i t : ℕ} {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
namespace GlobalTheory.CompanionTheory.BZPsiPG.Hand
theorem _root_.solution (τ : Representation ℂ (Mir k i) V) (σ : Representation ℂ (GL (Fin t) k) W) (hτ : IsSmooth τ) (hσ : IsSmooth σ) :
    Nonempty ((psiMinus k (prodPG τ σ)).Equiv (smInd (Qp k i t) (qRep τ σ))) := by
  letI : MeasurableSpace (Fin t → k) := borel _
  haveI : BorelSpace (Fin t → k) := ⟨rfl⟩
  exact twAct_equiv_of_map (prodPG τ σ) (MirUin k (i + t)) 1 (levi k (i + t)) (levi_normalises (i + t))
    (smInd (Qp k i t) (qRep τ σ)) (phiLin τ σ hτ hσ (MeasureTheory.Measure.addHaar : MeasureTheory.Measure (Fin t → k)))
    (le_antisymm (ker_le_twKer τ σ hτ hσ _) (twKer_le_ker τ σ hτ hσ _))
    (phiLin_surj τ σ hτ hσ _) (fun g f => phiLin_levi τ σ hτ hσ _ f g)
end GlobalTheory.CompanionTheory.BZPsiPG.Hand
