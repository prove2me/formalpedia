-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BZPsiPG.Hand.phiLin_levi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T09:24:38.339933+00:00
-- url     : https://prove2.me/submissions/fca6ab9f-1af5-4dc1-b37b-10856ce26583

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
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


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
variable (τ : Representation ℂ (Mir k i) V) (σ : Representation ℂ (GL (Fin t) k) W) (hτ : IsSmooth τ) (hσ : IsSmooth σ)
  [MeasurableSpace (Fin t → k)] [BorelSpace (Fin t → k)] (μ : MeasureTheory.Measure (Fin t → k)) [μ.IsAddHaarMeasure]
include hτ hσ
namespace GlobalTheory.CompanionTheory.BZPsiPG.Hand
theorem _root_.solution (f : cIndSpace (HPG k i t) (hRep τ σ)) (g : GL (Fin (i + t)) k) :
    phiLin τ σ hτ hσ μ (prodPG τ σ (levi k (i + t) g) f) = smInd (Qp k i t) (qRep τ σ) g (phiLin τ σ hτ hσ μ f) :=
  Subtype.ext (Subtype.ext (funext fun x => fibInt_levi τ σ μ f g x))
end GlobalTheory.CompanionTheory.BZPsiPG.Hand
