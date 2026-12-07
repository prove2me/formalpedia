-- Prove2me | solution 2 for GlobalTheory.LeviHC.QuotMonic.quotIncl_quotRep
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:16:32.624596+00:00
-- url     : https://prove2.me/submissions/8989fe89-afc4-48c9-9310-7ace3a8f33c3

import Mathlib
import Definitions.hex_6d.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockMatrixMulVecBasis
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MonicFactorFiniteMod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.FlagCT GlobalTheory.ThK.FlagPar
open GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.LeviHC
noncomputable section
open GlobalTheory GlobalTheory.LeviHC GlobalTheory.LeviHC.QuotMonic
variable {M : Type} [AddCommGroup M] [Module ℂ M] (M' K : Submodule ℂ M)
variable {M' K}
theorem solution (b : stabAlg M' K) (v : M) (hv : v ∈ M') :
    quotIncl M' K (quotRep M' K b (Submodule.Quotient.mk ⟨v, hv⟩)) = K.mkQ (b.1 v) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
