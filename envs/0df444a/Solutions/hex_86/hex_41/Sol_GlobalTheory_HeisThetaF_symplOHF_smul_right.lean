-- Prove2me | solution 1 for GlobalTheory.HeisThetaF.symplOHF_smul_right
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-03T15:59:33.386412+00:00
-- url     : https://prove2.me/submissions/ffb48983-cca2-4542-b3e0-ed4e262eee5f

import Mathlib
import Definitions.hex_ad.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfPartFPlaceIdem
import Definitions.hex_68.hex_e8.Def_GroundTheory_GlobalFields_TateThesis_NoSmallSubgroups
import Definitions.hex_e1.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaFunctionHeisenbergInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF
noncomputable section
open GlobalTheory GlobalTheory.HeisThetaF
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} {nS nT : ℕ} {JS : Matrix (Fin nS) (Fin nS) E} {JT : Matrix (Fin nT) (Fin nT) E} {xi0 : E}
theorem solution (c : AF F) (x y : WOF F E nS nT) :
    symplOHF σ JS JT xi0 x (c • y) = c * symplOHF σ JS JT xi0 x y := by
  have hc : ∀ z : AEF F E, cAF σ (c • z) = c • cAF σ z := by
    intro z
    have h1 : cAF σ (algebraMap (AF F) (AEF F E) c) = algebraMap (AF F) (AEF F E) c := by
      show Algebra.TensorProduct.map (AlgHom.id F (AF F)) σ (algebraMap (AF F) (AEF F E) c) = _
      rw [Algebra.TensorProduct.algebraMap_apply]
      simp
    rw [Algebra.smul_def, map_mul, h1, ← Algebra.smul_def]
  have h : hOF σ JS JT x (c • y) = c • hOF σ JS JT x y := by
    simp only [hOF, Matrix.smul_apply, hc, Finset.smul_sum, smul_mul_assoc, mul_smul_comm]
  simp only [symplOHF, symplOF, h, mul_smul_comm, map_smul, smul_eq_mul]
  ring
