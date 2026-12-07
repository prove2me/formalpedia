-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BlockEntry.coord_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:31:11.530416+00:00
-- url     : https://prove2.me/submissions/c2532ea4-eb83-4d3e-8de0-e3d5be09951d

import Mathlib
import Definitions.hex_9d.hex_87.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FiniteDimensionalOfSlices
import Definitions.hex_a2.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBlockEmb
import Definitions.hex_02.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSmoothAutomorphicFunctionTranslateAtRealPlace
import Definitions.hex_44.hex_6b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LeviBlockCentreFinite_d841507d59ef167d
import Definitions.hex_33.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalFiniteIdem
import Definitions.hex_80.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExpGLiAddSmul
import Definitions.hex_35.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockEmbeddingArchimedeanComponents
import Definitions.hex_6d.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockMatrixMulVecBasis
import Definitions.hex_d8.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DetALeviTorus_8fac101de53ce0a1
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_c8.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ArchMatBlockEmbInfGL
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.LeviHC
open Formalism.UG (cT)
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BlockEntry
open GlobalTheory.CuspRep (Cinf coord atEmb expGLi infGL)
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.CompanionTheory.BlockEntry
theorem _root_.solution (τ : E →+* ℂ) (t : ℝ) (x : Cinf E) : coord τ (t • x) = (t : ℂ) * coord τ x := by
  unfold coord
  split_ifs
  · change (t • x) _ = (t : ℂ) * x _
    rw [Pi.smul_apply, Complex.real_smul]
  · change starRingEnd ℂ ((t • x) _) = (t : ℂ) * starRingEnd ℂ (x _)
    rw [Pi.smul_apply, Complex.real_smul, map_mul, Complex.conj_ofReal]
end GlobalTheory.CompanionTheory.BlockEntry
