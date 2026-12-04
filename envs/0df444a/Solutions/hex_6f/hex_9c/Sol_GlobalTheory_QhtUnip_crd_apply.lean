-- Prove2me | solution 1 for GlobalTheory.QhtUnip.crd_apply
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:47:55.016672+00:00
-- url     : https://prove2.me/submissions/ce7e71d3-32ff-43f4-b637-8fa596d5dbe0

import Mathlib
import Definitions.hex_cf.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisZero
import Definitions.hex_e0.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitDetAdaptedBasisStatement
import Definitions.hex_76.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordsPreserveGramMatrixStatement
import Definitions.hex_c5.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisMulHeisStatement
import Definitions.hex_b5.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordsMultiplicativeConjugationStatement
import Definitions.hex_cd.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentCoordsHeisenberg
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.QhtUnip
noncomputable section
open GlobalTheory GlobalTheory.QhtUnip
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
theorem solution {σ : E →ₐ[F] E} {m : ℕ} {J : Matrix (Fin (m + 2)) (Fin (m + 2)) E} (H : Plane E (m + 2) m)
    (g : UA σ J) (i j : Ix m) : crd H g i j =
      (((incM F (basQ H))⁻¹ * mat g * incM F (basQ H)) *ᵥ Pi.single ((ixE m).symm j) 1) ((ixE m).symm i) := by
  simp [crd, Matrix.mulVec_single_one, Matrix.transpose_apply]
