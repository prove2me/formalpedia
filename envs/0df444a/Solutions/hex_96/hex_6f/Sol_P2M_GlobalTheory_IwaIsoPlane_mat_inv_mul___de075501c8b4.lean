-- Prove2me | solution 1 for P2M_GlobalTheory_IwaIsoPlane_mat_inv_mul___de075501c8b4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:17:30.434602+00:00
-- url     : https://prove2.me/submissions/6dc64faa-b31d-4106-8dbe-c84139d2541a

import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_80.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousLeviIdeleHomExists
import Definitions.hex_77.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneComplementFormStatement
import Definitions.hex_23.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IwasawaDecompIsotropicVector
import Definitions.hex_b2.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerRestrictsToOrthocomp
import Definitions.hex_6a.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BruhatUnipotentLeviDecomp
import Theorems.hex_f3.hex_af.Thm_P2M_GlobalTheory_IwaIsoPlane_mat_mul___b170d5e4f652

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.IwaIsoPlane
open Matrix GlobalTheory.LeviIdeleHom
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.IwaIsoPlane
theorem _root_.solution {n : ℕ} {J : Matrix (Fin n) (Fin n) E} (a : UA σ J) : mat a⁻¹ * mat a = 1 := by
  rw [← mat_mul'', inv_mul_cancel]; rfl
end GlobalTheory.IwaIsoPlane
