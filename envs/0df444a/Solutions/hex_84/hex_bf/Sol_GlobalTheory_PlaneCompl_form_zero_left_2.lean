-- Prove2me | solution 2 for GlobalTheory.PlaneCompl.form_zero_left
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T04:34:26.558725+00:00
-- url     : https://prove2.me/submissions/87d3ce49-6025-426d-9136-d71eda0cc29f

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_13.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewHermitianSelfDualLatticeHyperbolicPlaneSplit
import Definitions.hex_79.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfDualSkewHermitianLatticeSplitsHyperbolicPlanStatement
import Definitions.hex_cb.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLatticeSublatticePullbackAlongEmbeddingStatement
import Definitions.hex_ec.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrthogonalComplementHyperbolicPlaneLatticeSelfDuStatement
import Definitions.hex_ad.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasHermitianSignatureHyperbolicPlaneOrthComplemeStatement
import Definitions.hex_fe.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCartanInvolutionHermitianSignatureStatement
import Definitions.hex_fd.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotropicPlaneComplementIdeal
import Definitions.hex_2a.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewPlaneGramOfComplement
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
noncomputable section
open GlobalTheory GlobalTheory.PlaneCompl
open GlobalTheory.PlaneSkew
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n m : ℕ}
theorem solution (J : Matrix (Fin n) (Fin n) E) (c : Fin n → E) : form σ J 0 c = 0 := by
  simp [form]
