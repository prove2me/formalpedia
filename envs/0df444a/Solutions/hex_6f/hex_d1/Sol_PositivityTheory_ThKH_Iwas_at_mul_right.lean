-- Prove2me | solution 1 for PositivityTheory.ThKH.Iwas.at_mul_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T02:53:06.798605+00:00
-- url     : https://prove2.me/submissions/5e4320cb-e0d8-4d8d-ab91-d6dfe7d8dba4

import Definitions.hex_d4.hex_06.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_InertDef
import Definitions.hex_50.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueIsConjAt
import Definitions.hex_cd.hex_fb.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_IwasAd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKH PositivityTheory.ThKH.Iwas
open scoped Matrix TensorProduct
open NumberField IsDedekindDomain GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.LFun.InertChart GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG PositivityTheory.ThK
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {v : Pl F} {w : HeightOneSpectrum (𝓞 E)}
variable {ι κ μ : Type}
omit [NumberField E]
namespace PositivityTheory.ThKH.Iwas
theorem _root_.solution [Fintype κ] (M : Matrix ι κ (AE F E)) {N : Matrix κ μ (AE F E)} (hN : At (evFin F v) N) :
    At (evFin F v) (M * N) := fun u hu => by rw [← Matrix.mul_smul, hN u hu, Matrix.mul_zero]
end PositivityTheory.ThKH.Iwas
