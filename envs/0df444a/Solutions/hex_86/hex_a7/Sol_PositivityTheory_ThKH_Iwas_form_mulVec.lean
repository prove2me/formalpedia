-- Prove2me | solution 1 for PositivityTheory.ThKH.Iwas.form_mulVec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T02:50:21.492964+00:00
-- url     : https://prove2.me/submissions/68c4988c-b694-45c0-80e6-3af833ea5135

import Definitions.hex_d4.hex_06.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_InertDef
import Definitions.hex_50.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueIsConjAt
import Definitions.hex_b8.hex_71.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_IwasFrame
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map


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
open scoped Matrix TensorProduct nonZeroDivisors
open NumberField IsDedekindDomain GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.LFun.InertChart GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {v : Pl F} {w : HeightOneSpectrum (𝓞 E)}
omit [NumberField F] [NumberField E]
namespace PositivityTheory.ThKH.Iwas
theorem _root_.solution (J P : Matrix (Fin n) (Fin n) E) (x y : Fin n → E) :
    form σ J (P *ᵥ x) (P *ᵥ y) = x ⬝ᵥ (Pᵀ * J * P.map σ) *ᵥ fun i => σ (y i) := by
  have e : (fun i => σ ((P *ᵥ y) i)) = P.map σ *ᵥ fun i => σ (y i) :=
    funext fun i => RingHom.map_mulVec (σ : E →+* E) P y i
  rw [form, e, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec x, Matrix.vecMul_transpose]
end PositivityTheory.ThKH.Iwas
