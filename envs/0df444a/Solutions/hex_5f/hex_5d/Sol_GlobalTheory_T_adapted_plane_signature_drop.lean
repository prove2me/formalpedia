-- Prove2me | solution 1 for GlobalTheory.T.adapted_plane_signature_drop
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:23:46.912699+00:00
-- url     : https://prove2.me/submissions/0a1203d6-4515-4e26-a485-cf24279af956

import Mathlib
import Definitions.hex_cd.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneSignatureDrop
import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_40.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneSignatureDropStatement
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_67.hex_d4.Thm_GlobalTheory_SkewComplementSig_hasSig_of_leftInverse
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E)
    (d d₁ r' s' i₀ i₁ : ℕ) (W : Spc F E d) (W₁ : Spc F E d₁) (H' : Plane E d d₁), B.IsGood σ → W.IsSkew σ B r' s' → H'.IsAdapted σ B W W₁ i₀ i₁ → ∀ w : InfinitePlace F,
    (∃ L : Matrix (Fin d₁) (Fin d) ℂ, L * H'.ι.map (B.emb w).1 = 1) → HasSig (Complex.I • W₁.J.map (B.emb w).1) (r' - 1) (s' - 1) := by
  first | exact @GlobalTheory.SkewComplementSig.hasSig_of_leftInverse | exact GlobalTheory.SkewComplementSig.hasSig_of_leftInverse | (intros; apply GlobalTheory.SkewComplementSig.hasSig_of_leftInverse <;> assumption)
end _root_.GlobalTheory.T
