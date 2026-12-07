-- Prove2me | solution 1 for GlobalTheory.T.universal_enveloping_line_derivatives
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:22:39.068171+00:00
-- url     : https://prove2.me/submissions/086f8b6e-d0da-497d-a286-3f1d5c65fe51

import Mathlib
import Definitions.hex_0c.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniversalEnvelopingLineDerivatives
import Mathlib
import Definitions.hex_6d.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockMatrixMulVecBasis
import Definitions.hex_ea.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniversalEnvelopingLineDerivativesStatement
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_e7.hex_9d.Thm_GlobalTheory_LeviHC_WordAlg_adjoin_word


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ →
    ∀ (n : ℕ) (J : Matrix (Fin n) (Fin n) E), IsHermND σ J →
    ∀ (w : InfinitePlace F) (τ : EmbOver E w) (D : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Module.End ℂ (SmG σ J)), IsDer σ J τ D →
    ∀ u ∈ Algebra.adjoin ℂ (Set.range D), ∃ z : List (ℝ → GAd σ J) →₀ ℂ,
      (∀ l ∈ z.support, ∀ γ ∈ l, IsRealLine σ J γ) ∧ ∀ f : SmG σ J, dop z f.1 = (u f).1 := by
  first | exact @GlobalTheory.LeviHC.WordAlg.adjoin_word | exact GlobalTheory.LeviHC.WordAlg.adjoin_word | (intros; apply GlobalTheory.LeviHC.WordAlg.adjoin_word <;> assumption)
end _root_.GlobalTheory.T
