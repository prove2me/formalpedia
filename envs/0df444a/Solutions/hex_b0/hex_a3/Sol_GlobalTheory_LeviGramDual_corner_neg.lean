-- Prove2me | solution 1 for GlobalTheory.LeviGramDual.corner_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:07:34.999682+00:00
-- url     : https://prove2.me/submissions/60101033-1a13-4510-a61f-25e21e132d77

import Mathlib
import Definitions.hex_52.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitHomVal
import Definitions.hex_84.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingGammaStabilizerUnique
import Theorems.hex_06.hex_7a.Thm_GlobalTheory_LeviGramDual_one_by_one
import Theorems.hex_07.hex_21.Thm_GlobalTheory_PlaceModel_IsBichar_neg_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
noncomputable section
open Matrix GlobalTheory.SmGL GlobalTheory.IndLineGL GlobalTheory.SplitCoord
open Matrix GlobalTheory.SmGL GlobalTheory.IndLineGL GlobalTheory.SplitCoord
open GlobalTheory GlobalTheory.LeviGramDual
variable {R : Type} [CommRing R]
namespace GlobalTheory.LeviGramDual
theorem _root_.solution {ι : Type} [Fintype ι] [DecidableEq ι] [Subsingleton ι] (g : GL ι R) (i j : ι) :
    ∑ x, (∑ k, (g : Matrix ι ι R)ᵀ i k * -1) * ((g⁻¹ : GL ι R) : Matrix ι ι R) x j = -1 := by
  rw [Fintype.sum_subsingleton _ j, Fintype.sum_subsingleton _ i, transpose_apply, mul_neg_one, neg_mul,
    one_by_one g i i j j]
end GlobalTheory.LeviGramDual
