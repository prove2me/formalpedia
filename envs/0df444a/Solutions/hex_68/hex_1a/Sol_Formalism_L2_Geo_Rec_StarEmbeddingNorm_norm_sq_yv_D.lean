-- Prove2me | solution 1 for Formalism.L2.Geo.Rec.StarEmbeddingNorm.norm_sq_yv_D
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T18:52:31.596752+00:00
-- url     : https://prove2.me/submissions/e47637b9-5cfa-4ff0-8bc0-1f2a0195b618

import Definitions.hex_7b.hex_0e.Def_Formalism_LocalToGlobal_LatticeGeometry_RealizationNorms_SumUliftFinsetFinTwoExpand
import Definitions.hex_b0.hex_9f.Def_Formalism_LocalToGlobal_LatticeGeometry_RealizationNorms_TransferenceGivesSecondBound
import Definitions.hex_96.hex_a8.Def_Formalism_LocalToGlobal_LatticeGeometry_CmTypeMeetsConjugatePair
import Definitions.hex_aa.hex_5a.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_CardTrivialFirstComponent
import Definitions.hex_9d.hex_03.Def_Formalism_LocalToGlobal_LatticeGeometry_RealizationNorms_MkTauEmbInjective
import Theorems.hex_61.hex_89.Thm_Formalism_L2_Geo_Rec_StarEmbeddingNorm_trF_eq
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_43.hex_5e.Thm_Formalism_L2_Geo_Rec_DualLatticeEmbeddings_norm_sq_yv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.InfinitePlace Module Matrix Formalism.BasicNotions
noncomputable section
open NumberField NumberField.InfinitePlace Module Matrix Formalism.BasicNotions
open scoped ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Geo Formalism.L2.Geo.Rec Formalism.L2.Geo.Rec.StarEmbeddingNorm
attribute [local instance] starE
variable {D : D7} {n : ℕ}
namespace Formalism.L2.Geo.Rec.StarEmbeddingNorm
theorem _root_.solution (χ : Matrix (Fin n) (Fin n) D.host.E) (Xf : InfinitePlace D.host.E → Matrix (Fin n) (Fin n) ℂ)
    (hfr : ∀ v, Xf v * (Xf v)ᴴ = χ.map v.embedding) (ξ : Fin n → D.host.E) :
    ‖DualLatticeEmbeddings.yv Xf ξ‖ ^ 2 = 4 * Formalism.MainNotions.WeightFamilies.trF D (Formalism.MainNotions.WeightFamilies.hform D χ ξ ξ) := by
  rw [DualLatticeEmbeddings.norm_sq_yv (fun z => D.host.conj z) (fun v z => Formalism.MainNotions.WeightFamilies.emb_conj D v.embedding z) χ Xf hfr,
    trF_eq]
  rfl
end Formalism.L2.Geo.Rec.StarEmbeddingNorm
