-- Prove2me | solution 1 for Formalism.L2.Geo.Rec.StarEmbeddingNorm.frames
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T12:45:13.377632+00:00
-- url     : https://prove2.me/submissions/b0a7486d-6bba-4906-b92a-32b341a100ab

import Definitions.hex_7b.hex_0e.Def_Formalism_LocalToGlobal_LatticeGeometry_RealizationNorms_SumUliftFinsetFinTwoExpand
import Definitions.hex_b0.hex_9f.Def_Formalism_LocalToGlobal_LatticeGeometry_RealizationNorms_TransferenceGivesSecondBound
import Definitions.hex_96.hex_a8.Def_Formalism_LocalToGlobal_LatticeGeometry_CmTypeMeetsConjugatePair
import Definitions.hex_aa.hex_5a.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_CardTrivialFirstComponent
import Definitions.hex_9d.hex_03.Def_Formalism_LocalToGlobal_LatticeGeometry_RealizationNorms_MkTauEmbInjective
import Theorems.hex_4a.hex_96.Thm_Formalism_L2_Geo_Rec_StarEmbeddingNorm_exists_im_ne
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_1e.hex_45.Thm_Formalism_L2_Geo_Rec_TraceQuadraticBound_denseRange_emb
import Theorems.hex_c7.hex_8a.Thm_Formalism_L2_Geo_Rec_TraceQuadraticBound_frame_exists
import Theorems.hex_12.hex_f7.Thm_Formalism_L2_Geo_Rec_TraceQuadraticBound_psd_map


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
open Formalism Formalism.L2 Formalism.L2.Geo Formalism.L2.Geo.Rec Formalism.L2.Geo.Rec.StarEmbeddingNorm
variable (D : D7)
attribute [local instance] starE
variable {D}
namespace Formalism.L2.Geo.Rec.StarEmbeddingNorm
theorem _root_.solution {n : ℕ} (χ : Matrix (Fin n) (Fin n) D.host.E) (hH : Formalism.MainNotions.WeightFamilies.IsHerm D χ)
    (hP : Formalism.MainNotions.WeightFamilies.PosDefE D χ) :
    ∃ Xf : InfinitePlace D.host.E → Matrix (Fin n) (Fin n) ℂ,
      (∀ v, Xf v * (Xf v)ᴴ = χ.map v.embedding) ∧ ∀ v, IsUnit (Xf v).det := by
  have h : ∀ v : InfinitePlace D.host.E, ∃ X : Matrix (Fin n) (Fin n) ℂ,
      X * Xᴴ = χ.map v.embedding ∧ IsUnit X.det := by
    intro v
    obtain ⟨z, hz⟩ := exists_im_ne v
    obtain ⟨h1, h2⟩ := TraceQuadraticBound.psd_map (fun z => D.host.conj z) v.embedding
      (Formalism.MainNotions.WeightFamilies.emb_conj D v.embedding) (TraceQuadraticBound.denseRange_emb v.embedding z hz) χ hH
      (fun l hl => hP l hl v.embedding)
    exact TraceQuadraticBound.frame_exists h1 h2
  choose Xf h1 h2 using h
  exact ⟨Xf, h1, h2⟩
end Formalism.L2.Geo.Rec.StarEmbeddingNorm
