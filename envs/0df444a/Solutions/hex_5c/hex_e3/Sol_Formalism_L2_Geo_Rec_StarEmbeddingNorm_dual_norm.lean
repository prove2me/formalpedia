-- Prove2me | solution 1 for Formalism.L2.Geo.Rec.StarEmbeddingNorm.dual_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:42:23.977437+00:00
-- url     : https://prove2.me/submissions/de328664-a9df-4012-8202-c825ffdbb931

import Definitions.hex_7b.hex_0e.Def_Formalism_LocalToGlobal_LatticeGeometry_RealizationNorms_SumUliftFinsetFinTwoExpand
import Definitions.hex_b0.hex_9f.Def_Formalism_LocalToGlobal_LatticeGeometry_RealizationNorms_TransferenceGivesSecondBound
import Definitions.hex_96.hex_a8.Def_Formalism_LocalToGlobal_LatticeGeometry_CmTypeMeetsConjugatePair
import Definitions.hex_aa.hex_5a.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_CardTrivialFirstComponent
import Definitions.hex_9d.hex_03.Def_Formalism_LocalToGlobal_LatticeGeometry_RealizationNorms_MkTauEmbInjective
import Theorems.hex_68.hex_1a.Thm_Formalism_L2_Geo_Rec_StarEmbeddingNorm_norm_sq_yv_D
import Theorems.hex_7c.hex_7f.Thm_Formalism_L2_Geo_Rec_StarEmbeddingNorm_yv_zero
import Theorems.hex_8a.hex_0e.Thm_Formalism_L2_Geo_Rec_DualLatticeEmbeddings_zdual_eq_yv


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
open NumberField NumberField.InfinitePlace Module Matrix Formalism.BasicNotions
open scoped ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Geo Formalism.L2.Geo.Rec Formalism.L2.Geo.Rec.StarEmbeddingNorm
attribute [local instance] starE
variable {D : D7} {n : ℕ}
namespace Formalism.L2.Geo.Rec.StarEmbeddingNorm
theorem _root_.solution (χ : Matrix (Fin n) (Fin n) D.host.E) (Xf : InfinitePlace D.host.E → Matrix (Fin n) (Fin n) ℂ)
    (hfr : ∀ v, Xf v * (Xf v)ᴴ = χ.map v.embedding) (hXf : ∀ v, IsUnit (Xf v).det)
    (Xc : Submodule (𝓞 D.host.E) (Fin n → D.host.E))
    (hX : Submodule.span D.host.E (Xc : Set (Fin n → D.host.E)) = ⊤) (c1 : ℝ)
    (hnk : ∀ xi ∈ Formalism.MainNotions.WeightFamilies.dualZ D Xc, xi ≠ 0 → c1 < Formalism.MainNotions.WeightFamilies.trF D (Formalism.MainNotions.WeightFamilies.hform D χ xi xi))
    (y : DualLatticeEmbeddings.Amb D.host.E n) (hy : y ∈ Formalism.HadamardInequality.zdual (DualLatticeEmbeddings.Mz Xf Xc)) (hy0 : y ≠ 0) :
    4 * c1 < ‖y‖ ^ 2 := by
  obtain ⟨ξ, rfl, hξ⟩ := DualLatticeEmbeddings.zdual_eq_yv Xf hXf Xc hX y hy
  have hξ0 : ξ ≠ 0 := by
    rintro rfl; exact hy0 (yv_zero Xf)
  rw [norm_sq_yv_D χ Xf hfr]
  have := hnk ξ (fun x hx => hξ x hx) hξ0
  linarith
end Formalism.L2.Geo.Rec.StarEmbeddingNorm
