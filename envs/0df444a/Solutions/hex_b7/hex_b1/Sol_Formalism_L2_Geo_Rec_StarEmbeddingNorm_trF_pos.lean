-- Prove2me | solution 1 for Formalism.L2.Geo.Rec.StarEmbeddingNorm.trF_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T12:44:02.178418+00:00
-- url     : https://prove2.me/submissions/5a8b6a29-7f4b-4faf-8104-17da5e44ce34

import Definitions.hex_7b.hex_0e.Def_Formalism_LocalToGlobal_LatticeGeometry_RealizationNorms_SumUliftFinsetFinTwoExpand
import Definitions.hex_b0.hex_9f.Def_Formalism_LocalToGlobal_LatticeGeometry_RealizationNorms_TransferenceGivesSecondBound
import Definitions.hex_96.hex_a8.Def_Formalism_LocalToGlobal_LatticeGeometry_CmTypeMeetsConjugatePair
import Definitions.hex_aa.hex_5a.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_CardTrivialFirstComponent
import Definitions.hex_9d.hex_03.Def_Formalism_LocalToGlobal_LatticeGeometry_RealizationNorms_MkTauEmbInjective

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
theorem _root_.solution (χ : Matrix (Fin n) (Fin n) D.host.E) (hP : Formalism.MainNotions.WeightFamilies.PosDefE D χ)
    (ξ : Fin n → D.host.E) (hξ : ξ ≠ 0) : 0 < Formalism.MainNotions.WeightFamilies.trF D (Formalism.MainNotions.WeightFamilies.hform D χ ξ ξ) := by
  have hne : Nonempty D.what₂.Tau := by
    have h2 : D.R.f = 2 * D.R.ord := rfl
    have h3 := D.R.ord_pos
    rw [← Fintype.card_pos_iff, D.what₂.card_Tau, h2]
    omega
  obtain ⟨τ0⟩ := hne
  unfold Formalism.MainNotions.WeightFamilies.trF
  exact Finset.sum_pos (fun τ _ => hP ξ hξ _) ⟨τ0, Finset.mem_univ _⟩
end Formalism.L2.Geo.Rec.StarEmbeddingNorm
