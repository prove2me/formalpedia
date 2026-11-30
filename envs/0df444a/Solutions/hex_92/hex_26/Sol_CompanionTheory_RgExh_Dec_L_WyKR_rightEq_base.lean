-- Prove2me | solution 1 for CompanionTheory.RgExh.Dec.L.WyKR.rightEq_base
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T16:02:59.482881+00:00
-- url     : https://prove2.me/submissions/dc574690-857a-4f5b-b6da-f49c4add521c

import Definitions.hex_ae.hex_39.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_RightKTypes_CoefFam
import Definitions.hex_9d.hex_43.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_RightKTypes_BaseAct

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped InnerProductSpace
open CompanionTheory CompanionTheory.RgExh CompanionTheory.RgExh.Dec CompanionTheory.RgExh.Dec.L CompanionTheory.RgExh.Dec.L.WyKR
open CompanionTheory.RgExh CompanionTheory.RgExh.Dec ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
variable {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {D : Submodule ℂ H} {E : Fin n → Fin n → Module.End ℂ D}
namespace CompanionTheory.RgExh.Dec.L.WyKR
theorem _root_.solution (hK : CompanionTheory.D.LK.IsKMod ε σ D E) (hU : Formalism.MainNotions.S.IsURepOn (Formalism.MainNotions.S.UJset ε) σ) :
    RightEq (baseAct hK hU) (fun ξ : D => baseCoef σ D (ξ : H)) := by
  intro i v g k
  show ⟪(i : H), σ (S7.toM g * S7.toMK k) (v : H)⟫_ℂ = ⟪(i : H), σ (S7.toM g) (σ (S7.toMK k) (v : H))⟫_ℂ
  rw [hU.1.2 _ g.2 _ (k : S7.UJ ε).2]
  rfl
end CompanionTheory.RgExh.Dec.L.WyKR
