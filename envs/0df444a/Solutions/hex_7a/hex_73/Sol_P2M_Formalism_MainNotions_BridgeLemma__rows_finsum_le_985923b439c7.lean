-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__rows_finsum_le_985923b439c7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:04:33.465355+00:00
-- url     : https://prove2.me/submissions/1c217e5b-4dd6-4633-b213-2f998fedba43

import Definitions.hex_8f.hex_06.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsDef
import Definitions.hex_70.hex_1d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsSiz
import Theorems.hex_5e.hex_99.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_psi_nonneg_5eb58b516430
import Theorems.hex_b5.hex_83.Thm_Formalism_HermitianLatticeCounting_Final_LatticeSumBounds_latticeSum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticeCounting Formalism.MainNotions.BridgeLemma
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Classical
namespace Formalism.MainNotions.BridgeLemma₂
theorem _root_.solution {κ : Type} [Fintype κ] (Λ : AddSubgroup (κ → ℂ))
    (hΛ : ∀ x ∈ Λ, x ≠ 0 → 1 ≤ ∏ v, ‖x v‖) (T : Finset (κ → ℂ)) (hT : ∀ y ∈ T, y ∈ Λ) :
    ∑ y ∈ T, sumOfSquaredModuli y ≤ (41 : ℝ) ^ Fintype.card κ := by
  obtain ⟨hs, hle⟩ := Formalism.HermitianLatticeCounting.Final.LatticeSumBounds.latticeSum κ Λ 1 le_rfl hΛ
  have e : ∑ y ∈ T.subtype (fun y => y ∈ Λ), sumOfSquaredModuli (y : κ → ℂ) = ∑ y ∈ T, sumOfSquaredModuli y :=
    Finset.sum_subtype_of_mem (fun y => sumOfSquaredModuli y) hT
  rw [← e]
  have h1 : ∑ y ∈ T.subtype (fun y => y ∈ Λ), sumOfSquaredModuli (y : κ → ℂ) ≤
      ∑' y : Λ, ∏ v, ((max 1 (‖(y : κ → ℂ) v‖ / 1)) ^ 3)⁻¹ :=
    Summable.sum_le_tsum (f := fun y : Λ => ∏ v, ((max 1 (‖(y : κ → ℂ) v‖ / 1)) ^ 3)⁻¹) _
      (fun y _ => rows_psi_nonneg (y : κ → ℂ)) hs
  refine h1.trans (hle.trans ?_)
  norm_num
end Formalism.MainNotions.BridgeLemma₂
