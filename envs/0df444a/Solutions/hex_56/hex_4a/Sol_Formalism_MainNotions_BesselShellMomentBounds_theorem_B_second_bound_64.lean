-- Prove2me | solution 1 for Formalism.MainNotions.BesselShellMomentBounds.theorem_B_second_bound_64
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:43:19.277229+00:00
-- url     : https://prove2.me/submissions/07709760-bd4c-45af-9a35-19ad347c4618

import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_af.hex_b7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RotatedWeightedBound
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Theorems.hex_af.hex_13.Thm_Formalism_MainNotions_BesselShellMomentBounds_toSig_inj
import Theorems.hex_f7.hex_e3.Thm_Formalism_MainNotions_BesselShellMomentBounds_card_places
import Theorems.hex_d0.hex_b8.Thm_Formalism_MainNotions_BesselShellMomentBounds_wPt_eq
import Theorems.hex_7d.hex_76.Thm_Formalism_MainNotions_BesselShellMomentBounds_point_embedding_of_boundary_point
import Theorems.hex_85.hex_c0.Thm_Formalism_HermitianLatticeCounting_Final_ExpansionTerms_component_total_sixty_four


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset NumberField
open Formalism Formalism.MainNotions Formalism.MainNotions.BesselShellMomentBounds
open Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.HermitianLatticeCounting.ExpansionTerms Formalism.MainNotions.S.Pv.Frames
namespace Formalism.MainNotions.BesselShellMomentBounds
theorem _root_.solution (D : D7) : Formalism.MainNotions.OnePlaceEstimates.PathWeightComponents D 64 := by
  classical
  intro T T' _ _
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  have hpos : ∀ γ : Point D.host.E (D.R.rS + 1), 0 ≤ (wPt D γ)⁻¹ := by
    intro γ
    rw [wPt_eq]
    unfold blockMinorWeight
    positivity
  rw [← ENNReal.ofReal_sum_of_nonneg (fun γ _ => hpos γ.1)]
  apply ENNReal.ofReal_le_ofReal
  have hinj : Function.Injective (fun γ : {γ : Point D.host.E (D.R.rS + 1) // IsBPt D T T' γ} => toSig γ.1) :=
    fun a b h => Subtype.ext (toSig_inj h)
  have h1 : ∑ γ ∈ s, (wPt D γ.1)⁻¹ = ∑ x ∈ s.image (fun γ => toSig γ.1), (blockMinorWeight x)⁻¹ := by
    rw [Finset.sum_image (fun a _ b _ h => hinj h)]
    exact Finset.sum_congr rfl (fun γ _ => by rw [wPt_eq])
  rw [h1, ← card_places]
  apply Formalism.HermitianLatticeCounting.Final.ExpansionTerms.component_total_sixty_four
  intro x hx
  obtain ⟨γ, _, rfl⟩ := Finset.mem_image.1 hx
  exact point_embedding_of_boundary_point D T T' γ.1 γ.2
end Formalism.MainNotions.BesselShellMomentBounds
