-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.LevGap.bijective_Psi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T11:04:44.051616+00:00
-- url     : https://prove2.me/submissions/59ec965d-4b72-4f2d-ba05-22820bb6a438

import Definitions.hex_cc.hex_f7.Def_Formalism_LocalRingCardinality_SpanPowerMembership_PlacesOverNcardOfSplitInj
import Definitions.hex_6f.hex_03.Def_Formalism_LocalRingCardinality_SpanPowerMembership_RankRecordRowDimensionZero
import Definitions.hex_5b.hex_a9.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapFacts
import Definitions.hex_01.hex_9b.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapSplit
import Theorems.hex_96.hex_43.Thm_Formalism_MainNotions_Gaps_LevGap_bijective_underPl_pullPl
import Theorems.hex_87.hex_ce.Thm_Formalism_MainNotions_Gaps_LevGap_conj_eq_sigmaOf
import Theorems.hex_7e.hex_61.Thm_Formalism_MainNotions_Gaps_LevGap_sigmaOf_mul
import Theorems.hex_69.hex_68.Thm_Formalism_MainNotions_Gaps_LevGap_sigmaOf_injective
import Theorems.hex_bb.hex_ed.Thm_Formalism_MainNotions_Gaps_LevGap_conj_conj
import Theorems.hex_3e.hex_6c.Thm_Formalism_MainNotions_Gaps_LevGap_mem_F_iff
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_f1.hex_a7.Thm_Formalism_FrobeniusOrbits_hostE_isGalois
import Theorems.hex_39.hex_42.Thm_Formalism_FrobeniusOrbits_mem_Psi_iff
import Theorems.hex_c0.hex_ae.Thm_Formalism_HC_Frame_mem_Psi_iff
import Theorems.hex_61.hex_7d.Thm_Formalism_HC_HostAx_hostE_isGalois
import Theorems.hex_f5.hex_7f.Thm_Formalism_HC_HostRaw_conj_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.LevGap
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.FrobeniusOrbits Formalism.MainNotions.Gaps.LG
open scoped Pointwise
variable {R : Ranks} (H : Host R)
namespace Formalism.MainNotions.Gaps.LevGap
theorem _root_.solution (p : ℕ) (hp : p.Prime)
    (hs : {v : HeightOneSpectrum (𝓞 H.E) | (p : 𝓞 H.E) ∈ v.asIdeal}.ncard = Module.finrank ℚ H.E)
    (w : HeightOneSpectrum (𝓞 H.E)) (hw : (p : 𝓞 H.E) ∈ w.asIdeal) :
    Function.Bijective (fun τ : ↥(R.Psi) => (⟨underPl H.F (pullPl (H.sigmaOf (τ : R.GG)) w),
      (natCast_mem_underPl H.F _ p).2 ((natCast_mem_pullPl _ w p).2 hw)⟩ : PlT H p)) := by
  have := H.hostE_isGalois
  refine bijective_underPl_pullPl H.conj (mem_F_iff H) (conj_conj H) p hp hs
    (fun τ : ↥(R.Psi) => H.sigmaOf (τ : R.GG)) ((sigmaOf_injective H).comp Subtype.val_injective) ?_ ?_ w hw
  · intro i j h
    rw [conj_eq_sigmaOf, ← sigmaOf_mul] at h
    have h1 := sigmaOf_injective H h
    have hi : (i : R.GG).1.2 = 1 := (Formalism.HC.Frame.mem_Psi_iff _).1 i.2
    have hj : (j : R.GG).1.2 = 1 := (Formalism.HC.Frame.mem_Psi_iff _).1 j.2
    have h2 : (j : R.GG).1.2 = (i : R.GG).1.2 * (-1) := by rw [h1]; rfl
    rw [hi, hj] at h2
    exact absurd h2 (by decide)
  · intro ρ
    obtain ⟨g, rfl⟩ := (H.gal).symm.surjective ρ
    rcases Int.units_eq_one_or g.1.2 with hg | hg
    · exact Or.inl ⟨⟨g, (Formalism.HC.Frame.mem_Psi_iff _).2 hg⟩, rfl⟩
    · refine Or.inr ⟨⟨g * R.cc, (Formalism.HC.Frame.mem_Psi_iff _).2 ?_⟩, sigmaOf_mul H g (R.cc)⟩
      show g.1.2 * (-1) = 1
      rw [hg]; decide
end Formalism.MainNotions.Gaps.LevGap
