-- Prove2me | solution 1 for Formalism.MainNotions.Lnk.nodes_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:06:27.707228+00:00
-- url     : https://prove2.me/submissions/cee72f6e-4cda-46c5-b7eb-0a9f750eb43f

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_48.hex_95.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_GaloisMapComplexConjugation
import Definitions.hex_7d.hex_4e.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_JointDModelAppliesUnitLattice
import Definitions.hex_e4.hex_41.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_SubThreeMulLogTwoLe
import Definitions.hex_1f.hex_c1.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SumLogPrimeFactorsLe
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3d.hex_66.Thm_Formalism_MainNotions_Lnk_gOfM_mem
import Theorems.hex_b2.hex_e0.Thm_Formalism_MainNotions_Lnk_gcode_gOfM
import Theorems.hex_e4.hex_c4.Thm_Formalism_MainNotions_Lnk_one_le_b
import Theorems.hex_f3.hex_ff.Thm_Formalism_MainNotions_Lnk_thick_iff
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Lnk
open Formalism.BasicNotions Formalism.D5 Formalism.FrobeniusOrbits Formalism.LFunctionChainParameters.LHost Formalism.RankGapBounds.WeightedMeanData
namespace Formalism.MainNotions.Lnk
theorem _root_.solution {D : D7} (L : SizeData₂ D) (hN : NumN_at L) : Nodes_at L := by
  intro e m T2 u0 w he hm hT2 hu0 hw hw1
  subst he; subst hm
  obtain ⟨hw2, hb', hthin, htop⟩ := hN
  have hx : 0 < L.sc.x := lt_trans one_pos L.sc.one_lt_alt
  have key : ∀ ρ : E0 × D.R.A, ∃ τ : D.what₂.Tau,
      ((D.eTau τ : D.R.Psi) : D.R.GG) = gOfM D.R.toFrame ρ := fun ρ =>
    ⟨D.eTau.symm ⟨gOfM D.R.toFrame ρ, gOfM_mem _ ρ⟩, by rw [Equiv.apply_symm_apply]⟩
  have hwρ : ∀ (j : Fin D.R.m) (ρ : E0 × D.R.A), InPhi ρ → ∀ τ : D.what₂.Tau,
      ((D.eTau τ : D.R.Psi) : D.R.GG) = gOfM D.R.toFrame ρ → w j ρ = wj D (j.val + 1) τ :=
    fun j ρ hρ τ h => hw j ρ τ (by rw [h, gcode_gOfM _ _ hρ])
  have hj : ∀ j : Fin D.R.m, 1 ≤ j.val + 1 ∧ j.val + 1 ≤ D.R.m := fun j => ⟨by omega, j.2⟩

  have cases3 : ∀ (j : Fin D.R.m) (ρ : E0 × D.R.A), InPhi ρ →
      (IsThickAt T2 u0 ρ ∧ L.sc.b ≤ w j ρ ∧ w j ρ ≤ L.sc.b + L.etaSz + 1) ∨
      (¬ IsThickAt T2 u0 ρ ∧ 1 ≤ w j ρ ∧ w j ρ ≤ 2 * L.sc.b') := by
    intro j ρ hρ
    obtain ⟨τ, hτ⟩ := key ρ
    rw [hwρ j ρ hρ τ hτ]
    by_cases hth : gOfM D.R.toFrame ρ ∈ D.host.thickPlaces
    · left
      exact ⟨(thick_iff D T2 u0 hT2 hu0 ρ hρ).2 hth,
        L.win_thick _ (hj j).1 (hj j).2 τ (by rw [hτ]; exact hth)⟩
    · right
      refine ⟨fun h => hth ((thick_iff D T2 u0 hT2 hu0 ρ hρ).1 h), ?_⟩
      by_cases htp : gOfM D.R.toFrame ρ ∈ D.host.topPlaces
      · unfold Host.topPlaces at htp
        obtain ⟨t, ht, htt⟩ := Finset.mem_image.mp htp
        have h := L.win_top _ (hj j).1 (hj j).2 τ ⟨t, ht⟩ (by rw [hτ]; exact htt.symm)
        have h1 := L.bT_ge ⟨t, ht⟩
        have h2 := htop ⟨t, ht⟩
        have h3 : 0 ≤ L.sc.b' / L.sc.x := div_nonneg (by linarith) hx.le
        constructor <;> linarith [h.1, h.2]
      · have h := L.win_thin _ (hj j).1 (hj j).2 τ
          (by rw [hτ]; exact ⟨gOfM_mem _ ρ, htp, hth⟩)
        constructor <;> linarith [h.1, h.2]
  have hb := one_le_b L.sc
  refine ⟨fun j ρ hρ => ?_, fun j ρ hth => ?_, fun j ρ hρ hth => ?_⟩
  · rcases cases3 j ρ hρ with h | h
    · linarith [h.2.1]
    · exact h.2.1
  · have hρ : InPhi ρ := by
      unfold IsThickAt at hth
      obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hth
      rfl
    rcases cases3 j ρ hρ with h | h
    · exact h.2
    · exact absurd hth h.1
  · rcases cases3 j ρ hρ with h | h
    · exact absurd h.1 hth
    · exact h.2.2
end Formalism.MainNotions.Lnk
