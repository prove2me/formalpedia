-- Prove2me | solution 1 for Formalism.MainNotions.StandardLattice.parameter_gap_under_section_B
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T13:09:20.942184+00:00
-- url     : https://prove2.me/submissions/17b421f2-d113-48bb-9936-7f253a66da12

import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_e4.hex_03.Def_Formalism_GL3MeanSquares_GenusMassVolumeResults
import Definitions.hex_31.hex_8f.Def_Formalism_GL3MeanSquares_GlobalBoundRefinementResults
import Definitions.hex_87.hex_76.Def_Formalism_HermitianLattices_FinalMass
import Definitions.hex_62.hex_ea.Def_Formalism_GL3MeanSquares_FinalB
import Definitions.hex_1d.hex_42.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_InclusionInjective
import Definitions.hex_ce.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Spaces
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Theorems.hex_95.hex_24.Thm_Formalism_MainNotions_StandardLattice_line_param_apply
import Theorems.hex_8b.hex_e0.Thm_Formalism_MainNotions_StandardLattice_line_sign_apply
import Theorems.hex_ed.hex_27.Thm_Formalism_MainNotions_StandardLattice_exponent_pos_of_rank_le_pow
import Theorems.hex_f0.hex_05.Thm_Formalism_BasicNotions_Ranks_k_ge
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_ca.hex_17.Thm_Formalism_HermitianLattices_GenusMassVolumes_least_noncompact_gap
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
open Formalism Formalism.MainNotions Formalism.MainNotions.StandardLattice
open NumberField Formalism.BasicNotions Finset
namespace Formalism.MainNotions.StandardLattice
theorem _root_.solution (D : D7) (sc : Scale) (C0 Δ : ℝ) (w : ℕ → D.what₂.Tau → ℝ) (hB : DataB D sc C0 Δ w)
    (ρ : D.what₂.Tau) : GapAtLeast (rowSgn D) (rowLam D ρ) ((D.R.r : ℝ) ^ 19 * (D.R.f : ℝ) ^ 5 * sc.L / C0) := by
  obtain ⟨-, -, -, -, h5, -, h7, h8, -, -, -, -, -, -, h15, h16⟩ := hB
  have hk := D.R.k_ge
  have hC0 := exponent_pos_of_rank_le_pow D sc C0 h5
  have hx : 0 < sc.x := lt_trans one_pos sc.one_lt_alt
  have hL : 0 ≤ sc.L := by unfold Scale.L; exact (Real.rpow_pos_of_pos hx _).le
  have hb0 : 0 < bN D ρ 0 := by
    have h1 := (h15 ρ).1
    have h2 : 0 < (D.R.k : ℝ) * (4 * Δ) := by
      have : (0 : ℝ) < D.R.k := by exact_mod_cast (by omega : 0 < D.R.k)
      positivity
    have h3 : 0 < bN D ρ 0 / sc.x := lt_of_lt_of_le h2 h1
    by_contra hn
    exact absurd h3 (not_lt.2 (div_nonpos_of_nonpos_of_nonneg (not_lt.1 hn) hx.le))
  have key := Formalism.HermitianLattices.GenusMassVolumes.least_noncompact_gap D.R.k D.R.m (vN D ρ) (bN D ρ)
    ((D.R.r : ℝ) ^ 19 * (D.R.f : ℝ) ^ 5 * sc.L / C0)
    (by omega) (by positivity) (fun i hi => (h8 ρ i hi).1) hb0 (fun j hj => h16 ρ j hj)
  intro a b hab
  rw [line_sign_apply, line_sign_apply] at hab
  rw [line_param_apply, line_param_apply]
  rcases lt_trichotomy a.val b.val with h | h | h
  · exact (key a.val b.val h b.2 hab).trans (le_abs_self _)
  · exact absurd (by rw [h]) hab
  · rw [abs_sub_comm]
    exact (key b.val a.val h a.2 hab.symm).trans (le_abs_self _)
end Formalism.MainNotions.StandardLattice
