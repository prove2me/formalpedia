-- Prove2me | solution 1 for Formalism.MainNotions.StandardLattice.weylLaw_upper_eventually
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:40:11.137951+00:00
-- url     : https://prove2.me/submissions/4f7e8f08-c583-45bb-9d35-aedadf18d438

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
import Theorems.hex_7e.hex_ab.Thm_Formalism_MainNotions_StandardLattice_massIdentity_holds
import Theorems.hex_9e.hex_f9.Thm_Formalism_MainNotions_StandardLattice_lVal_pos
import Theorems.hex_a8.hex_c3.Thm_Formalism_MainNotions_StandardLattice_volume_eq_mass_at_rank
import Theorems.hex_0b.hex_8d.Thm_Formalism_MainNotions_StandardLattice_three_le_level_of_section_B
import Theorems.hex_0a.hex_59.Thm_Formalism_MainNotions_StandardLattice_one_le_scale_length
import Theorems.hex_d9.hex_2c.Thm_Formalism_MainNotions_StandardLattice_prod_over_tau_eq_prod_range
import Theorems.hex_e9.hex_64.Thm_Formalism_MainNotions_StandardLattice_count_plus_eq
import Theorems.hex_a6.hex_1b.Thm_Formalism_MainNotions_StandardLattice_count_minus_eq
import Theorems.hex_80.hex_5f.Thm_Formalism_MainNotions_StandardLattice_rank_eq_sum
import Theorems.hex_24.hex_40.Thm_Formalism_MainNotions_StandardLattice_formal_degree_line_eq
import Theorems.hex_e8.hex_8a.Thm_Formalism_MainNotions_StandardLattice_abs_param_sup_le
import Theorems.hex_a2.hex_73.Thm_Formalism_MainNotions_StandardLattice_abs_param_sup_nonneg
import Theorems.hex_37.hex_b1.Thm_Formalism_MainNotions_StandardLattice_mass_pos_alt
import Theorems.hex_32.hex_43.Thm_Formalism_MainNotions_StandardLattice_index_ratio_bounds
import Theorems.hex_80.hex_a1.Thm_Formalism_MainNotions_StandardLattice_one_le_column_sub_of_lt
import Theorems.hex_da.hex_6b.Thm_Formalism_MainNotions_StandardLattice_place_data_under_section_B
import Theorems.hex_d4.hex_e7.Thm_Formalism_MainNotions_StandardLattice_mass_eq_mass_mul_ratio_prod
import Theorems.hex_5b.hex_17.Thm_Formalism_MainNotions_StandardLattice_dual_degree_word_eq
import Theorems.hex_f0.hex_05.Thm_Formalism_BasicNotions_Ranks_k_ge
import Theorems.hex_a1.hex_94.Thm_Formalism_BasicNotions_Ranks_r_eq
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_84.hex_09.Thm_Formalism_LogVandermondeBounds_StandardLattice_UpperPlace_holds
import Theorems.hex_46.hex_a3.Thm_Formalism_LogVandermondeBounds_upper_place_bound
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
theorem _root_.solution (eps C0 C3 : ℝ) (h1 : 0 < eps) (h2 : eps < 1 / 52) (hC3 : 0 ≤ C3) :
    ∃ C : ℝ, ∀ (D : D7) (sc : Scale), sc.eps = eps → MassRatio₂ D → VolumeEqMass₂ D → PointsLemma D C3 → Conclusion4a D →
      PartFourSectionBData D sc C3 C0 →
      ∀ (Δ : ℝ) (w : ℕ → D.what₂.Tau → ℝ), DataB D sc C0 Δ w → ∀ u : D.what₂.Word,
        logXuD D u ≤ C * D.R.m * sc.L := by
  obtain ⟨C, hC⟩ := Formalism.LogVandermondeBounds.upper_place_bound eps (max C0 0) (max C3 1) h1 h2 (le_max_right _ _) (le_max_right _ _)
  refine ⟨C, fun D sc he h2b h2v h3 h4a h4B Δ w hB u => ?_⟩
  subst he
  let _ := D.host.cmStar
  have hk := D.R.k_ge
  have hm := D.R.two_le_m
  have hg := three_le_level_of_section_B D sc C0 Δ w hB
  have hpl := place_data_under_section_B D sc C0 Δ w hB u
  have hgap := (h4B Δ w hB).2.1
  obtain ⟨b1, b2, -, b4, b5, b6, b7, -⟩ := hB
  have hv : 0 < D.host.v := lt_of_lt_of_le Real.pi_pos b1
  have hL0 : 0 ≤ sc.L := le_trans zero_le_one (one_le_scale_length sc)
  obtain ⟨i1, i2, -, i4⟩ := index_ratio_bounds D h4a hg
  have hg1 : ∀ i, (1 : ℝ) ≤ (D.host.g i : ℝ) := fun i => by exact_mod_cast (D.host.g_prime i).one_lt.le
  have hmk : (D.R.m : ℝ) ≤ D.R.k := by exact_mod_cast (by have := D.R.m_add_three_le_k; omega : D.R.m ≤ D.R.k)
  have hexp : Real.exp (-(D.R.r : ℝ)) ≤ 1 / 3 := by
    have hr : (2 : ℝ) ≤ D.R.r := by exact_mod_cast (by have := D.R.r_eq; omega : 2 ≤ D.R.r)
    have e1 : Real.exp (-(D.R.r : ℝ)) ≤ Real.exp (-2) := Real.exp_le_exp.2 (by linarith)
    have e2 : (3 : ℝ) ≤ Real.exp 2 := by
      have := Real.add_one_le_exp (2 : ℝ); linarith
    have e3 : Real.exp (-2) = (Real.exp 2)⁻¹ := Real.exp_neg 2
    have e4 : (Real.exp 2)⁻¹ ≤ 1 / 3 := by
      rw [one_div]; exact inv_anti₀ (by norm_num) e2
    linarith
  have h3' : ∀ ρ : D.what₂.Tau, D.dsig ρ ≤
      4 * Formalism.LogVandermondeBounds.StandardLattice.dTau D.R.k D.R.m (Formalism.LogVandermondeBounds.StandardLattice.rowPar D.R.k (vN D ρ) (bN D ρ)) *
      (max C3 1 * ((D.R.k - 1 + D.R.m / 2 : ℕ) : ℝ) * ((D.R.m / 2 : ℕ) : ℝ) * ((D.R.k - 1 + D.R.m : ℕ) : ℝ) *
        (vN D ρ 0 + bN D ρ (D.R.m - 1))) ^ ((D.R.k - 1 + D.R.m / 2) * (D.R.m / 2)) := by
    intro ρ
    have h := (h3 (1 / 3) hexp (by norm_num) ρ (hgap ρ)).2
    rw [formal_degree_line_eq, count_plus_eq, count_minus_eq, rank_eq_sum] at h
    refine le_trans h ?_
    have hT := (Formalism.LogVandermondeBounds.StandardLattice.UpperPlace_holds sc.eps sc.x sc.eps_pos sc.one_lt_alt.le D.R.k D.R.m Δ (max C3 1)
      (uN D u ρ) (vN D ρ) (bN D ρ) (fun j => w j ρ) hm D.R.m_even (by omega) hmk b7 (le_max_right _ _) (hpl ρ)
      (fun i j hij hj => one_le_column_sub_of_lt D u ρ i j hij hj)).2.1
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine pow_le_pow_left₀ ?_ ?_ _
    · have := abs_param_sup_nonneg (rowLam D ρ); positivity
    · have a1 := abs_param_sup_nonneg (rowLam D ρ)
      have a2 := abs_param_sup_le D ρ
      have a3 : C3 ≤ max C3 1 := le_max_left _ _
      gcongr
  have key := hC sc.x sc.one_lt_alt.le D.R.f D.R.m D.R.k D.host.v Δ (D.host.g 0 : ℝ) (D.host.g 1 : ℝ)
    (fun n => uN D u (tauOf D n)) (fun n => vN D (tauOf D n)) (fun n => bN D (tauOf D n))
    (fun n j => w j (tauOf D n)) (DstarD D) (duStarU D u) (massI D D.R.k) (massI D D.R.r)
    (idxSig D (D.host.g 0) (D.host.g 1)) (idxPi D (D.host.g 0) (D.host.g 1))
    (fun M => Formalism.HermitianLatticesTheory.lValEta D.host.E M) (fun n => D.dsig (tauOf D n))
    (degree_pos_alt D) hm D.R.m_even (by omega) b4
    (le_trans b5 (Real.rpow_le_rpow_of_exponent_le sc.one_lt_alt.le (le_max_left _ _)))
    b1 b2 b7 (hg1 0) (hg1 1)
    (le_trans (b6 0).2 (mul_le_mul_of_nonneg_right (le_max_left _ _) hL0))
    (le_trans (b6 1).2 (mul_le_mul_of_nonneg_right (le_max_left _ _) hL0))
    (fun n _ => ⟨hpl (tauOf D n), fun i j hij hj => one_le_column_sub_of_lt D u (tauOf D n) i j hij hj⟩)
    (mass_pos_alt D h2b hv _ (by omega))
    (mass_pos_alt D h2b hv _ (by have := D.R.r_eq; omega)) i2 i1
    (fun M hM => ⟨lVal_pos D M (by have := (Finset.mem_Ico.1 hM).1; omega),
      massIdentity_holds D M (by have := (Finset.mem_Ico.1 hM).1; omega)⟩)
    (mass_eq_mass_mul_ratio_prod D h2b hv) i4
    (by
      unfold DstarD DstarP
      rw [volume_eq_mass_at_rank D h2v, prod_over_tau_eq_prod_range])
    (fun n _ => ⟨D.dsig_pos _, h3' (tauOf D n)⟩)
    (dual_degree_word_eq D u)
  exact key
end Formalism.MainNotions.StandardLattice
