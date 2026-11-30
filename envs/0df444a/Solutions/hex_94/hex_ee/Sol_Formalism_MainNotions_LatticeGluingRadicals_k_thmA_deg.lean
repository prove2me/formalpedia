-- Prove2me | solution 1 for Formalism.MainNotions.LatticeGluingRadicals.k_thmA_deg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:43:31.833798+00:00
-- url     : https://prove2.me/submissions/a83851b8-14e4-475d-bdbc-056efd37a9fb

import Mathlib
import Definitions.hex_42.hex_45.Def_Formalism_GelfandTransference_HadamardGelfand_Hadamard
import Definitions.hex_82.hex_fc.Def_Formalism_FlagUnipotentLattices_SignaturePreservingEntryNorms
import Definitions.hex_4e.hex_c6.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualBasic
import Definitions.hex_ae.hex_d2.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualLattice
import Definitions.hex_e3.hex_58.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualOrthSum
import Definitions.hex_78.hex_6c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IndexBasic
import Definitions.hex_8b.hex_79.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocBasic
import Definitions.hex_d7.hex_ae.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobalAssemblyOfStatements
import Definitions.hex_cd.hex_88.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GluingLemmasAndTheorems
import Definitions.hex_6e.hex_dc.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SignatureConjugationInvariant
import Definitions.hex_95.hex_82.Def_Formalism_SharpRestriction_CuspSpanNormBounds_JExistsNatSmulMemL
import Definitions.hex_09.hex_db.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MExistsNatSmulMem
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Theorems.hex_2a.hex_4d.Thm_Formalism_MainNotions_LatticeGluingRadicals_p_starConj
import Theorems.hex_9b.hex_c7.Thm_Formalism_MainNotions_LatticeGluingRadicals_p_posX
import Theorems.hex_03.hex_06.Thm_Formalism_MainNotions_LatticeGluingRadicals_p_rankV
import Theorems.hex_98.hex_cc.Thm_Formalism_MainNotions_LatticeGluingRadicals_a_HNd
import Theorems.hex_78.hex_ab.Thm_Formalism_MainNotions_LatticeGluingRadicals_m_thmA_deg
import Theorems.hex_1f.hex_de.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_Hp_orthXplus
import Theorems.hex_d6.hex_34.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_Th_le_Hp
import Theorems.hex_4a.hex_64.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_finrank_Th
import Theorems.hex_ab.hex_36.Thm_P2M_Formalism_MainNotions_LatticeGluingRadicals_c_finrank_Th___48b78e38b5e1
import Theorems.hex_19.hex_46.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_Thp_le_La
import Theorems.hex_16.hex_69.Thm_P2M_Formalism_MainNotions_LatticeGluingRadicals_c_Th___sup_X_694fc6f85313
import Theorems.hex_c1.hex_c0.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_thmA_ranks
import Theorems.hex_7d.hex_38.Thm_Formalism_MainNotions_LatticeGluingRadicals_g_le_span
import Theorems.hex_f5.hex_e5.Thm_Formalism_MainNotions_LatticeGluingRadicals_g_span_La
import Theorems.hex_dd.hex_c8.Thm_Formalism_MainNotions_LatticeGluingRadicals_h_latDet_pos
import Theorems.hex_31.hex_32.Thm_Formalism_MainNotions_LatticeGluingRadicals_h_latDet_Psi
import Theorems.hex_02.hex_2b.Thm_Formalism_MainNotions_LatticeGluingRadicals_h_Hp_inf_X
import Theorems.hex_3e.hex_ab.Thm_Formalism_MainNotions_LatticeGluingRadicals_h_existsW
import Theorems.hex_5d.hex_f1.Thm_Formalism_MainNotions_LatticeGluingRadicals_radical_positive_definite
import Theorems.hex_ff.hex_d3.Thm_Formalism_MainNotions_LatticeGluingRadicals_z_gS_pos
import Theorems.hex_09.hex_b1.Thm_Formalism_MainNotions_LatticeGluingRadicals_lattice_lemma_one
import Theorems.hex_54.hex_64.Thm_Formalism_MainNotions_LatticeGluingRadicals_j_finrank
import Theorems.hex_88.hex_f4.Thm_Formalism_MainNotions_LatticeGluingRadicals_k_kappa_ge
import Theorems.hex_a7.hex_29.Thm_Formalism_MainNotions_LatticeGluingRadicals_k_dec
import Theorems.hex_2c.hex_65.Thm_Formalism_MainNotions_LatticeGluingRadicals_k_oneside
import Theorems.hex_da.hex_2f.Thm_Formalism_MainNotions_LatticeGluingRadicals_k_pair_symm
import Theorems.hex_8e.hex_3c.Thm_Formalism_MainNotions_LatticeGluingRadicals_k_Th_swap
import Theorems.hex_12.hex_da.Thm_Formalism_MainNotions_LatticeGluingRadicals_k_radL_swap
import Theorems.hex_d4.hex_3f.Thm_Formalism_MainNotions_LatticeGluingRadicals_k_qbound
import Theorems.hex_d1.hex_d0.Thm_Formalism_MainNotions_LatticeGluingRadicals_lemma_one_det_index_le_gram_div
import Theorems.hex_26.hex_7b.Thm_Formalism_MainNotions_LatticeGluingRadicals_k_sqrt_prod
import Theorems.hex_ef.hex_28.Thm_Formalism_MainNotions_LatticeGluingRadicals_radical_setting_second
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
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
open Formalism Formalism.MainNotions Formalism.MainNotions.LatticeGluingRadicals
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.MainNotions.LatticeGluingRadicals
theorem _root_.solution (D : D7) (u : D.what₂.Word) (T' : ℕ) (Λ : VanishingOnXAndXPlusGluing.LatS D) (F : VanishingOnXAndXPlusGluing.FlS D (Tu D u))
    (F' F'' : VanishingOnXAndXPlusGluing.FlS D T') (β : (hS D).V ≃ₗ[D.host.E] (hS D).V)
    (hF : FixedHyp D Λ F) (hPr : PrimeHyp D u T') (hT' : IsTerm Λ (gS D) F F') (hT'' : IsTerm Λ (gS D) F F'')
    (hP : IsPair Λ F F' F'' β (gS D)) (hs : 2 ≤ s0 Λ F F' F'' β D.R.k) (hnd : ¬ BNondeg Λ F F' F'' β) :
    latDet (hS D) (Mlat Λ F F' F'' β (gS D)) * (iIdx Λ (gS D) F F' : ℝ) * (iIdx Λ (gS D) F F'' : ℝ) ≤
      (2 / ((gS D : ℕ) : ℝ)) ^ ((s0 Λ F F' F'' β D.R.k - 2) * D.R.f) *
        Real.sqrt (G0 Λ (gS D) F F' * G0 Λ (gS D) F F'') * (((Tu D u : ℕ) : ℝ) ^ D.R.f)⁻¹ *
        placeProd (fun τ : D.host.E →+* ℂ =>
          onePlusChSh (Tu D u) T' F F' τ * onePlusChSh (Tu D u) T' F F'' τ) := by
  have h0 : 0 < Tu D u := lt_of_lt_of_le (by norm_num) hPr.2.1
  have h0' : 0 < T' := lt_of_lt_of_le (by norm_num) hPr.2.2.2.1
  have hg : 0 < gS D := z_gS_pos D
  have hk : 1 ≤ D.R.k := by have := D.R.m_add_three_le_k; omega
  have hc := p_starConj D
  have hΛ := hF.1
  have hz := hF.2.2.1
  have hU' : HU Λ F F' := a_HU Λ hΛ F F' hz.2 hT'.1.2
  have hU'' : HU Λ F F'' := a_HU Λ hΛ F F'' hz.2 hT''.1.2
  have hN' : HNd F F' := a_HNd F F' hT'.2.2
  have hN'' : HNd F F'' := a_HNd F F'' hT''.2.2
  have hPos := p_posX D _ h0 F
  have hPos' := p_posX D _ h0' F'
  have hPos'' := p_posX D _ h0' F''
  have rk' := (radical_positive_definite D u T' Λ F F' hF hPr hT').1
  have rk'' := (radical_positive_definite D u T' Λ F F'' hF hPr hT'').1
  obtain ⟨W, hW⟩ := h_existsW D (Tu D u) F h0
  have hA2 := radical_setting_second D u T' Λ F F' F'' β hF hPr hT' hT'' hP hs W hW
  obtain ⟨r1, r2⟩ := c_thmA_ranks hP hU' hN' hU'' hN'' hPos'' (by exact_mod_cast h0.ne') D.R.k (p_rankV D)
    rk' rk'' hk hnd
  have eTh : finrank D.host.E (Th'' Λ F F' F'' β) = finrank D.host.E (Th Λ F F' F'' β) := by
    rw [c_finrank_Th'' hU' hN', ← c_finrank_Th hU'' hN'']
  have hP' := k_pair_symm hP
  obtain ⟨Nr₂, n2, c2, b1⟩ := k_oneside hc hΛ h0 h0' hg hz hT'.1 hT''.1 hT'.2.2 hT''.2.2 hP hPos hPos'' r1
  obtain ⟨Nr₁, n1, c1, b2⟩ := k_oneside hc hΛ h0 h0' hg hz hT''.1 hT'.1 hT''.2.2 hT'.2.2 hP' hPos hPos'
    (by rw [k_radL_swap hP, k_Th_swap hP, r2, eTh])
  have s' := (g_span_La Λ F F' (gS D) hΛ (c_Thp_le_La hU')).1
  have s'' := (g_span_La Λ F F'' (gS D) hΛ (c_Thp_le_La hU'')).1
  have hL' : La Λ (gS D) F F' ≤ toO (hS D) (Hp Λ F F') := s' ▸ g_le_span _
  have hL'' : La Λ (gS D) F F'' ≤ toO (hS D) (Hp Λ F F'') := s'' ▸ g_le_span _
  have e₁ : latDet (hS D) (Psi Λ F F' F'' β W (La Λ (gS D) F F')) =
      latDet (hS D) (rankOnePart Λ (gS D) F F' F'' β) * latDet (hS D) (k_Q Λ (gS D) F F' F'' β) := by
    rw [← k_dec hΛ hg hz hT'.1 hT'.2.2 hPos]
    exact h_latDet_Psi (Λ := Λ) (F' := F') (F'' := F'') (β := β) hW (c_Hp_orthXplus Λ hU')
      (h_Hp_inf_X hU' hN') c_Th_le_Hp rfl hL'
  have e₂ : latDet (hS D) (Psi Λ F F' F'' β W (La Λ (gS D) F F'')) =
      latDet (hS D) (rankOnePart Λ (gS D) F F'' F' β.symm) * latDet (hS D) (k_Q Λ (gS D) F F'' F' β.symm) := by
    rw [← k_dec hΛ hg hz hT''.1 hT''.2.2 hPos]
    exact h_latDet_Psi (Λ := Λ) (F' := F') (F'' := F'') (β := β) hW (c_Hp_orthXplus Λ hU'')
      (h_Hp_inf_X hU'' hN'') (c_Th_le_Hp (F' := F'') (F'' := F') (β := β.symm))
      (by rw [k_Th_swap hP]; exact c_Th''_sup_X) hL''
  have hK₁ : ∀ τ : D.host.E →+* ℂ, 0 < onePlusChSh (Tu D u) T' F F' τ := fun τ =>
    lt_of_lt_of_le zero_lt_one (k_kappa_ge hc h0 h0' F F' hz.2 hT'.1.2 hT'.2.2 hPos τ)
  have hK₂ : ∀ τ : D.host.E →+* ℂ, 0 < onePlusChSh (Tu D u) T' F F'' τ := fun τ =>
    lt_of_lt_of_le zero_lt_one (k_kappa_ge hc h0 h0' F F'' hz.2 hT''.1.2 hT''.2.2 hPos τ)
  have sq₁ : placeProd (fun τ : D.host.E →+* ℂ => onePlusChSh (Tu D u) T' F F' τ) ^ 2 =
      ∏ τ : D.host.E →+* ℂ, onePlusChSh (Tu D u) T' F F' τ :=
    Real.sq_sqrt (Finset.prod_nonneg fun τ _ => (hK₁ τ).le)
  have sq₂ : placeProd (fun τ : D.host.E →+* ℂ => onePlusChSh (Tu D u) T' F F'' τ) ^ 2 =
      ∏ τ : D.host.E →+* ℂ, onePlusChSh (Tu D u) T' F F'' τ :=
    Real.sq_sqrt (Finset.prod_nonneg fun τ _ => (hK₂ τ).le)
  rw [k_sqrt_prod] at b1 b2
  have q := k_qbound hc hΛ hF.2.1 hg hz hT'.1 hT''.1 hT'.2.2 hT''.2.2 hP hPos hPos'' D.R.k rk' rk'' r1 r2
  rw [j_finrank] at q
  have q' : ((gS D : ℕ) : ℝ) ^ (2 * D.R.f * (s0 Λ F F' F'' β D.R.k - 2)) ≤
      4 ^ ((s0 Λ F F' F'' β D.R.k - 2) * D.R.f) * latDet (hS D) (k_Q Λ (gS D) F F' F'' β) *
        latDet (hS D) (k_Q Λ (gS D) F F'' F' β.symm) := by
    have e1 : 2 * D.R.f * (s0 Λ F F' F'' β D.R.k - 2) = (s0 Λ F F' F'' β D.R.k - 2) * (2 * D.R.f) := by ring
    have e2 : (4 : ℝ) ^ ((s0 Λ F F' F'' β D.R.k - 2) * D.R.f) =
        2 ^ ((s0 Λ F F' F'' β D.R.k - 2) * (2 * D.R.f)) := by
      have : (s0 Λ F F' F'' β D.R.k - 2) * (2 * D.R.f) = 2 * ((s0 Λ F F' F'' β D.R.k - 2) * D.R.f) := by ring
      have gen : ∀ N : ℕ, (4 : ℝ) ^ N = 2 ^ (2 * N) := fun N => by rw [pow_mul]; norm_num
      rw [this, gen]
    rw [e1, e2]
    exact q
  exact m_thmA_deg D Λ (gS D) hg h0 F F' F'' β W hA2 hK₁ hK₂ _ _ _ _ (Nr₁ : ℝ) (Nr₂ : ℝ)
    (h_latDet_pos _) (h_latDet_pos _) (h_latDet_pos _) (h_latDet_pos _)
    (by exact_mod_cast n1) (by exact_mod_cast n2) e₁ e₂
    (lemma_one_det_index_le_gram_div D Λ (gS D) F F' (lattice_lemma_one D u T' Λ F F' hF hPr hT') Nr₁ n1 c1)
    (lemma_one_det_index_le_gram_div D Λ (gS D) F F'' (lattice_lemma_one D u T' Λ F F'' hF hPr hT'') Nr₂ n2 c2)
    (by rw [sq₂]; exact b1) (by rw [sq₁]; exact b2) q'
end Formalism.MainNotions.LatticeGluingRadicals
