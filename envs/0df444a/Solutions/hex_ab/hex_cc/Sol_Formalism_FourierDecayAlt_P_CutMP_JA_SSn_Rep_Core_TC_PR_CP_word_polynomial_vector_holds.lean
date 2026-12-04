-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.CP.word_polynomial_vector_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T13:22:39.733494+00:00
-- url     : https://prove2.me/submissions/cd22fbc2-20be-4182-8674-6e11a49692d1

import Definitions.hex_a1.hex_62.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRCoreCut
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_16.hex_46.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRCPWordAsm
import Theorems.hex_cf.hex_f4.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_PR_CP_WA_glc_of_kl
import Theorems.hex_5b.hex_19.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_PR_CP_WA_kl_of_glc
import Theorems.hex_a9.hex_90.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_PR_CP_WA_glc_of_gwc
import Theorems.hex_74.hex_6f.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_PR_CP_WA_kl_single
import Theorems.hex_1b.hex_b1.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_PR_CP_WA_kl_decomp
import Theorems.hex_41.hex_77.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_PR_CP_WA_rc_add
import Theorems.hex_d7.hex_2b.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_PR_CP_WA_rc_smul
import Theorems.hex_5e.hex_a3.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_PR_CP_WA_rc_lincomb
import Theorems.hex_03.hex_38.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_PR_CP_WA_wordR_nil
import Theorems.hex_fb.hex_5e.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_PR_CP_WA_wordR_cons
import Theorems.hex_9e.hex_b7.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_PR_CP_WA_word_smooth
import Theorems.hex_b1.hex_d7.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_PR_CP_WA_glc_getD
import Theorems.hex_f8.hex_4b.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_PR_CP_WA_glc_set
import Theorems.hex_d3.hex_b5.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_PR_CP_WA_glc_comm
import Theorems.hex_5b.hex_15.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_PR_CP_WA_word_left
import Theorems.hex_4e.hex_54.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_PR_CP_WA_word_comm
import Theorems.hex_cf.hex_de.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_PR_CP_WA_psv_congr
import Theorems.hex_79.hex_d8.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_PR_CP_WA_psc_add
import Theorems.hex_c8.hex_1f.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_PR_CP_WA_psc_smul
import Theorems.hex_99.hex_b9.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_PR_CP_WA_psc_lin
import Theorems.hex_31.hex_50.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_PR_CP_WA_psc_dz
import Theorems.hex_fd.hex_41.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_PR_CP_WA_psc_dzb
import Theorems.hex_36.hex_a1.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_PR_CP_WA_psc_const
import Theorems.hex_ef.hex_82.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_PR_CP_WA_ps_const
import Theorems.hex_34.hex_91.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_PR_CP_WA_psc_fsum
import Theorems.hex_8d.hex_12.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_PR_CP_WA_glc_lincomb
import Theorems.hex_2a.hex_98.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_PR_CP_WA_glc_add
import Theorems.hex_e3.hex_7d.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_PR_CP_WA_glc_smul
import Theorems.hex_63.hex_71.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_succ
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
import Theorems.hex_cc.hex_c9.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_z_mem
import Theorems.hex_d0.hex_b6.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_L2_zero
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_6b.hex_ce.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_succ
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_35.hex_ec.Thm_Formalism_FourierDecayAlt_P_Mx8_z_mem
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_00.hex_02.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_succ
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_46.hex_3e.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_succ
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_5b.hex_9f.Thm_Formalism_FourierDecayAlt_P_Qx8_Dp_open
import Theorems.hex_ab.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_zero
import Theorems.hex_e7.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx8_Rep_zero
import Theorems.hex_79.hex_b9.Thm_Formalism_FourierDecayAlt_P_Qx8_slice_smooth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q NumberField
open scoped ComplexConjugate Matrix
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SSn Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.CP
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open WA
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.CP
theorem _root_.solution : WordPSVOfCut := by
  intro hLin hS hC hLeft hRight hSec hDec hPS Wp Wq _ _ _ _ _ _ P Bs hpl hk hsec Φ X₀ hX₀ c hc
  have hTT : Tz P.k P.r Bs.z * Tz P.k P.r Bs.z' = P.TT := by rw [hpl.2.2.2.1, hpl.2.2.2.2.1]; rfl
  have hTpos : 0 < P.TT := hTT ▸ mul_pos Bs.T_pos Bs.T'_pos
  have hk1 : 1 ≤ P.k := by omega
  have hmu : ∀ ζ, NF.muZ P.k P.r Bs.μsec ζ = mu0 P.k P.r Bs.z Bs.z' ζ := fun ζ => by rw [hsec]; rfl
  have hDo : IsOpen (Dp P.k P.r Bs.z Bs.z') := Qx5.Dp_open _ _ _ _
  have hJs : Q.SmoothLev P.k P.r (Fin.last P.r) (Dp P.k P.r Bs.z Bs.z')
      ((Φ : Q.Fn P.k P.r (Wq →L[ℂ] Wp)) c) := Qx5.slice_smooth Φ.2 hc
  have hJl : ∀ h ∈ UWset P.k P.r Bs.z, ∀ g ∈ Q.Glev P.k P.r (Fin.last P.r) ∩ Dp P.k P.r Bs.z Bs.z',
      (Φ : Q.Fn P.k P.r (Wq →L[ℂ] Wp)) c (h * g) = (Bs.π h).comp ((Φ : Q.Fn P.k P.r (Wq →L[ℂ] Wp)) c g) := by
    intro h hh g hg
    have e := Φ.2.2.2 (c, g) ⟨hc, hg.1, hg.2⟩ h hh 1 (Qx8.uw_one Bs.z')
    rw [Matrix.mul_one, Bs.π'_rep.1] at e
    rw [e]; ext v; simp
  have hJr : ∀ h ∈ UWset P.k P.r Bs.z', ∀ g ∈ Q.Glev P.k P.r (Fin.last P.r) ∩ Dp P.k P.r Bs.z Bs.z',
      (Φ : Q.Fn P.k P.r (Wq →L[ℂ] Wp)) c (g * h) = ((Φ : Q.Fn P.k P.r (Wq →L[ℂ] Wp)) c g).comp (Bs.π' h) := by
    intro h hh g hg
    have e := Φ.2.2.2 (c, g) ⟨hc, hg.1, hg.2⟩ 1 (Qx8.uw_one Bs.z) h hh
    rw [Matrix.one_mul, Bs.π_rep.1] at e
    rw [e]; ext v; simp
  have hDl : ∀ h ∈ UWset P.k P.r Bs.z, ∀ g ∈ Dp P.k P.r Bs.z Bs.z', h * g ∈ Dp P.k P.r Bs.z Bs.z' := by
    intro h hh g hg
    have e := Qx5.GG_inv hh (Qx8.uw_one Bs.z') g
    rw [Matrix.mul_one] at e
    show 0 < Q.GGl P.k P.r Bs.z Bs.z' (h * g)
    rw [e]; exact hg
  have hDr : ∀ h ∈ UWset P.k P.r Bs.z', ∀ g ∈ Dp P.k P.r Bs.z Bs.z', g * h ∈ Dp P.k P.r Bs.z Bs.z' := by
    intro h hh g hg
    have e := Qx5.GG_inv (Qx8.uw_one Bs.z) hh g
    rw [Matrix.one_mul] at e
    show 0 < Q.GGl P.k P.r Bs.z Bs.z' (g * h)
    rw [e]; exact hg
  set J := (Φ : Q.Fn P.k P.r (Wq →L[ℂ] Wp)) c with hJ
  have hWs := word_smooth hS hDo hJs
  have hWl := word_left hS hDo hDl hJs hJl
  have main : ∀ n : ℕ, ∀ w : List (Q.Mx P.k P.r), w.length = n → (∀ Z ∈ w, GLc P.k P.r Z) →
      PSV P.TT (fun ζ => wordR w J (mu0 P.k P.r Bs.z Bs.z' ζ)) := by
    intro n
    induction n with
    | zero =>
      intro w hl _
      rw [List.length_eq_zero_iff.mp hl]
      refine psv_congr (fun ζ hζ => ?_) (psc_const hPS hTpos X₀)
      rw [wordR_nil, ← hmu]
      exact (hX₀ c hc ζ hζ).symm
    | succ n ih =>
      intro w hl hw
      obtain ⟨Z, w', rfl⟩ := List.exists_cons_of_length_eq_add_one hl
      have hl' : w'.length = n := by simpa using hl
      have hw' : ∀ Y ∈ w', GLc P.k P.r Y := fun Y hY => hw Y (List.mem_cons_of_mem _ hY)
      have hZ := hw Z List.mem_cons_self
      have hF := hWs w' hw'
      have hFl := hWl w' hw'
      have hIH := ih w' hl' hw'
      have hunit : ∀ p : Fin (P.k + 1) × Fin (P.k + 1), PSV P.TT (fun ζ =>
          Rc (Matrix.single (wI P.k P.r p.1) (wI P.k P.r p.2) (1 : ℂ)) (wordR w' J) (mu0 P.k P.r Bs.z Bs.z' ζ)) := by
        intro p
        obtain ⟨n₁, n₂, B₁, b₁, B₂, b₂, β₁, β₂, hB₁, hB₂, hb₁, hb₂, hβ₁, hβ₂, hde⟩ :=
          hDec P.k P.r Bs.z Bs.z' hk1 Bs.z_mem Bs.z'_mem Bs.T_pos Bs.T'_pos p.1 p.2
        rw [hTT] at hb₁ hb₂ hβ₁ hβ₂ hde
        have hT1 : ∀ t, PSV P.TT (fun ζ => (wordR w' J (mu0 P.k P.r Bs.z Bs.z' ζ)).comp (Formalism.FourierDecayAlt.P.QrD.ecOp Bs.π' (B₁ t)) +
            ∑ i ∈ Finset.range w'.length, wordR (w'.set i (B₁ t * w'.getD i 0 - w'.getD i 0 * B₁ t)) J
              (mu0 P.k P.r Bs.z Bs.z' ζ)) := by
          intro t
          refine psc_add hPS hTpos ?_ (psc_fsum hPS hTpos _ _ fun i _ =>
            ih _ (by simp [hl']) (glc_set hw' i (glc_comm (glc_of_gwc (hB₁ t)) (glc_getD hw' i))))
          exact psc_lin hPS hTpos ((ContinuousLinearMap.compL ℂ Wq Wq Wp).flip (Formalism.FourierDecayAlt.P.QrD.ecOp Bs.π' (B₁ t))).toLinearMap hIH
        have hT2 : ∀ t, PSV P.TT (fun ζ => (Formalism.FourierDecayAlt.P.QrD.ecOp Bs.π (B₂ t)).comp (wordR w' J (mu0 P.k P.r Bs.z Bs.z' ζ))) :=
          fun t => psc_lin hPS hTpos (ContinuousLinearMap.compL ℂ Wq Wp Wp (Formalism.FourierDecayAlt.P.QrD.ecOp Bs.π (B₂ t))).toLinearMap hIH
        have hT3 := psc_dz hPS hTpos hIH
        have hT4 := psc_dzb hPS hTpos hIH
        refine psv_congr (fun ζ hζ => ?_) (psc_add hPS hTpos (psc_add hPS hTpos (psc_add hPS hTpos
          (psc_fsum hPS hTpos Finset.univ _ fun t _ => psc_smul hPS hTpos (hb₁ t) (hT1 t))
          (psc_fsum hPS hTpos Finset.univ _ fun t _ => psc_smul hPS hTpos (hb₂ t) (hT2 t)))
          (psc_smul hPS hTpos hβ₁ hT3)) (psc_smul hPS hTpos hβ₂ hT4))
        obtain ⟨hη, hηb, hμ, hSD⟩ := hSec P.k P.r Bs.z Bs.z' hk1 Bs.z_mem Bs.z'_mem Bs.T_pos Bs.T'_pos ζ
          (hTT ▸ hζ)
        have hLB : ∀ t, GLc P.k P.r ((mu0 P.k P.r Bs.z Bs.z' ζ)⁻¹ * B₂ t * mu0 P.k P.r Bs.z Bs.z' ζ) ∧
            Rc ((mu0 P.k P.r Bs.z Bs.z' ζ)⁻¹ * B₂ t * mu0 P.k P.r Bs.z Bs.z' ζ) (wordR w' J) (mu0 P.k P.r Bs.z Bs.z' ζ) =
              (Formalism.FourierDecayAlt.P.QrD.ecOp Bs.π (B₂ t)).comp (wordR w' J (mu0 P.k P.r Bs.z Bs.z' ζ)) :=
          fun t => hLeft P.k P.r Bs.z Wp Wq Bs.π Bs.π_rep Bs.π_cont Bs.z_mem _ _ hDo hDl hF hFl _ hμ (B₂ t) (hB₂ t)
        have hmid : (mu0 P.k P.r Bs.z Bs.z' ζ)⁻¹ * (∑ t, b₂ t ζ • B₂ t) * mu0 P.k P.r Bs.z Bs.z' ζ =
            ∑ t, b₂ t ζ • ((mu0 P.k P.r Bs.z Bs.z' ζ)⁻¹ * B₂ t * mu0 P.k P.r Bs.z Bs.z' ζ) := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Matrix.mul_smul, Matrix.smul_mul]
        have hG1 : GLc P.k P.r (∑ t, b₁ t ζ • B₁ t) := glc_lincomb _ _ _ fun t _ => glc_of_gwc (hB₁ t)
        have hG2 : GLc P.k P.r (∑ t, b₂ t ζ • ((mu0 P.k P.r Bs.z Bs.z' ζ)⁻¹ * B₂ t * mu0 P.k P.r Bs.z Bs.z' ζ)) :=
          glc_lincomb _ _ _ fun t _ => (hLB t).1
        have hGη := glc_smul (β₁ ζ) hη
        have hGηb := glc_smul (β₂ ζ) hηb
        rw [hde ζ hζ, hmid, rc_add hLin hDo hF hμ (glc_add (glc_add hG1 hG2) hGη) hGηb,
          rc_add hLin hDo hF hμ (glc_add hG1 hG2) hGη, rc_add hLin hDo hF hμ hG1 hG2,
          rc_lincomb hLin hDo hF hμ _ _ _ fun t _ => glc_of_gwc (hB₁ t),
          rc_lincomb hLin hDo hF hμ _ _ _ fun t _ => (hLB t).1,
          rc_smul hLin hDo hF hμ _ hη, rc_smul hLin hDo hF hμ _ hηb,
          (hSD _ _ hF).1, (hSD _ _ hF).2]
        congr 1
        congr 1
        congr 1
        · refine Finset.sum_congr rfl fun t _ => ?_
          rw [word_comm hS hC hDo hJs (glc_of_gwc (hB₁ t)) (Formalism.FourierDecayAlt.P.QrD.ecOp Bs.π' (B₁ t))
            (fun g hg => (hRight P.k P.r Bs.z' Wp Wq Bs.π' Bs.π'_rep Bs.π'_cont Bs.z'_mem _ _ hDo hDr hJs hJr g hg
              (B₁ t) (hB₁ t)).2) w' hw' _ hμ]
        · refine Finset.sum_congr rfl fun t _ => ?_
          rw [(hLB t).2]
      have hZdec := kl_decomp (kl_of_glc hZ)
      rw [← Fintype.sum_prod_type' (f := fun a b => Z (wI P.k P.r a) (wI P.k P.r b) •
        Matrix.single (wI P.k P.r a) (wI P.k P.r b) (1 : ℂ))] at hZdec
      refine psv_congr (fun ζ hζ => ?_) (psc_fsum hPS hTpos Finset.univ _
        fun p _ => psc_smul hPS hTpos (ps_const hPS hTpos (Z (wI P.k P.r p.1) (wI P.k P.r p.2))) (hunit p))
      obtain ⟨-, -, hμ, -⟩ := hSec P.k P.r Bs.z Bs.z' hk1 Bs.z_mem Bs.z'_mem Bs.T_pos Bs.T'_pos ζ (hTT ▸ hζ)
      rw [wordR_cons]
      conv_rhs => rw [hZdec]
      rw [rc_lincomb hLin hDo hF hμ _ _ _ fun p _ => glc_of_kl (kl_single p.1 p.2)]
  intro w hw
  exact psv_congr (fun ζ _ => by simp only [hmu]) (main _ w rfl hw)
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.CP
