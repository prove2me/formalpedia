-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.WordNormLpLemmas.p1c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T07:15:44.629975+00:00
-- url     : https://prove2.me/submissions/abc6d676-d588-4761-a80f-4d5a501f7833

import Definitions.hex_14.hex_73.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PolynomialDegreeExpansion
import Definitions.hex_3d.hex_89.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PolynomialTheoremCorollary
import Theorems.hex_51.hex_cc.Thm_Formalism_FourierDecayAlt_P_WordNormLpLemmas_normW_append
import Theorems.hex_dd.hex_5b.Thm_Formalism_FourierDecayAlt_P_WordNormLpLemmas_normW_Lp
import Theorems.hex_30.hex_c2.Thm_Formalism_FourierDecayAlt_P_WordNormLpLemmas_normW_Lp_dl
import Theorems.hex_3b.hex_c3.Thm_Formalism_FourierDecayAlt_P_WordNormLpLemmas_key
import Theorems.hex_74.hex_c1.Thm_Formalism_FourierDecayAlt_P_WordNormLpLemmas_cg_pos
import Theorems.hex_39.hex_71.Thm_Formalism_FourierDecayAlt_P_DualKernelLemmas_normW_pos
import Theorems.hex_a6.hex_89.Thm_Formalism_FourierDecayAlt_P_PolynomialDegreeExpansion_u72
import Theorems.hex_27.hex_14.Thm_Formalism_FourierDecayAlt_P_RealWeightedForms_admissible_dual_kernel_identity
import Theorems.hex_d1.hex_99.Thm_Formalism_FourierDecayAlt_P_RealWeightedForms_mem_Lp
import Theorems.hex_16.hex_72.Thm_Formalism_FourierDecayAlt_P_RealWeightedForms_plus_Lp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.WordNormLpLemmas
open Finset Polynomial Formalism.FourierDecayAlt.FormPairingAction Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P.GramProductIdentities Formalism.FourierDecayAlt.P.DualKernelLemmas Formalism.FourierDecayAlt.P.RealWeightedForms
  Formalism.FourierDecayAlt.P.PolynomialDegreeExpansion
open scoped Matrix
namespace Formalism.FourierDecayAlt.P.WordNormLpLemmas
theorem _root_.solution : NormaliserLowerBound := by
  intro A S V _ _ _ _ _ _ _ _ _ _ ρ QQ q f fi s w n vA vB vAv vBv K sl x α β grid nn Qw BBs hData
    hG0 hImp hinj hadm hnn hQw hBB
  have hu := u72 A S V ρ QQ q f fi s w n vA vB vAv vBv K sl x α β grid hData hG0 hImp hinj hadm
  obtain ⟨-, -, -, hK, -, -, -, -, -, -, -⟩ := id hData
  let a0 : Fin K := ⟨0, by omega⟩
  let j0 : Fin K → Fin (2 * n + 1) := fun _ => ⟨0, by omega⟩

  have hlet : ∀ (j : Fin K → Fin (2 * n + 1)) (a : Fin K),
      grid a (j a) ∈ Set.Ioo α β ∧ grid a (j a) + 1 ∈ Set.Ioo α β ∧
        0 < (q (grid a (j a))).re ∧ 0 < (qw q w (grid a (j a))).re := by
    intro j a
    have hm := mem_Lp sl (fun a => grid a (j a)) a
    obtain ⟨-, h2, h3⟩ := (hadm j).1.2.1 _ (List.mem_append_left _ hm)
    simp only [Complex.ofReal_re, if_true] at h2 h3
    refine ⟨h2, h3, (hG0 _ h2).2, ?_⟩
    exact ((admissible_dual_kernel_identity S α β q w _ (plus_Lp sl _) hG0 (hadm j).1 (hadm j).2).2 _ hm).2
  have hWpos : 0 < normW nn w := by
    refine normW_pos nn w fun l hl => hnn _ ?_
    exact ((hadm j0).1.2.1 l (List.mem_append_right _ hl)).2.1
  have hQw0 : 0 ≤ Qw := by
    have h := hQw a0 (j0 a0)
    obtain ⟨-, -, hq, hqw⟩ := hlet j0 a0
    exact le_trans (div_pos hq hqw).le h
  have hBB0 : 0 ≤ BBs := le_trans (Real.sqrt_nonneg _) (hBB a0 (j0 a0))
  set T := (Real.sqrt Qw * BBs) ^ K with hT
  have hT0 : 0 ≤ T := by positivity
  have hpowK : ∀ c : ℝ, c ^ K = ∏ _a : Fin K, c := fun c => by simp
  have hcg : ∀ a, 0 < cg (grid a) := fun a => cg_pos (grid a) (hinj a)

  have hid : ∀ j : Fin K → Fin (2 * n + 1), (∏ a, cg (grid a) * Real.sqrt Qw * BBs) * F7.thGrid grid j =
      (∏ a, |F7.lagCo (grid a) (j a)|) * T := by
    intro j
    unfold F7.thGrid
    rw [← Finset.prod_mul_distrib, hT, hpowK (Real.sqrt Qw * BBs), ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a _ => ?_
    have := (hcg a).ne'
    unfold cg at this ⊢
    field_simp

  have hterm : ∀ j : Fin K → Fin (2 * n + 1),
      (∏ a, |F7.lagCo (grid a) (j a)|) *
        Real.sqrt ((frm ρ (RRw QQ (Lp sl (fun a => grid a (j a)) ++ w))
            (letters vA vB (Lp sl (fun a => grid a (j a))) x)
            (letters vA vB (Lp sl (fun a => grid a (j a))) x)).re *
          (frm ρ (RRw QQ ((Lp sl (fun a => grid a (j a))).map dl ++ w))
            (letters vAv vBv ((Lp sl (fun a => grid a (j a))).map dl) x)
            (letters vAv vBv ((Lp sl (fun a => grid a (j a))).map dl) x)).re /
          ∏ a, (qw q w (grid a (j a))).re) / normW nn w ≤
      (∏ a, cg (grid a) * Real.sqrt Qw * BBs) *
        (F7.thGrid grid j *
          (N0 ρ QQ nn (Lp sl (fun a => grid a (j a)) ++ w)
              (letters vA vB (Lp sl (fun a => grid a (j a))) x) +
            N0 ρ QQ nn ((Lp sl (fun a => grid a (j a))).map dl ++ w)
              (letters vAv vBv ((Lp sl (fun a => grid a (j a))).map dl) x)) / 2) := by
    intro j
    have e : (∏ a, cg (grid a) * Real.sqrt Qw * BBs) *
        (F7.thGrid grid j * (N0 ρ QQ nn (Lp sl (fun a => grid a (j a)) ++ w)
              (letters vA vB (Lp sl (fun a => grid a (j a))) x) +
            N0 ρ QQ nn ((Lp sl (fun a => grid a (j a))).map dl ++ w)
              (letters vAv vBv ((Lp sl (fun a => grid a (j a))).map dl) x)) / 2) =
        ((∏ a, cg (grid a) * Real.sqrt Qw * BBs) * F7.thGrid grid j) *
          ((N0 ρ QQ nn (Lp sl (fun a => grid a (j a)) ++ w)
              (letters vA vB (Lp sl (fun a => grid a (j a))) x) +
            N0 ρ QQ nn ((Lp sl (fun a => grid a (j a))).map dl ++ w)
              (letters vAv vBv ((Lp sl (fun a => grid a (j a))).map dl) x)) / 2) := by ring
    rw [e, hid j]
    unfold N0
    rw [normW_append, normW_append, normW_Lp, normW_Lp_dl]
    refine key _ _ _ _ _ _ _ _ (hImp _ (hadm j).1 _).1 (hImp _ (hadm j).2 _).1
      (Finset.prod_pos fun a _ => (hlet j a).2.2.2) hWpos
      (Finset.prod_pos fun a _ => hnn _ (hlet j a).1) (Finset.prod_pos fun a _ => hnn _ (hlet j a).2.1)
      hT0 (Finset.prod_nonneg fun a _ => abs_nonneg _) ?_
    have hsq : ((Real.sqrt Qw * BBs) ^ K) ^ 2 = ∏ _a : Fin K, (Real.sqrt Qw * BBs) ^ 2 := by
      rw [← pow_mul, mul_comm K 2, pow_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← Finset.prod_mul_distrib, ← Finset.prod_div_distrib, hT, hsq]
    refine Finset.prod_le_prod (fun a _ => ?_) fun a _ => ?_
    · obtain ⟨h1, h2, -, hqw⟩ := hlet j a
      have := hnn _ h1
      have := hnn _ h2
      positivity
    · obtain ⟨h1, h2, hq, hqw⟩ := hlet j a
      have hn1 := hnn _ h1
      have hn2 := hnn _ h2
      have hb := (Real.sqrt_le_left hBB0).mp (hBB a (j a))
      have hqq := hQw a (j a)
      have e2 : nn (grid a (j a)) * nn (grid a (j a) + 1) / (qw q w (grid a (j a))).re =
          (nn (grid a (j a)) * nn (grid a (j a) + 1) / (q (grid a (j a))).re) *
            ((q (grid a (j a))).re / (qw q w (grid a (j a))).re) := by
        field_simp
      rw [e2, mul_pow, Real.sq_sqrt hQw0, mul_comm Qw]
      exact mul_le_mul hb hqq (by positivity) (by positivity)

  have hW := hWpos
  calc ‖s‖ ^ K * (‖frm ρ (RRw QQ w) (act (Vw f s w) x) x‖ / normW nn w)
      = ‖s‖ ^ K * ‖frm ρ (RRw QQ w) (act (Vw f s w) x) x‖ / normW nn w := by ring
    _ ≤ (∑ j : Fin K → Fin (2 * n + 1), (∏ a, |F7.lagCo (grid a) (j a)|) *
          Real.sqrt ((frm ρ (RRw QQ (Lp sl (fun a => grid a (j a)) ++ w))
            (letters vA vB (Lp sl (fun a => grid a (j a))) x)
            (letters vA vB (Lp sl (fun a => grid a (j a))) x)).re *
          (frm ρ (RRw QQ ((Lp sl (fun a => grid a (j a))).map dl ++ w))
            (letters vAv vBv ((Lp sl (fun a => grid a (j a))).map dl) x)
            (letters vAv vBv ((Lp sl (fun a => grid a (j a))).map dl) x)).re /
          ∏ a, (qw q w (grid a (j a))).re)) / normW nn w := by gcongr
    _ = ∑ j : Fin K → Fin (2 * n + 1), (∏ a, |F7.lagCo (grid a) (j a)|) *
          Real.sqrt ((frm ρ (RRw QQ (Lp sl (fun a => grid a (j a)) ++ w))
            (letters vA vB (Lp sl (fun a => grid a (j a))) x)
            (letters vA vB (Lp sl (fun a => grid a (j a))) x)).re *
          (frm ρ (RRw QQ ((Lp sl (fun a => grid a (j a))).map dl ++ w))
            (letters vAv vBv ((Lp sl (fun a => grid a (j a))).map dl) x)
            (letters vAv vBv ((Lp sl (fun a => grid a (j a))).map dl) x)).re /
          ∏ a, (qw q w (grid a (j a))).re) / normW nn w := Finset.sum_div _ _ _
    _ ≤ _ := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => hterm j
end Formalism.FourierDecayAlt.P.WordNormLpLemmas
