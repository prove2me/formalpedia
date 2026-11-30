-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.WordNormLpLemmas.first_polynomial_corollary_identity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T08:12:15.987438+00:00
-- url     : https://prove2.me/submissions/06c726e5-ec67-4c69-9914-809bf065d92b

import Definitions.hex_14.hex_73.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PolynomialDegreeExpansion
import Definitions.hex_3d.hex_89.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PolynomialTheoremCorollary
import Theorems.hex_5f.hex_a5.Thm_Formalism_FourierDecayAlt_P_WordNormLpLemmas_p1c
import Theorems.hex_39.hex_71.Thm_Formalism_FourierDecayAlt_P_DualKernelLemmas_normW_pos
import Theorems.hex_c2.hex_0c.Thm_Formalism_FourierDecayAlt_P_DualKernelLemmas_p1a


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
theorem _root_.solution : SmallParameterNormBound := by
  intro A S V _ _ _ _ _ _ _ _ _ _ ρ QQ q f fi s w n vA vB vAv vBv K sl x α β grid nn Qw BBs X hData
    hG0 hImp hinj hAw hadm hnn hQw hBB hX
  obtain ⟨-, hW, hWQ, hK, -, -, hnd, -, -, -, -⟩ := id hData
  have hWpos : 0 < normW nn w := normW_pos nn w fun l hl => hnn _ (hAw.2.1 l hl).2.1
  refine ⟨fun _ => ?_, fun hXs => ?_⟩
  · exact p1a A S V ρ QQ f fi s nn w x hW hWQ hnd (hImp w hAw) fun l hl => hnn _ (hAw.2.1 l hl).2.1
  · have hc := p1c A S V ρ QQ q f fi s w n vA vB vAv vBv K sl x α β grid nn Qw BBs hData hG0 hImp hinj
      hadm hnn hQw hBB
    let a0 : Fin K := ⟨0, by omega⟩
    let j0 : Fin K → Fin (2 * n + 1) := fun _ => ⟨0, by omega⟩
    have hBB0 : 0 ≤ BBs := le_trans (Real.sqrt_nonneg _) (hBB a0 (j0 a0))
    have hfac0 : ∀ a, 0 ≤ cg (grid a) * Real.sqrt Qw * BBs := fun a => by
      have : 0 ≤ cg (grid a) := Finset.sum_nonneg fun k _ => abs_nonneg _
      positivity
    have hX0 : 0 ≤ X := le_trans (hfac0 a0) (hX a0)
    have hs : 0 < ‖s‖ := lt_of_le_of_lt hX0 hXs
    have hprod : ∏ a, cg (grid a) * Real.sqrt Qw * BBs ≤ X ^ K := by
      calc ∏ a, cg (grid a) * Real.sqrt Qw * BBs ≤ ∏ _a : Fin K, X :=
            Finset.prod_le_prod (fun a _ => hfac0 a) fun a _ => hX a
        _ = X ^ K := by simp
    have hsum : 0 ≤ ∑ j : Fin K → Fin (2 * n + 1), F7.thGrid grid j *
          (N0 ρ QQ nn (Lp sl (fun a => grid a (j a)) ++ w)
              (letters vA vB (Lp sl (fun a => grid a (j a))) x) +
            N0 ρ QQ nn ((Lp sl (fun a => grid a (j a))).map dl ++ w)
              (letters vAv vBv ((Lp sl (fun a => grid a (j a))).map dl) x)) / 2 := by
      refine Finset.sum_nonneg fun j _ => ?_
      have ht : 0 ≤ F7.thGrid grid j := by
        unfold F7.thGrid
        exact Finset.prod_nonneg fun a _ =>
          div_nonneg (abs_nonneg _) (Finset.sum_nonneg fun k _ => abs_nonneg _)
      have hn1 : 0 ≤ N0 ρ QQ nn (Lp sl (fun a => grid a (j a)) ++ w)
          (letters vA vB (Lp sl (fun a => grid a (j a))) x) := by
        unfold N0
        exact div_nonneg (hImp _ (hadm j).1 _).1 (normW_pos nn _ fun l hl =>
          hnn _ ((hadm j).1.2.1 l hl).2.1).le
      have hn2 : 0 ≤ N0 ρ QQ nn ((Lp sl (fun a => grid a (j a))).map dl ++ w)
          (letters vAv vBv ((Lp sl (fun a => grid a (j a))).map dl) x) := by
        unfold N0
        exact div_nonneg (hImp _ (hadm j).2 _).1 (normW_pos nn _ fun l hl =>
          hnn _ ((hadm j).2.2.1 l hl).2.1).le
      positivity
    have h1 := le_trans hc (mul_le_mul_of_nonneg_right hprod hsum)
    rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (pow_pos hs K)]
    linarith [h1, mul_comm (‖s‖ ^ K)
      (‖frm ρ (RRw QQ w) (act (Vw f s w) x) x‖ / normW nn w)]
end Formalism.FourierDecayAlt.P.WordNormLpLemmas
