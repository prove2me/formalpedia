-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx1.D7.DD_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T09:22:01.804696+00:00
-- url     : https://prove2.me/submissions/270e7757-3e42-473a-b889-1cdd31d6de49

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_65.hex_c6.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_pa_eval
import Theorems.hex_5c.hex_a1.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_pa_erase
import Theorems.hex_8a.hex_7c.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_fac_dvd
import Theorems.hex_1f.hex_e0.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_pa_dvd
import Theorems.hex_e3.hex_9a.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_DD_eval_a
import Theorems.hex_6c.hex_ab.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_DD_eval_b
import Theorems.hex_5d.hex_24.Thm_Formalism_FourierDecayAlt_P_Mx7_DD_eval_a
import Theorems.hex_4f.hex_c2.Thm_Formalism_FourierDecayAlt_P_Mx7_DD_eval_b
import Theorems.hex_be.hex_08.Thm_Formalism_FourierDecayAlt_P_Mx7_fac_dvd
import Theorems.hex_8d.hex_97.Thm_Formalism_FourierDecayAlt_P_Mx7_pa_dvd
import Theorems.hex_2c.hex_70.Thm_Formalism_FourierDecayAlt_P_Mx7_pa_erase
import Theorems.hex_e4.hex_7e.Thm_Formalism_FourierDecayAlt_P_Mx7_pa_eval


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx1 Formalism.FourierDecayAlt.P.MAx1.D7
open  Formalism.FourierDecayAlt Finset Polynomial
open Formalism.FourierDecayAlt.M hiding A sc kap pA pbA cA ciA cbA cbiA zA ziA zbA zbiA ggA ggiA nabA nabsA IsModelLevel SS l0A m0A xA weightedSumBis S12 S4 t22 t21 t12 t11 QQr eeA startM siteA FrameConcl Pr Op mulOp fnP mk cP ciP cbP cbiP zP ziP zbP zbiP ggP ggiP pP pbP dzP dzbP gg coord euler lA mA fnsA zfnsA sitesFrom QQlev LevFns LevP LevPb LevPP LevNab LevNabs StarGens SSScalar SSShift SSNorm SSComm SSMixed NabSS Curvature QQNormal QQHerm QQRTTEntries QQRTT QQRTTOfEntries QQDet T21Commute QQLeading QQZeta StartIsStart StartOK LevelExists LevelStar SitesOKM ChainM LowerCommutes LowerStart StartIsStartAssemble StartAssemble LevelAssemble ModelFrame ModelAssemble CutAdm
open Formalism.FourierDecayAlt.MA
noncomputable section
namespace Formalism.FourierDecayAlt.P.MAx1.D7
theorem _root_.solution (s : Finset ℕ) (ρ : ℕ → ℂ) (hinj : ∀ i ∈ s, ∀ j ∈ s, ρ i = ρ j → i = j)
    (c : ℂ) (q1 : ℂ[X]) (N M : ℕ → ℂ)
    (H1 : ∀ l ∈ s, c * q1.eval (-ρ l) +
      M l * ((∏ j ∈ s.erase l, (-ρ l + ρ j)) * ∏ j ∈ s, (-ρ l + (ρ j + 1))) = 0)
    (H2 : ∀ l ∈ s, c * q1.eval (-(ρ l + 1)) -
      N l * ((∏ j ∈ s, (-(ρ l + 1) + ρ j)) * ∏ j ∈ s.erase l, (-(ρ l + 1) + (ρ j + 1))) = 0)
    (H3 : ∀ l ∈ s, ∀ m ∈ s, ρ m = ρ l + 1 →
      N l = 0 ∧ M m = 0 ∧ (X + C (ρ l + 1)) * (X + C (ρ l + 1)) ∣ q1) :
    pa s ρ * pa s (fun i => ρ i + 1) ∣ DD s ρ c q1 N M := by
  obtain ⟨D1, hD1⟩ := pa_dvd s ρ hinj (DD s ρ c q1 N M)
    (fun l hl => by rw [DD_eval_a _ _ _ _ _ _ l hl]; exact H1 l hl)
  have key : pa s (fun i => ρ i + 1) ∣ D1 := by
    apply pa_dvd s (fun i => ρ i + 1) (fun i hi j hj h => hinj i hi j hj (add_right_cancel h))
    intro l hl
    show D1.eval (-(ρ l + 1)) = 0
    have hD0 : (DD s ρ c q1 N M).eval (-(ρ l + 1)) = 0 := by
      rw [DD_eval_b _ _ _ _ _ _ l hl]; exact H2 l hl
    by_cases hdeg : ∃ m ∈ s, ρ m = ρ l + 1
    · obtain ⟨m, hm, hml⟩ := hdeg
      obtain ⟨hN, hM, hq⟩ := H3 l hl m hm hml
      have ht0 : (X + C (ρ l + 1) : ℂ[X]) ≠ 0 := (monic_X_add_C _).ne_zero
      have hta : ∀ s' : Finset ℕ, m ∈ s' → (X + C (ρ l + 1) : ℂ[X]) ∣ pa s' ρ := by
        intro s' h; have := fac_dvd s' ρ m h; rwa [hml] at this
      have htb : ∀ s' : Finset ℕ, l ∈ s' → (X + C (ρ l + 1) : ℂ[X]) ∣ pa s' (fun i => ρ i + 1) :=
        fun s' h => fac_dvd s' (fun i => ρ i + 1) l h
      have htt : (X + C (ρ l + 1) : ℂ[X]) * (X + C (ρ l + 1)) ∣ DD s ρ c q1 N M := by
        unfold DD
        refine dvd_sub (dvd_add (Dvd.dvd.mul_left hq _) (Finset.dvd_sum ?_)) (Finset.dvd_sum ?_)
        · intro j hj
          by_cases hjm : j = m
          · rw [hjm, hM]; simp
          · exact Dvd.dvd.mul_left (mul_dvd_mul (hta _ (Finset.mem_erase.2 ⟨fun h => hjm h.symm, hm⟩)) (htb _ hl)) _
        · intro j hj
          by_cases hjl : j = l
          · rw [hjl, hN]; simp
          · exact Dvd.dvd.mul_left (mul_dvd_mul (hta _ hm) (htb _ (Finset.mem_erase.2 ⟨fun h => hjl h.symm, hl⟩))) _
      have hpa : pa s ρ = (X + C (ρ l + 1)) * pa (s.erase m) ρ := by rw [pa_erase s ρ m hm, hml]
      rw [hD1, hpa, mul_assoc] at htt
      have h3 : (X + C (ρ l + 1) : ℂ[X]) ∣ pa (s.erase m) ρ * D1 := (mul_dvd_mul_iff_left ht0).1 htt
      have e : (X + C (ρ l + 1) : ℂ[X]) = X - C (-(ρ l + 1)) := by rw [C_neg, sub_neg_eq_add]
      rw [e, dvd_iff_isRoot, IsRoot.def, eval_mul, pa_eval] at h3
      rcases mul_eq_zero.1 h3 with h4 | h4
      · exfalso
        rw [Finset.prod_eq_zero_iff] at h4
        obtain ⟨j, hj, hj0⟩ := h4
        have : ρ j = ρ m := by rw [hml]; linear_combination hj0
        exact (Finset.mem_erase.1 hj).1 (hinj j (Finset.mem_erase.1 hj).2 m hm this)
      · exact h4
    · have hdeg : ∀ j ∈ s, ρ j ≠ ρ l + 1 := fun j hj h => hdeg ⟨j, hj, h⟩
      rw [hD1, eval_mul, pa_eval] at hD0
      rcases mul_eq_zero.1 hD0 with h4 | h4
      · exfalso
        rw [Finset.prod_eq_zero_iff] at h4
        obtain ⟨j, hj, hj0⟩ := h4
        exact hdeg j hj (by linear_combination hj0)
      · exact h4
  rw [hD1]
  exact mul_dvd_mul_left _ key
end Formalism.FourierDecayAlt.P.MAx1.D7
