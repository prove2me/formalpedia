-- Prove2me | solution 1 for PriorAgnosticAgg.RegBO_fAlpha_all_alpha_ge
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T01:34:56.39816+00:00
-- url     : https://prove2.me/submissions/96e2810a-9acc-4f2d-85c0-5f549a169275

import Mathlib
import Definitions.hex_72.hex_9e.Def_PriorAgnosticAgg_fAlpha
import Definitions.hex_21.hex_e8.Def_PriorAgnosticAgg_fPre
import Theorems.hex_94.hex_f4.Thm_PriorAgnosticAgg_binRegret_fAlpha_known_all_alpha_ge
import Theorems.hex_9c.hex_54.Thm_PriorAgnosticAgg_binRegret_le_Reg_CI_BO
import Theorems.hex_e5.hex_82.Thm_PriorAgnosticAgg_RegBO_fPre_le

universe u
namespace PriorAgnosticAgg

namespace FABO

lemma Reg_mono (f : ℝ → ℝ → ℝ) (P Q : Instance.{u} → Prop) (h : ∀ I, P I → Q I) :
    Reg.{u} f P ≤ Reg.{u} f Q := by
  unfold Reg
  exact iSup₂_le fun I hI => le_iSup₂ (f := fun (J : Instance.{u}) (_ : Q J) =>
    ((regret f J : ℝ) : EReal)) I (h I hI)

lemma c_lt : (5 * Real.sqrt 5 - 11) / 8 < (2259/100000 : ℝ) := by
  have h5 : Real.sqrt 5 < 22361/10000 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

lemma inst_ge (α : ℝ) :
    (((2259/100000 : ℝ)) : EReal) ≤ Reg.{u} (fAlpha α) (fun I => I.IsCI ∧ I.IsBlackwellOrdered) := by
  obtain ⟨lam, u', v, hl, hu, hv, h⟩ := binRegret_fAlpha_known_all_alpha_ge
  have h1 : (1 : ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨zero_le_one, le_refl _⟩
  have hR := binRegret_le_Reg_CI_BO.{u} (fAlpha α) 0 1 ⟨le_refl _, zero_le_one, le_refl _⟩
    lam u' v 1 1 hl hu hv h1 h1 (Or.inr rfl)
  refine le_trans (EReal.coe_le_coe_iff.2 (h α)) (le_trans hR ?_)
  exact Reg_mono _ _ _ fun I hI => ⟨hI.1, hI.2.1⟩

end FABO

theorem RegBO_fAlpha_all_alpha_ge :
    (((2259/100000 : ℝ)) : EReal) ≤
        ⨅ α : ℝ, Reg.{u} (fAlpha α) (fun I => I.IsCI ∧ I.IsBlackwellOrdered) ∧
      ∀ α : ℝ, RegBO.{u} fPre < RegBO.{u} (fAlpha α) ∧
        Reg.{u} fPre (fun I => I.IsCI ∧ I.IsBlackwellOrdered)
          < Reg.{u} (fAlpha α) (fun I => I.IsCI ∧ I.IsBlackwellOrdered) := by
  refine ⟨le_iInf fun α => FABO.inst_ge α, fun α => ?_⟩
  have hc : (((5 * Real.sqrt 5 - 11) / 8 : ℝ) : EReal) < (((2259/100000 : ℝ)) : EReal) :=
    EReal.coe_lt_coe_iff.2 FABO.c_lt
  have hP : RegBO.{u} fPre < (((2259/100000 : ℝ)) : EReal) := lt_of_le_of_lt RegBO_fPre_le hc
  have hA := FABO.inst_ge.{u} α
  have hB : Reg.{u} (fAlpha α) (fun I => I.IsCI ∧ I.IsBlackwellOrdered) ≤ RegBO.{u} (fAlpha α) :=
    FABO.Reg_mono _ _ _ fun I hI => hI.2
  have hC : Reg.{u} fPre (fun I => I.IsCI ∧ I.IsBlackwellOrdered) ≤ RegBO.{u} fPre :=
    FABO.Reg_mono _ _ _ fun I hI => hI.2
  exact ⟨lt_of_lt_of_le hP (le_trans hA hB), lt_of_le_of_lt hC (lt_of_lt_of_le hP hA)⟩

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution :
    (((2259/100000 : ℝ)) : EReal) ≤
        ⨅ α : ℝ, Reg.{u} (fAlpha α) (fun I => I.IsCI ∧ I.IsBlackwellOrdered) ∧
      ∀ α : ℝ, RegBO.{u} fPre < RegBO.{u} (fAlpha α) ∧
        Reg.{u} fPre (fun I => I.IsCI ∧ I.IsBlackwellOrdered)
          < Reg.{u} (fAlpha α) (fun I => I.IsCI ∧ I.IsBlackwellOrdered) :=
  PriorAgnosticAgg.RegBO_fAlpha_all_alpha_ge
