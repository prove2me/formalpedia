-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.TLA.M2.dSpan_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T05:46:38.775879+00:00
-- url     : https://prove2.me/submissions/7630354f-8f93-4547-99fb-3cafe8104a72

import Definitions.hex_44.hex_bc.Def_Formalism_HermitianCurvature_StatementTL
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_4a.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StarStartConjugationIdentity
import Theorems.hex_7d.hex_8d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_add
import Theorems.hex_5b.hex_a6.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_add
import Theorems.hex_f1.hex_0e.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_smul
import Theorems.hex_dd.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_add
import Theorems.hex_7d.hex_06.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_smul
import Theorems.hex_61.hex_ae.Thm_Formalism_FourierDecayAlt_P_Qx2_LL_add
import Theorems.hex_b7.hex_48.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_add
import Theorems.hex_52.hex_04.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_smul
import Theorems.hex_1c.hex_aa.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_add
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_da.hex_db.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_smul
import Theorems.hex_36.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_add
import Theorems.hex_46.hex_75.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_smul
import Theorems.hex_ab.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_zero
import Theorems.hex_e7.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx8_Rep_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.TLA Formalism.FourierDecayAlt.P.TLA.M2
open Matrix Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.TL Formalism.FourierDecayAlt.P.RuleGD
variable {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] {r : ℕ} {S : Type} [Fintype S]
  [DecidableEq S]
namespace Formalism.FourierDecayAlt.P.TLA.M2
theorem _root_.solution {st : Start A} {X φ τ : SlopeTestRemainingChoices S A} {T : Submodule ℂ (SlopeTestRemainingChoices S A)} (f : SlopeTestRemainingChoices S A → SlopeTestRemainingChoices S A)
    (hadd : ∀ a b, f (a + b) = f a + f b) (hsm : ∀ (z : ℂ) a, ∃ z' : ℂ, f (z • a) = z' • f a)
    (h1 : ∀ α β γ, kMat st α → kMat st β → kMat st γ → f (α * (X * β - β * X) * γ) ∈ T)
    (h2 : ∀ γ, kMat st γ → f (φ * γ) ∈ T) (h3 : ∀ γ, kMat st γ → f (φ * τ * γ) ∈ T)
    {M : SlopeTestRemainingChoices S A} (hM : M ∈ dSpan st X φ τ) : f M ∈ T := by
  unfold dSpan at hM
  induction hM using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨α, β, γ, hα, hβ, hγ, rfl⟩ | ⟨γ, hγ, rfl | rfl⟩
    · exact h1 α β γ hα hβ hγ
    · exact h2 γ hγ
    · exact h3 γ hγ
  | zero =>
    have h := hadd 0 0
    rw [add_zero] at h
    have h0 : f 0 = 0 := by
      calc f 0 = f 0 + f 0 - f 0 := by abel
        _ = f 0 - f 0 := by rw [← h]
        _ = 0 := sub_self _
    rw [h0]
    exact T.zero_mem
  | add x y _ _ hx hy =>
    rw [hadd]
    exact T.add_mem hx hy
  | smul a x _ hx =>
    obtain ⟨z', hz'⟩ := hsm a x
    rw [hz']
    exact T.smul_mem z' hx
end Formalism.FourierDecayAlt.P.TLA.M2
