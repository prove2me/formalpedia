-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.thFree_of_tied
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T18:23:07.209125+00:00
-- url     : https://prove2.me/submissions/d8047949-c943-4c2a-98bc-f5b2d2a01bc9

import Definitions.hex_a0.hex_67.Def_Formalism_LocalToGlobal_GlobalTheory_LinkTiesOm
import Definitions.hex_bc.hex_d4.Def_Formalism_LocalToGlobal_GlobalTheory_LinkTiesTh
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace Formalism.L2.GlobalTheoryTheory
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory NumberField
private theorem normConj_eq_lemma {D : D7} {δ : ℂ} {e : TaylorLogMetric.FamE D} (M : IntermediateField ℚ ℂ) [NumberField M]
    (eL : D.what₂.LL ≃+* M) (hdata : TaylorLogMetric.DataIn D (TaylorLogMetric.tor0 D D.host.ccK δ) M)
    (hth : ∀ s : D.what₂.LL →+* ℂ, ∃ G, IsTheta0 D.host.d (TaylorLogMetric.lamConj M (conjOf eL s) (TaylorLogMetric.lamOf D D.host.ccK δ)) G ∧
      D.gx.thOne s ^ 2 = normSq1 (TaylorLogMetric.lamConj M (conjOf eL s) (TaylorLogMetric.lamOf D D.host.ccK δ)) G)
    (hp : ThPow D δ e) (u : D.what₂.Word) (i : ℕ)
    {L : Submodule (𝓞 D.host.E) (Fin (D.R.N i) → D.host.E)}
    {L' : Submodule (𝓞 D.host.E) (Fin (D.R.N (i + 1)) → D.host.E)}
    (hadm : TaylorLogMetric.admitted D (D.R.N i) (D.R.N (i + 1)) L L')
    (hcoef : TaylorLogMetric.CoefIn D (e (D.R.N i) (D.R.N (i + 1)) L L') M) (s : D.what₂.LL →+* ℂ) :
    normConj D δ e M (conjOf eL s) (D.R.N i) (D.R.N (i + 1)) L L' = Formalism.MainNotions.flipTwoThree.thetaLocalFactorAtIndex D u i s ^ 2 := by
  obtain ⟨G, hG, hG2⟩ := hth s
  rw [hp M hdata _ _ L L' hadm hcoef (conjOf eL s) G hG, ← hG2, Formalism.MainNotions.flipTwoThree.thetaLocalFactorAtIndex, ← pow_mul, ← pow_mul,
    mul_comm 2]
end Formalism.L2.GlobalTheoryTheory
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory NumberField
namespace Formalism.L2.GlobalTheoryTheory
theorem _root_.solution {D : D7} {δ : ℂ} {e : TaylorLogMetric.FamE D} (h : ThetaCompatible D δ e) (hp : ThPow D δ e) : ThFree D := by
  obtain ⟨M, hM, eL, -, hdata, hth, htie⟩ := h
  intro u i hi s c c'
  obtain ⟨L, L', hadm, hcoef, hsq⟩ := htie u i hi c c'
  have e1 := hsq s
  rw [normConj_eq_lemma M eL hdata hth hp u i hadm hcoef s] at e1
  have hb : 0 ≤ Formalism.MainNotions.flipTwoThree.thetaLocalFactorAtIndex D u i s := pow_nonneg (D.gx.thOne_pos s).le _
  have ha : 0 ≤ (D.fm u).thFree i s c c' := by
    first
      | exact ((D.fm u).thFree_pos i s c c').le
      | exact (D.fm u).thFree_nonneg i s c c'
      | positivity
  first
    | exact (pow_left_inj₀ ha hb two_ne_zero).mp e1
    | exact le_antisymm (by nlinarith) (by nlinarith)
end Formalism.L2.GlobalTheoryTheory
