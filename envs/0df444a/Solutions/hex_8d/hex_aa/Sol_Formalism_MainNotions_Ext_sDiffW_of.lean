-- Prove2me | solution 1 for Formalism.MainNotions.Ext.sDiffW_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:57:30.385309+00:00
-- url     : https://prove2.me/submissions/afde0392-aa2b-4bad-816d-d1227738c950

import Definitions.hex_5c.hex_d2.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_CoefWfPhAt
import Definitions.hex_9b.hex_ec.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_TestVectorMemSchwartzBruhat
import Definitions.hex_b2.hex_09.Def_Formalism_SharpRestriction_GlobalSchurBounds_StatementTranslationInvariantSeventh
import Definitions.hex_ec.hex_96.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_CoefWfZero
import Theorems.hex_f0.hex_7b.Thm_Formalism_MainNotions_Ext_coefWf_sum
import Theorems.hex_5f.hex_ce.Thm_Formalism_MainNotions_Ext_coefWf_be
import Theorems.hex_05.hex_86.Thm_Formalism_MainNotions_Ext_coefWf_phAt
import Theorems.hex_f9.hex_77.Thm_Formalism_MainNotions_Ext_coefWf_sub
import Theorems.hex_e6.hex_b0.Thm_Formalism_MainNotions_Ext_okp_hP
import Theorems.hex_bf.hex_23.Thm_Formalism_MainNotions_Ext_okp_swap
import Theorems.hex_08.hex_e5.Thm_Formalism_MainNotions_Ext_ptW_X
import Theorems.hex_8d.hex_bd.Thm_Formalism_MainNotions_Ext_simeqW_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.Ext
open Formalism.BasicNotions Formalism.MainNotions.GL3Theta Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3r7
namespace Formalism.MainNotions.Ext
theorem _root_.solution (HA : AddPtW) (HM : MulPtW) (HL : LinPtW) (D : D7) : StatementSymmetricDifferenceWitt D := by
  intro hph _ hadd he hd p _ cc δ g hA h5 hI hW κ ι ι' _ _ _ a a' ha hb
  have hOk := hA.2.2.2.2
  have hP : CoefWf g.ph := hph p cc δ g hA h5 hI hW
  have hF := (hadd p cc δ g hA).2 hW
  have hE := he p cc δ g hA h5 hI hW
  have hmem : ∀ (e : ι ⊕ ι') (k : κ), Sum.elim a a' e k ∈ OKp D g.lam := by
    rintro (e | e) k
    · exact hb' a ha e k
    · exact hb' a' hb e k
  have hV : ∀ {ι₀ : Type} [Fintype ι₀] (c : ι₀ → κ → ℂ_[p] × ℂ_[p]), (∀ e k, c e k ∈ OKp D g.lam) →
      ∀ w : ι₀ → MvPowerSeries (ι ⊕ ι') ℂ_[p], (∀ e, PtW (w e)) → CoefWf (PhV g c w) := fun c hc w hw =>
    coefWf_sum _ _ fun k _ => coefWf_phAt g hP (HL p g hOk hF _ _ (fun e => hE _ (hc e k)) _ _ hw)
  have h1 : CoefWf (sdL g a a') :=
    coefWf_sub (coefWf_sub (hV _ hmem _ fun e => ptW_X e) (hV a ha _ fun e => ptW_X _)) (hV a' hb _ fun e => ptW_X _)
  have h2 : CoefWf (sdR g a a') :=
    coefWf_sum _ _ fun f _ => coefWf_sum _ _ fun f' _ =>
      coefWf_be HA g hOk hF hP (HM p g hOk _ (hE _ (okp_hP D g.lam _ _ (ha f) (hb f'))) _ _ (ptW_X _)) (ptW_X _)
  have h3 : CoefWf (sdR' g a a') :=
    coefWf_sum _ _ fun f _ => coefWf_sum _ _ fun f' _ =>
      coefWf_be HA g hOk hF hP (ptW_X _)
        (HM p g hOk _ (hE _ (okp_swap D g.lam _ (okp_hP D g.lam _ _ (ha f) (hb f')))) _ _ (ptW_X _))
  obtain ⟨d1, d2⟩ := hd p cc δ g hA (by omega) κ ι ι' a a' ha hb
  exact ⟨h1, simeqW_of h1 h2 d1, simeqW_of h1 h3 d2⟩
where
  hb' {p : ℕ} [Fact p.Prime] {lam : Qbar →+* ℂ_[p]} {ι₀ κ : Type} (c : ι₀ → κ → ℂ_[p] × ℂ_[p])
      (h : ∀ e, InOKp D lam (c e)) (e : ι₀) (k : κ) : c e k ∈ OKp D lam := h e k
end Formalism.MainNotions.Ext
