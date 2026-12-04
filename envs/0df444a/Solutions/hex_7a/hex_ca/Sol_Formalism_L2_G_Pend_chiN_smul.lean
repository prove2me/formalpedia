-- Prove2me | solution 1 for Formalism.L2.G.Pend.chiN_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T00:53:15.499788+00:00
-- url     : https://prove2.me/submissions/da506f06-774e-48cc-a6f7-fb4c542deaa4

import Definitions.hex_76.hex_c7.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DelEquiv
import Definitions.hex_e1.hex_6e.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_WittFractionAlgebraCp
import Definitions.hex_5a.hex_71.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceRepresentativesTrivial
import Theorems.hex_e5.hex_8f.Thm_Formalism_L2_G_Pend_kapG_mul
import Theorems.hex_dc.hex_97.Thm_Formalism_L2_G_Pend_delt_spec
import Theorems.hex_df.hex_f5.Thm_Formalism_L2_G_Pend_repOf_lat
import Theorems.hex_4c.hex_7d.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_latTup_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
variable {p : ℕ} [Fact p.Prime] (X : Sys p)
variable (Kc : Type) [Field Kc] [Algebra (_root_.Formalism.L2.G.Pend.K0 p) Kc] [Algebra X.G.Kf Kc]
variable (hp0 : (p : Kc) ≠ 0)
include hp0
omit hp0
variable (hfin : ∀ j c, (X.Lv.lev j c).FinClasses)
include hp0
namespace Formalism.L2.G.Pend
theorem _root_.solution (hK : KapStab X Kc) (j : ℕ) (c : X.Lv.comp j) (γ : (X.Lv.lev j c).Γ) (L : (X.Pj j).Tup)
    (hL : (X.Pj j).IsLatTup L) :
    chiN X Kc hfin j (c, (X.Lv.lev j c).smul γ L) = (kapG X Kc j c γ)⁻¹ * chiN X Kc hfin j (c, L) := by
  have hL' : (X.Pj j).IsLatTup ((X.Lv.lev j c).smul γ L) := (Formalism.MainNotions.FormalGroupSystem.Pf.latTup_smul _ _ γ L).2 hL
  obtain ⟨L0, h0, e0⟩ := delt_spec X hfin j c L hL
  obtain ⟨L1, h1, e1⟩ := delt_spec X hfin j c _ hL'
  set δ := delt X hfin j c L with hδ
  set δ' := delt X hfin j c ((X.Lv.lev j c).smul γ L) with hδ'
  have e2 : (X.Lv.lev j c).smul γ L = (X.Lv.lev j c).smul (γ * δ) L0 := by
    rw [lsmul_mul, ← e0]
  have h10 : L1 = L0 := (repOf_ex X.Lv hfin j c _ hL').unique ⟨h1, δ', e1⟩ ⟨h0, γ * δ, e2⟩
  subst h10
  have hst : (X.Lv.lev j c).smul ((γ * δ)⁻¹ * δ') L1 = L1 := by
    rw [lsmul_mul, ← e1, e2, lsmul_inv_lsmul]
  have hk := hK j c L1 ((γ * δ)⁻¹ * δ') (repOf_lat X.Lv hfin j (c, L1) h0) hst
  have hd : δ' = (γ * δ) * ((γ * δ)⁻¹ * δ') := by group
  show (kapG X Kc j c δ')⁻¹ = (kapG X Kc j c γ)⁻¹ * (kapG X Kc j c δ)⁻¹
  rw [hd, kapG_mul X Kc hp0, hk, mul_one, kapG_mul X Kc hp0, mul_inv]
end Formalism.L2.G.Pend
