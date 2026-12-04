-- Prove2me | solution 1 for Formalism.L2.DIV.Cons.dGamSize_record
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T00:14:20.775165+00:00
-- url     : https://prove2.me/submissions/015c31ec-8cdf-4006-a5a1-9c276cdb73f5

import Definitions.hex_54.hex_a0.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityConstruction_RBLam
import Definitions.hex_81.hex_d1.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityConstruction_RBDGam
import Theorems.hex_ba.hex_6f.Thm_Formalism_L2_DIV_Cons_log_card_le_unit_exponent
import Theorems.hex_1d.hex_02.Thm_Formalism_L2_DIV_Cons_log_DGam_le
import Theorems.hex_85.hex_bd.Thm_Formalism_L2_DIV_CSD_DGam_pos
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV Formalism.L2.DIV.Cons
open Formalism.L2.DIV
variable {D : D7}
namespace Formalism.L2.DIV.Cons
theorem _root_.solution {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {m : ℕ} (A : FamIn D.what₂.LL G Pl0 T m)
    (P0 : Subgroup G) (ψ0 : P0 →* D.what₂.LLˣ) (hT : Finite T) (L : SizeData₂ D) (hSG : SizeG L) (hSC : SizeCond L)
    (Del h0 : ℕ) (Nc : ℝ) (hNc : 0 ≤ Nc) (hc : Fintype.card G = D.what₂.restRowsFiniteGroupCard) (u0 : D.what₂.Word)
    (hGam : ∀ j t c, Fintype.card ((A.fam.L j t).S.Gam c) ∣ (D.mem u0).C.DGam)
    (C : ℝ) (hC : 0 ≤ C) (hF : FactDGam D C) (s : ℕ) (cs : ℝ)
    (hs : Real.log (s : ℝ) ≤ cs * (ofRecord D L Del h0).unitE Nc) :
    DGamSize A P0 ψ0 (ofRecord D L Del h0) Nc hT s (2 + 9 * C + cs) := by
  unfold DGamSize
  have hdvd : dgOf A P0 ψ0 hT ∣ Fintype.card G * (D.mem u0).C.DGam := by
    unfold dgOf
    apply Finset.lcm_dvd
    intro p _
    unfold BlockDat.DG
    apply Nat.mul_dvd_mul
    · rw [← Nat.card_eq_fintype_card]
      exact Subgroup.card_subgroup_dvd_card _
    · unfold CSD.DGam
      exact Finset.lcm_dvd fun c _ => hGam p.1 p.2 c
  have hG : 0 < Fintype.card G := Fintype.card_pos
  have hD : 0 < (D.mem u0).C.DGam := (D.mem u0).C.DGam_pos
  have hpos : 0 < Fintype.card G * (D.mem u0).C.DGam := Nat.mul_pos hG hD
  have hle : (dgOf A P0 ψ0 hT : ℝ) ≤ (Fintype.card G : ℝ) * ((D.mem u0).C.DGam : ℝ) := by
    exact_mod_cast Nat.le_of_dvd hpos hdvd
  have hdg : (0 : ℝ) < (dgOf A P0 ψ0 hT : ℝ) := by exact_mod_cast dgOf_pos A P0 ψ0 hT
  have hlog : Real.log (dgOf A P0 ψ0 hT : ℝ) ≤ Real.log (Fintype.card G : ℝ) + Real.log ((D.mem u0).C.DGam : ℝ) := by
    rw [← Real.log_mul (by exact_mod_cast hG.ne') (by exact_mod_cast hD.ne')]
    exact Real.log_le_log hdg hle
  have h1 := log_card_le_unit_exponent (G := G) L hSG hSC Del h0 Nc hNc hc
  have h2 := log_DGam_le L hSC C hC hF u0 Del h0 Nc hNc
  have e : (2 + 9 * C + cs) * (ofRecord D L Del h0).unitE Nc =
      2 * (ofRecord D L Del h0).unitE Nc + 9 * C * (ofRecord D L Del h0).unitE Nc + cs * (ofRecord D L Del h0).unitE Nc := by
    ring
  rw [e]
  linarith
end Formalism.L2.DIV.Cons
