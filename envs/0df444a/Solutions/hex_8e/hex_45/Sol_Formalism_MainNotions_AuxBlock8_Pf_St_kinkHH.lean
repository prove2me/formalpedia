-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.St.kinkHH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:01:14.287387+00:00
-- url     : https://prove2.me/submissions/6da13718-af26-4be1-9ebe-1e44c03ef69a

import Definitions.hex_d3.hex_f6.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_Conclusion1OfGainBoundAll
import Definitions.hex_1d.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_TsumTruncatedShiftLe
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_57.hex_36.Def_Development_AutomorphicArithmetic_OrbitLabellings_EvenAddOrderOfHPOfPowLe
import Definitions.hex_00.hex_c7.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_PartnerCountOfCentral
import Theorems.hex_e1.hex_05.Thm_Formalism_MainNotions_AuxBlock8_Pf_St_phi_posAdd
import Theorems.hex_f8.hex_ed.Thm_Formalism_MainNotions_AuxBlock8_Pf_St_Nv_eq_card
import Theorems.hex_b9.hex_79.Thm_Formalism_MainNotions_AuxBlock8_Pf_St_kink
import Theorems.hex_9e.hex_1c.Thm_Formalism_MainNotions_AuxBlock8_Pf_St_base
import Theorems.hex_e2.hex_67.Thm_Formalism_MainNotions_AuxBlock8_Pf_St_fill_ge_one
import Theorems.hex_94.hex_60.Thm_Formalism_MainNotions_AuxBlock8_Pf_St_kaJ_nonneg
import Theorems.hex_e2.hex_44.Thm_Formalism_MainNotions_AuxBlock8_Pf_St_a_bounds
import Theorems.hex_5c.hex_df.Thm_Formalism_MainNotions_AuxBlock8_Pf_St_partner_of_central
import Theorems.hex_19.hex_18.Thm_Formalism_MainNotions_AuxBlock8_Pf_St_sum_topsOn_V
import Theorems.hex_4f.hex_95.Thm_Formalism_MainNotions_AuxBlock8_Pf_St_sum_topsOn_nV
import Theorems.hex_64.hex_38.Thm_Formalism_MainNotions_AuxBlock8_Pf_sc_x_pos
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf Formalism.MainNotions.AuxBlock8.Pf.St
variable {D : D7} {L : SizeData₂ D}
open Classical
namespace Formalism.MainNotions.AuxBlock8.Pf.St
theorem _root_.solution (X : Inst D L) (P : ParameterChoice' D L) {a b : HH D → ℤ} (hW : InWin L a b) {p : ℕ} (hp : p.Prime)
    (hc : IsResidueClassZero D p) (h1 : Even (addOrderOf (hP D p))) {t0 : HH D} (h0 : X.bs (stepP D p) t0 = t0) {j : ℕ}
    (hj : j ∈ SizeData₂.lifts D) :
    (∑ s ∈ (topsOn X p t0).filter (fun s => ¬ IsV X p s), (fillG X b j (false, s) - (b s : ℝ))) +
      (∑ y ∈ (topsPos D p t0).filter (fun y => ¬ IsTypeV y),
        (if dMinus (topsPos D p t0) y = 0 then 0 else
          min (wPos D p t0 b y : ℝ) ((wPos D p t0 a (posAdd y (addOrderOf (hP D p) - dMinus (topsPos D p t0) y)) : ℝ) /
            (p : ℝ) ^ dMinus (topsPos D p t0) y))) ≤
    (∑ s ∈ (topsOn X p t0).filter (fun s => IsV X p s), Mn X a b p j s) +
      (Nv X p t0 : ℝ) * (L.sc.b' / L.sc.x + L.etaSz) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  obtain ⟨h500, _, hwb, hcG, _⟩ := base P
  have hx := sc_x_pos L.sc
  have hbx : 0 ≤ L.sc.b' / L.sc.x := div_nonneg (by linarith) hx.le
  have hη := L.etaSz_pos
  have hk0 := kaJ_nonneg D j hj
  have hmemT : ∀ y ∈ topsPos D p t0, phi D p t0 y ∈ D.host.TT := fun y hy => (Finset.mem_filter.1 hy).2
  rw [sum_topsOn_nV X hc h0, sum_topsOn_V X hc h0, ← Finset.sum_add_distrib]
  have hk := kink h1 (topsPos D p t0) (p : ℝ) hp2 (fun i => (a (phi D p t0 i) : ℝ))
    (fun i => fill X b j (false, phi D p t0 i))
    (fun x hx => by have := (a_bounds P hW (hmemT x hx)).1; linarith)
    (fun x => by have := fill_ge_one X P hW j (false, phi D p t0 x); linarith)
  have hR : ∑ x ∈ (topsPos D p t0).filter (fun x => IsTypeV x), ∑' e : ℕ, (if Odd e then
      min ((a (phi D p t0 x) : ℝ) / (p : ℝ) ^ e) (fill X b j (false, phi D p t0 (posAdd x e))) else 0) =
      ∑ i ∈ (topsPos D p t0).filter (fun i => IsTypeV i), Mn X a b p j (phi D p t0 i) := by
    apply Finset.sum_congr rfl
    intro x _
    unfold Mn
    apply tsum_congr
    intro e
    rw [partner_of_central hc, phi_posAdd]
  rw [hR] at hk
  have hterm : ∀ y ∈ (topsPos D p t0).filter (fun y => ¬ IsTypeV y),
      (fillG X b j (false, phi D p t0 y) - (b (phi D p t0 y) : ℝ)) +
        (if dMinus (topsPos D p t0) y = 0 then 0 else
          min (wPos D p t0 b y : ℝ) ((wPos D p t0 a (posAdd y (addOrderOf (hP D p) - dMinus (topsPos D p t0) y)) : ℝ) /
            (p : ℝ) ^ dMinus (topsPos D p t0) y)) ≤
      (if dMinus (topsPos D p t0) y = 0 then 0 else
          min (fill X b j (false, phi D p t0 y))
            ((a (phi D p t0 (posAdd y (addOrderOf (hP D p) - dMinus (topsPos D p t0) y))) : ℝ) /
            (p : ℝ) ^ dMinus (topsPos D p t0) y)) + (L.sc.b' / L.sc.x + L.etaSz) := by
    intro y hy
    have hyT := hmemT y (Finset.mem_filter.1 hy).1
    have hf : fill X b j (false, phi D p t0 y) = (b (phi D p t0 y) : ℝ) + X.off j (false, phi D p t0 y) := by
      unfold fill
      rw [if_pos ⟨rfl, hyT⟩]
    obtain ⟨o1, o2⟩ := X.off_top j (false, phi D p t0 y) ⟨rfl, hyT⟩
    unfold fillG
    rw [hf]
    split_ifs with hd
    · linarith
    · have hm : min (wPos D p t0 b y : ℝ)
          ((wPos D p t0 a (posAdd y (addOrderOf (hP D p) - dMinus (topsPos D p t0) y)) : ℝ) /
            (p : ℝ) ^ dMinus (topsPos D p t0) y) ≤
          min ((b (phi D p t0 y) : ℝ) + X.off j (false, phi D p t0 y))
            ((a (phi D p t0 (posAdd y (addOrderOf (hP D p) - dMinus (topsPos D p t0) y))) : ℝ) /
            (p : ℝ) ^ dMinus (topsPos D p t0) y) := by
        apply min_le_min
        · show (b (phi D p t0 y) : ℝ) ≤ _
          linarith
        · exact le_rfl
      linarith
  have hs := Finset.sum_le_sum hterm
  have hcard : (((topsPos D p t0).filter (fun y => ¬ IsTypeV y)).card : ℝ) ≤ (Nv X p t0 : ℝ) := by
    rw [Nv_eq_card X hc h0]
    exact_mod_cast Finset.card_filter_le _ _
  have hmul := mul_le_mul_of_nonneg_right hcard (by linarith : 0 ≤ L.sc.b' / L.sc.x + L.etaSz)
  refine le_trans hs ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  linarith
end Formalism.MainNotions.AuxBlock8.Pf.St
