-- Prove2me | solution 1 for ChiralCurvatureRectification.sylvester_cartan_trace_ceiling
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T10:14:03.56681+00:00
-- url     : https://prove2.me/submissions/074553f2-e794-4859-a1e0-89eafcbaa7f2

import Definitions.hex_ef.hex_57.Def_ChiralCurvatureRectification_8BF9FQ
import Theorems.hex_e9.hex_6d.Thm_ChiralCurvatureRectification_countPos_add_countNeg_le_length
import Theorems.hex_ce.hex_87.Thm_ChiralCurvatureRectification_listSum_split
import Theorems.hex_c7.hex_03.Thm_ChiralCurvatureRectification_mem_le_sumPos
import Theorems.hex_cc.hex_b7.Thm_ChiralCurvatureRectification_neg_mem_le_sumNegMag
import Theorems.hex_69.hex_d3.Thm_ChiralCurvatureRectification_sumNegMag_le_countNeg_mul
import Theorems.hex_04.hex_23.Thm_ChiralCurvatureRectification_sumPos_le_countPos_mul

open ChiralCurvatureRectification ChiralCurvatureRectification.ZOmega ZOmega

theorem solution (L : List Int) (r : Nat) (lmax lmin : Int)
    (htrace : listSum L = 0)
    (hpos_r : countPos L ≤ r)
    (hneg_r : countNeg L ≤ r)
    (hlmax_mem : lmax ∈ L) (hlmax_pos : lmax > 0)
    (hlmin_mem : -lmin ∈ L) (hlmin_pos : lmin > 0)
    (hub : ∀ x ∈ L, x ≤ lmax)
    (hlb : ∀ x ∈ L, -lmin ≤ x) :
    lmax ≤ (Nat.min (L.length - 1) r : Int) * lmin ∧
    lmin ≤ (Nat.min (L.length - 1) r : Int) * lmax := by
  have hsplit := listSum_split L
  have heq : sumPos L = sumNegMag L := by omega
  have h1 : lmax ≤ sumPos L := mem_le_sumPos L lmax hlmax_mem
  have h2 : lmin ≤ sumNegMag L := by
    have := neg_mem_le_sumNegMag L (-lmin) hlmin_mem
    omega
  have h3 : sumPos L ≤ (countPos L : Int) * lmax := sumPos_le_countPos_mul L lmax hub
  have h4 : sumNegMag L ≤ (countNeg L : Int) * lmin := sumNegMag_le_countNeg_mul L lmin hlb
  have hlen := countPos_add_countNeg_le_length L
  have hcp_ge1 : countPos L ≥ 1 := by
    cases Nat.eq_zero_or_pos (countPos L) with
    | inl hcz =>
      rw [hcz] at h3
      omega
    | inr hpos => omega
  have hcn_ge1 : countNeg L ≥ 1 := by
    cases Nat.eq_zero_or_pos (countNeg L) with
    | inl hcz =>
      rw [hcz] at h4
      omega
    | inr hpos => omega
  have hcp_le : countPos L ≤ Nat.min (L.length - 1) r := Nat.le_min.mpr ⟨by omega, hpos_r⟩
  have hcn_le : countNeg L ≤ Nat.min (L.length - 1) r := Nat.le_min.mpr ⟨by omega, hneg_r⟩
  constructor
  · have hmul : (countNeg L : Int) * lmin ≤ (Nat.min (L.length - 1) r : Int) * lmin := by
      have hc : (countNeg L : Int) ≤ (Nat.min (L.length - 1) r : Int) := Int.ofNat_le.mpr hcn_le
      exact Int.mul_le_mul_of_nonneg_right hc (by omega)
    omega
  · have hmul : (countPos L : Int) * lmax ≤ (Nat.min (L.length - 1) r : Int) * lmax := by
      have hc : (countPos L : Int) ≤ (Nat.min (L.length - 1) r : Int) := Int.ofNat_le.mpr hcp_le
      exact Int.mul_le_mul_of_nonneg_right hc (by omega)
    omega
