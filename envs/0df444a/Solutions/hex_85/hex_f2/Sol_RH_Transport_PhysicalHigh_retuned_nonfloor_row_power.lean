-- Prove2me | solution 1 for RH.Transport.PhysicalHigh.retuned_nonfloor_row_power
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-28T09:28:42.316992+00:00
-- url     : https://prove2.me/submissions/5d5256db-3e1a-4ebd-b21d-e055251ff359

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_c2.hex_12.Def_GRH_UniformTransportRetuning
import Theorems.hex_f9.hex_f8.Thm_GRH_quadratic_transport_certificate_below_record
import Theorems.hex_c7.hex_86.Thm_RH_Transport_Certificate_adaptive_count_bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace OAI

namespace SevenEighths.Endpoint

noncomputable section

def denominator (y : ℝ) : ℝ := (37 + 34 * y) / 18

def primeWeight (y : ℝ) : ℝ := (7 + 18 * y + 8 * y ^ 2) / 9

def balanceDenominator (δ y : ℝ) : ℝ :=
  (5 / 6 - δ) * denominator y + δ * primeWeight y

def certificateWeight (y : ℝ) : ℝ := 51 + 41 * y

def balancedCutoff (δ y : ℝ) : ℝ :=
  1 + δ * primeWeight y / (2 * balanceDenominator δ y)

def balancedRowCount (δ y : ℝ) : ℝ :=
  1 - 5 / 6 + (5 / 6 - δ) * balancedCutoff δ y

end
end SevenEighths.Endpoint
end OAI

namespace OAI.SevenEighths.ProbeHighRowFamily
noncomputable section
def adaptiveRowExponent (δ q Δ ε εm slotMesh ν : ℝ) : ℝ :=
  if δ≤5/6 then Endpoint.balancedRowCount δ (1/2-q/δ)+Δ/4+159*ε+εm+slotMesh+7*ν
  else 1-δ+78*ε+εm

end
end OAI.SevenEighths.ProbeHighRowFamily

namespace RH.Transport.PhysicalHigh
theorem balanced_count_eq (δ x : ℝ) :
    OAI.SevenEighths.Endpoint.balancedRowCount δ (1 / 2 - x) =
      RH.Transport.Endpoint.adaptiveCount δ x := by
  have hJ : OAI.SevenEighths.Endpoint.balanceDenominator δ (1 / 2 - x) =
      RH.Transport.Endpoint.countDenominator δ x := by
    unfold OAI.SevenEighths.Endpoint.balanceDenominator
      OAI.SevenEighths.Endpoint.denominator OAI.SevenEighths.Endpoint.primeWeight
      RH.Transport.Endpoint.countDenominator
    ring
  have hP : OAI.SevenEighths.Endpoint.primeWeight (1 / 2 - x) =
      (2 - 8 * x / 9) * (1 - x) := by
    unfold OAI.SevenEighths.Endpoint.primeWeight
    ring
  unfold OAI.SevenEighths.Endpoint.balancedRowCount
    OAI.SevenEighths.Endpoint.balancedCutoff
  rw [hJ, hP]
  unfold RH.Transport.Endpoint.adaptiveCount
  ring

end RH.Transport.PhysicalHigh

namespace RH.Transport.PhysicalHigh
noncomputable section
open OAI.SevenEighths.ProbeHighRowFamily

abbrev ledgerSignal : ℝ := GRH.TransportRetuning.boundary - 2147607 / 3125000

def profileExponent (a e : ℝ) : ℝ :=
  GRH.TransportRetuning.lx * (4 / 25) + a + 16 * e - 33 / 50 -
    GRH.TransportRetuning.ly * (a + 6 * e)

def arithmeticExponent (N : ℕ) (a v d R q e eps loss mesh overhead : ℝ) : ℝ :=
  overhead + d * R + v * (a - 1 / 2 + 12 * e + eps * (N + 8) - 17 / 50) +
    loss - (4 / 25) * GRH.TransportRetuning.ell + q * GRH.TransportRetuning.ell +
    mesh * GRH.TransportRetuning.ell

theorem adaptiveRowExponent_zero {a q ε εm slot ν : ℝ} (ha : a ≤ 7 / 8) :
    adaptiveRowExponent (2 * a - 1) q 0 ε εm slot ν =
      RH.Transport.Endpoint.adaptiveCount (2 * a - 1) (q / (2 * a - 1)) +
        (159 * ε + εm + slot + 7 * ν) := by
  have hd : 2 * a - 1 ≤ (5 / 6 : ℝ) := by linarith
  simp only [adaptiveRowExponent, if_pos hd, balanced_count_eq, zero_div, add_zero]
  ring

theorem tuned_accounting (N : ℕ) (a q v d countLoss e eps loss mesh overhead : ℝ)
    (ha : (1 / 2 : ℝ) < a) :
    profileExponent a e + arithmeticExponent N a v d
      (RH.Transport.Endpoint.adaptiveCount (2 * a - 1) (q / (2 * a - 1)) + countLoss)
      q e eps loss mesh overhead =
    ledgerSignal +
      GRH.TransportRetuning.highExponent v (2 * a - 1) (q / (2 * a - 1)) +
      (d - v) * RH.Transport.Endpoint.adaptiveCount (2 * a - 1) (q / (2 * a - 1)) +
      d * countLoss + e * (16 - 6 * GRH.TransportRetuning.ly) + 12 * v * e +
      v * eps * (N + 8) + loss + mesh * GRH.TransportRetuning.ell + overhead := by
  have hd : 2 * a - 1 ≠ 0 := by linarith
  have hq : (2 * a - 1) * (q / (2 * a - 1)) = q := mul_div_cancel₀ q hd
  unfold profileExponent arithmeticExponent GRH.TransportRetuning.highExponent
    GRH.TransportRetuning.rowSlope Certificate.rowSlope
  rw [hq]

  unfold ledgerSignal GRH.TransportRetuning.h GRH.TransportRetuning.ly GRH.TransportRetuning.lx
  norm_num [TunedCandidate.hAt, TunedCandidate.lyAt, TunedCandidate.lxAt,
    GRH.TransportRetuning.b, TunedCandidate.b] <;> ring

theorem tuned_mixed_saving (N : ℕ) (a q v d countLoss μ e eps loss mesh overhead saving : ℝ)
    (ha : (51 / 100 : ℝ) < a) (ha' : a ≤ 7 / 8)
    (hq : 0 ≤ q) (hq' : q ≤ (2 * a - 1) / 2)
    (hv : v ≤ (GRH.TransportRetuning.h + GRH.TransportRetuning.buffer)) (hd : d ≤ 1)
    (hμ : 0 ≤ μ) (hdv : d - v ≤ μ) (hcount : 0 ≤ countLoss)
    (he : 0 ≤ e) (heps : 0 ≤ eps)
    (hbudget : countLoss + μ + 26 * e + eps * (N + 8) + loss +
      mesh * GRH.TransportRetuning.ell + overhead + saving ≤ (3 / 4000000000000 : ℝ)) :
    profileExponent a e + arithmeticExponent N a v d
      (RH.Transport.Endpoint.adaptiveCount (2 * a - 1) (q / (2 * a - 1)) + countLoss)
      q e eps loss mesh overhead ≤ ledgerSignal - saving := by
  have hδ : 0 < 2 * a - 1 := by linarith
  have hlo : (1 / 50 : ℝ) ≤ 2 * a - 1 := by linarith
  have hhi : 2 * a - 1 ≤ (3 / 4 : ℝ) := by linarith
  have hx : 0 ≤ q / (2 * a - 1) := div_nonneg hq hδ.le
  have hx' : q / (2 * a - 1) ≤ (1 / 2 : ℝ) :=
    (div_le_iff₀ hδ).mpr (by linarith)
  have hend := (GRH.quadratic_transport_certificate_below_record.2.2.2 _ _ hlo hhi hx hx').2.2 v hv
  obtain ⟨hRlo, hRhi⟩ := _root_.RH.Transport.Certificate.adaptive_count_bounds hlo hhi hx hx'
  have hR0 : 0 ≤ RH.Transport.Endpoint.adaptiveCount (2 * a - 1) (q / (2 * a - 1)) := by
    linarith
  have hdiff1 := mul_le_mul_of_nonneg_right hdv hR0
  have hdiff2 := mul_le_mul_of_nonneg_left hRhi hμ
  have hdiff : (d - v) * RH.Transport.Endpoint.adaptiveCount (2 * a - 1) (q / (2 * a - 1)) ≤ μ := by
    linarith
  have hcount' := mul_le_mul_of_nonneg_right hd hcount
  have hv1 : v ≤ 1 := hv.trans (by norm_num [GRH.TransportRetuning.h, GRH.TransportRetuning.ell, Geometry.ell, GRH.TransportRetuning.p, GRH.TransportRetuning.b, TunedCandidate.b, TunedCandidate.hAt, GRH.TransportRetuning.buffer, TunedCandidate.zeta])
  have hly : (1 / 3 : ℝ) ≤ GRH.TransportRetuning.ly := by
    norm_num [GRH.TransportRetuning.ly, GRH.TransportRetuning.ell, Geometry.ell,
      GRH.TransportRetuning.p, GRH.TransportRetuning.b, TunedCandidate.b, TunedCandidate.lyAt]
  have hprofile := mul_le_mul_of_nonneg_left
    (show 16 - 6 * GRH.TransportRetuning.ly ≤ (14 : ℝ) by linarith) he
  have hve := mul_le_mul_of_nonneg_right hv1 he
  have hveps := mul_le_mul_of_nonneg_right hv1
    (show 0 ≤ eps * (N + 8) by positivity)
  rw [tuned_accounting N a q v d countLoss e eps loss mesh overhead (by linarith)]
  nlinarith only [hend, hdiff, hcount', hprofile, hve, hveps, hbudget]

theorem checked_retuned_nonfloor_row_power (N : ℕ)
    (a q v d ε εm slot ν μ e eps loss mesh overhead saving Z : ℝ)
    (hZ : 1 ≤ Z) (ha : (51 / 100 : ℝ) < a) (ha' : a ≤ 7 / 8)
    (hq : 0 ≤ q) (hq' : q ≤ (2*a-1)/2)
    (hv : v ≤ (GRH.TransportRetuning.h + GRH.TransportRetuning.buffer)) (hd : d ≤ 1)
    (hμ : 0 ≤ μ) (hdv : d-v ≤ μ) (he : 0 ≤ e) (heps : 0 ≤ eps)
    (hcount : 0 ≤ 159*ε + εm + slot + 7*ν)
    (hb : (159*ε + εm + slot + 7*ν) + μ + 26*e + eps*(N+8) + loss +
      mesh*GRH.TransportRetuning.ell + overhead + saving ≤ (3 / 4000000000000 : ℝ)) :
    Z ^ profileExponent a e * Z ^ arithmeticExponent N a v d
        (adaptiveRowExponent (2*a-1) q 0 ε εm slot ν) q e eps loss mesh overhead ≤
      Z ^ ((0.8749570697994 : ℝ) - 2147607/3125000 - saving) := by
  rw [← Real.rpow_add (lt_of_lt_of_le zero_lt_one hZ),
      adaptiveRowExponent_zero (q := q) (ε := ε) (εm := εm) (slot := slot) (ν := ν) ha']
  apply Real.rpow_le_rpow_of_exponent_le hZ
  have h := tuned_mixed_saving N a q v d (159*ε + εm + slot + 7*ν)
    μ e eps loss mesh overhead saving ha ha' hq hq' hv hd hμ hdv hcount he heps hb
  have hbdy : GRH.TransportRetuning.boundary = (0.8749570697994 : ℝ) := by
    norm_num [GRH.TransportRetuning.boundary, TunedCandidate.boundaryAt, GRH.TransportRetuning.ell,
      Geometry.ell, GRH.TransportRetuning.p]
  simpa only [ledgerSignal, hbdy] using h

end
end RH.Transport.PhysicalHigh

open RH.Transport RH.Transport.PhysicalHigh

theorem solution (N : ℕ)
    (a q v d ε εm slot ν μ e eps loss mesh overhead saving Z : ℝ)
    (hZ : 1 ≤ Z) (ha : (51 / 100 : ℝ) < a) (ha' : a ≤ 7 / 8)
    (hq : 0 ≤ q) (hq' : q ≤ (2*a-1)/2)
    (hv : v ≤ (GRH.TransportRetuning.h + GRH.TransportRetuning.buffer)) (hd : d ≤ 1)
    (hμ : 0 ≤ μ) (hdv : d-v ≤ μ) (he : 0 ≤ e) (heps : 0 ≤ eps)
    (hcount : 0 ≤ 159*ε + εm + slot + 7*ν)
    (hb : (159*ε + εm + slot + 7*ν) + μ + 26*e + eps*(N+8) + loss +
      mesh*GRH.TransportRetuning.ell + overhead + saving ≤ (3 / 4000000000000 : ℝ)) :
    Z ^ ((GRH.TransportRetuning.lx * (4/25)) + a + 16*e - 33/50 - GRH.TransportRetuning.ly*(a+6*e)) * Z ^ (overhead + d * (RH.Transport.Endpoint.adaptiveCount (2*a-1) (q/(2*a-1)) +
        (159*ε + εm + slot + 7*ν)) + v * (a - 1/2 + 12*e + eps*(N+8) - 17/50) +
        loss - (4/25)*GRH.TransportRetuning.ell + q*GRH.TransportRetuning.ell +
        mesh*GRH.TransportRetuning.ell) ≤
      Z ^ ((0.8749570697994 : ℝ) - 2147607/3125000 - saving) := by
  have result := checked_retuned_nonfloor_row_power N a q v d ε εm slot ν μ e eps loss mesh overhead saving Z
    hZ ha ha' hq hq' hv hd hμ hdv he heps hcount hb
  rw [adaptiveRowExponent_zero ha'] at result
  simpa only [profileExponent, arithmeticExponent] using result
