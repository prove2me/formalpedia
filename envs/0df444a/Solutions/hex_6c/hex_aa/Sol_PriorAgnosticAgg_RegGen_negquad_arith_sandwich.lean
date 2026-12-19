-- Prove2me | solution 1 for PriorAgnosticAgg.RegGen_negquad_arith_sandwich
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T08:27:37.433237+00:00
-- url     : https://prove2.me/submissions/a55c723e-18ca-4d22-98d4-da1114f4db78

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Theorems.hex_71.hex_d4.Thm_PriorAgnosticAgg_RegGen_multiplier_certificate
import Theorems.hex_ef.hex_60.Thm_PriorAgnosticAgg_RegGen_ge_diag

universe u

namespace PriorAgnosticAgg

namespace M2Sand

set_option maxHeartbeats 4000000 in
lemma polyP_lo (s d : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1) (hd : 0 ≤ d) (hL : d ≤ s ^ 2 / 4) :
    0 ≤ 4*d^4 + 10*d^3*s^2 - 18*d^3*s + 15*d^3 + 29*d^2*s^4/4 - 39*d^2*s^3/2 + 71*d^2*s^2/4 - 13*d^2*s/2 + 5*d^2/4 + 7*d*s^6/4 - 6*d*s^5 + 8*d*s^4 - 5*d*s^3 + 5*d*s^2/4 + s^8/16 - 3*s^7/8 + 7*s^6/8 - 7*s^5/8 + 5*s^4/16 := by
  have hb0 : 0 ≤ s^8/16 - 3*s^7/8 + 7*s^6/8 - 7*s^5/8 + 5*s^4/16 := by
    have key0 : ∀ X Y : ℝ, 0 ≤ X → 0 ≤ Y → 0 ≤ (5/16) * X ^ 4 * Y ^ 4 + (3/8) * X ^ 5 * Y ^ 3 + (1/8) * X ^ 6 * Y ^ 2 := by intro X Y hX hY; positivity
    have e0 : s^8/16 - 3*s^7/8 + 7*s^6/8 - 7*s^5/8 + 5*s^4/16 = ((5/16) * (s - 0) ^ 4 * (1 - s) ^ 4 + (3/8) * (s - 0) ^ 5 * (1 - s) ^ 3 + (1/8) * (s - 0) ^ 6 * (1 - s) ^ 2) := by ring
    rw [e0]; exact key0 _ _ (by linarith) (by linarith)
  have hb1 : 0 ≤ 11*s^8/64 - 3*s^7/4 + 11*s^6/8 - 19*s^5/16 + 25*s^4/64 := by
    have key1 : ∀ X Y : ℝ, 0 ≤ X → 0 ≤ Y → 0 ≤ (25/64) * X ^ 4 * Y ^ 4 + (3/8) * X ^ 5 * Y ^ 3 + (5/32) * X ^ 6 * Y ^ 2 := by intro X Y hX hY; positivity
    have e1 : 11*s^8/64 - 3*s^7/4 + 11*s^6/8 - 19*s^5/16 + 25*s^4/64 = ((25/64) * (s - 0) ^ 4 * (1 - s) ^ 4 + (3/8) * (s - 0) ^ 5 * (1 - s) ^ 3 + (5/32) * (s - 0) ^ 6 * (1 - s) ^ 2) := by ring
    rw [e1]; exact key1 _ _ (by linarith) (by linarith)
  have hb2 : 0 ≤ 137*s^8/384 - 85*s^7/64 + 791*s^6/384 - 301*s^5/192 + 185*s^4/384 := by
    have key2 : ∀ X Y : ℝ, 0 ≤ X → 0 ≤ Y → 0 ≤ (185/384) * X ^ 4 * Y ^ 4 + (23/64) * X ^ 5 * Y ^ 3 + (95/384) * X ^ 6 * Y ^ 2 + (1/64) * X ^ 7 * Y ^ 1 + (1/384) * X ^ 8 * Y ^ 0 := by intro X Y hX hY; positivity
    have e2 : 137*s^8/384 - 85*s^7/64 + 791*s^6/384 - 301*s^5/192 + 185*s^4/384 = ((185/384) * (s - 0) ^ 4 * (1 - s) ^ 4 + (23/64) * (s - 0) ^ 5 * (1 - s) ^ 3 + (95/384) * (s - 0) ^ 6 * (1 - s) ^ 2 + (1/64) * (s - 0) ^ 7 * (1 - s) ^ 1 + (1/384) * (s - 0) ^ 8 * (1 - s) ^ 0) := by ring
    rw [e2]; exact key2 _ _ (by linarith) (by linarith)
  have hb3 : 0 ≤ 21*s^8/32 - 279*s^7/128 + 765*s^6/256 - 129*s^5/64 + 75*s^4/128 := by
    have key3 : ∀ X Y : ℝ, 0 ≤ X → 0 ≤ Y → 0 ≤ (75/128) * X ^ 4 * Y ^ 4 + (21/64) * X ^ 5 * Y ^ 3 + (117/256) * X ^ 6 * Y ^ 2 + (3/32) * X ^ 7 * Y ^ 1 + (9/256) * X ^ 8 * Y ^ 0 := by intro X Y hX hY; positivity
    have e3 : 21*s^8/32 - 279*s^7/128 + 765*s^6/256 - 129*s^5/64 + 75*s^4/128 = ((75/128) * (s - 0) ^ 4 * (1 - s) ^ 4 + (21/64) * (s - 0) ^ 5 * (1 - s) ^ 3 + (117/256) * (s - 0) ^ 6 * (1 - s) ^ 2 + (3/32) * (s - 0) ^ 7 * (1 - s) ^ 1 + (9/256) * (s - 0) ^ 8 * (1 - s) ^ 0) := by ring
    rw [e3]; exact key3 _ _ (by linarith) (by linarith)
  have hb4 : 0 ≤ 9*s^8/8 - 27*s^7/8 + 135*s^6/32 - 81*s^5/32 + 45*s^4/64 := by
    have key4 : ∀ X Y : ℝ, 0 ≤ X → 0 ≤ Y → 0 ≤ (45/64) * X ^ 4 * Y ^ 4 + (9/32) * X ^ 5 * Y ^ 3 + (27/32) * X ^ 6 * Y ^ 2 + (9/32) * X ^ 7 * Y ^ 1 + (9/64) * X ^ 8 * Y ^ 0 := by intro X Y hX hY; positivity
    have e4 : 9*s^8/8 - 27*s^7/8 + 135*s^6/32 - 81*s^5/32 + 45*s^4/64 = ((45/64) * (s - 0) ^ 4 * (1 - s) ^ 4 + (9/32) * (s - 0) ^ 5 * (1 - s) ^ 3 + (27/32) * (s - 0) ^ 6 * (1 - s) ^ 2 + (9/32) * (s - 0) ^ 7 * (1 - s) ^ 1 + (9/64) * (s - 0) ^ 8 * (1 - s) ^ 0) := by ring
    rw [e4]; exact key4 _ _ (by linarith) (by linarith)
  have keyB : ∀ U V Z0 Z1 Z2 Z3 Z4 : ℝ, 0 ≤ U → 0 ≤ V → 0 ≤ Z0 → 0 ≤ Z1 → 0 ≤ Z2 → 0 ≤ Z3 → 0 ≤ Z4 → 0 ≤ 1 * Z0 * U ^ 0 * V ^ 4 + 4 * Z1 * U ^ 1 * V ^ 3 + 6 * Z2 * U ^ 2 * V ^ 2 + 4 * Z3 * U ^ 3 * V ^ 1 + 1 * Z4 * U ^ 4 * V ^ 0 := by
    intros; positivity
  have hLd : 0 ≤ s ^ 2 / 4 - d := by linarith
  have eB : (s ^ 2 / 4) ^ 4 * (4*d^4 + 10*d^3*s^2 - 18*d^3*s + 15*d^3 + 29*d^2*s^4/4 - 39*d^2*s^3/2 + 71*d^2*s^2/4 - 13*d^2*s/2 + 5*d^2/4 + 7*d*s^6/4 - 6*d*s^5 + 8*d*s^4 - 5*d*s^3 + 5*d*s^2/4 + s^8/16 - 3*s^7/8 + 7*s^6/8 - 7*s^5/8 + 5*s^4/16) = 1 * (s^8/16 - 3*s^7/8 + 7*s^6/8 - 7*s^5/8 + 5*s^4/16) * d ^ 0 * (s ^ 2 / 4 - d) ^ 4 + 4 * (11*s^8/64 - 3*s^7/4 + 11*s^6/8 - 19*s^5/16 + 25*s^4/64) * d ^ 1 * (s ^ 2 / 4 - d) ^ 3 + 6 * (137*s^8/384 - 85*s^7/64 + 791*s^6/384 - 301*s^5/192 + 185*s^4/384) * d ^ 2 * (s ^ 2 / 4 - d) ^ 2 + 4 * (21*s^8/32 - 279*s^7/128 + 765*s^6/256 - 129*s^5/64 + 75*s^4/128) * d ^ 3 * (s ^ 2 / 4 - d) ^ 1 + 1 * (9*s^8/8 - 27*s^7/8 + 135*s^6/32 - 81*s^5/32 + 45*s^4/64) * d ^ 4 * (s ^ 2 / 4 - d) ^ 0 := by ring
  have hR := keyB d (s ^ 2 / 4 - d) (s^8/16 - 3*s^7/8 + 7*s^6/8 - 7*s^5/8 + 5*s^4/16) (11*s^8/64 - 3*s^7/4 + 11*s^6/8 - 19*s^5/16 + 25*s^4/64) (137*s^8/384 - 85*s^7/64 + 791*s^6/384 - 301*s^5/192 + 185*s^4/384) (21*s^8/32 - 279*s^7/128 + 765*s^6/256 - 129*s^5/64 + 75*s^4/128) (9*s^8/8 - 27*s^7/8 + 135*s^6/32 - 81*s^5/32 + 45*s^4/64) hd hLd hb0 hb1 hb2 hb3 hb4
  rcases eq_or_lt_of_le (by positivity : (0:ℝ) ≤ s ^ 2 / 4) with hz | hz
  · have hd0 : d = 0 := le_antisymm (by linarith) hd
    have eq0 : 4*d^4 + 10*d^3*s^2 - 18*d^3*s + 15*d^3 + 29*d^2*s^4/4 - 39*d^2*s^3/2 + 71*d^2*s^2/4 - 13*d^2*s/2 + 5*d^2/4 + 7*d*s^6/4 - 6*d*s^5 + 8*d*s^4 - 5*d*s^3 + 5*d*s^2/4 + s^8/16 - 3*s^7/8 + 7*s^6/8 - 7*s^5/8 + 5*s^4/16 = s^8/16 - 3*s^7/8 + 7*s^6/8 - 7*s^5/8 + 5*s^4/16 := by rw [hd0]; ring
    rw [eq0]; exact hb0
  · rw [← eB] at hR
    exact (mul_nonneg_iff_of_pos_left (pow_pos hz 4)).1 hR

set_option maxHeartbeats 4000000 in
lemma polyP_hi (s d : ℝ) (h1 : 1 ≤ s) (h2 : s ≤ 2) (hd : 0 ≤ d) (hL : d ≤ (2 - s) ^ 2 / 4) :
    0 ≤ 4*d^4 + 10*d^3*s^2 - 18*d^3*s + 15*d^3 + 29*d^2*s^4/4 - 39*d^2*s^3/2 + 71*d^2*s^2/4 - 13*d^2*s/2 + 5*d^2/4 + 7*d*s^6/4 - 6*d*s^5 + 8*d*s^4 - 5*d*s^3 + 5*d*s^2/4 + s^8/16 - 3*s^7/8 + 7*s^6/8 - 7*s^5/8 + 5*s^4/16 := by
  have hb0 : 0 ≤ s^8/16 - 3*s^7/8 + 7*s^6/8 - 7*s^5/8 + 5*s^4/16 := by
    have key5 : ∀ X Y : ℝ, 0 ≤ X → 0 ≤ Y → 0 ≤ (1/8) * X ^ 2 * Y ^ 6 + (9/8) * X ^ 3 * Y ^ 5 + (65/16) * X ^ 4 * Y ^ 4 + (15/2) * X ^ 5 * Y ^ 3 + (15/2) * X ^ 6 * Y ^ 2 + (4) * X ^ 7 * Y ^ 1 + (1) * X ^ 8 * Y ^ 0 := by intro X Y hX hY; positivity
    have e5 : s^8/16 - 3*s^7/8 + 7*s^6/8 - 7*s^5/8 + 5*s^4/16 = ((1/8) * (s - 1) ^ 2 * (2 - s) ^ 6 + (9/8) * (s - 1) ^ 3 * (2 - s) ^ 5 + (65/16) * (s - 1) ^ 4 * (2 - s) ^ 4 + (15/2) * (s - 1) ^ 5 * (2 - s) ^ 3 + (15/2) * (s - 1) ^ 6 * (2 - s) ^ 2 + (4) * (s - 1) ^ 7 * (2 - s) ^ 1 + (1) * (s - 1) ^ 8 * (2 - s) ^ 0) := by ring
    rw [e5]; exact key5 _ _ (by linarith) (by linarith)
  have hb1 : 0 ≤ 11*s^8/64 - 19*s^7/16 + 53*s^6/16 - 75*s^5/16 + 233*s^4/64 - 25*s^3/16 + 5*s^2/16 := by
    have key6 : ∀ X Y : ℝ, 0 ≤ X → 0 ≤ Y → 0 ≤ (5/32) * X ^ 2 * Y ^ 6 + (11/8) * X ^ 3 * Y ^ 5 + (313/64) * X ^ 4 * Y ^ 4 + (141/16) * X ^ 5 * Y ^ 3 + (133/16) * X ^ 6 * Y ^ 2 + (4) * X ^ 7 * Y ^ 1 + (1) * X ^ 8 * Y ^ 0 := by intro X Y hX hY; positivity
    have e6 : 11*s^8/64 - 19*s^7/16 + 53*s^6/16 - 75*s^5/16 + 233*s^4/64 - 25*s^3/16 + 5*s^2/16 = ((5/32) * (s - 1) ^ 2 * (2 - s) ^ 6 + (11/8) * (s - 1) ^ 3 * (2 - s) ^ 5 + (313/64) * (s - 1) ^ 4 * (2 - s) ^ 4 + (141/16) * (s - 1) ^ 5 * (2 - s) ^ 3 + (133/16) * (s - 1) ^ 6 * (2 - s) ^ 2 + (4) * (s - 1) ^ 7 * (2 - s) ^ 1 + (1) * (s - 1) ^ 8 * (2 - s) ^ 0) := by ring
    rw [e6]; exact key6 _ _ (by linarith) (by linarith)
  have hb2 : 0 ≤ 137*s^8/384 - 539*s^7/192 + 3599*s^6/384 - 3329*s^5/192 + 7553*s^4/384 - 673*s^3/48 + 97*s^2/16 - 3*s/2 + 5/24 := by
    have key7 : ∀ X Y : ℝ, 0 ≤ X → 0 ≤ Y → 0 ≤ (1/384) * X ^ 0 * Y ^ 8 + (1/192) * X ^ 1 * Y ^ 7 + (83/384) * X ^ 2 * Y ^ 6 + (341/192) * X ^ 3 * Y ^ 5 + (2273/384) * X ^ 4 * Y ^ 4 + (81/8) * X ^ 5 * Y ^ 3 + (73/8) * X ^ 6 * Y ^ 2 + (4) * X ^ 7 * Y ^ 1 + (1) * X ^ 8 * Y ^ 0 := by intro X Y hX hY; positivity
    have e7 : 137*s^8/384 - 539*s^7/192 + 3599*s^6/384 - 3329*s^5/192 + 7553*s^4/384 - 673*s^3/48 + 97*s^2/16 - 3*s/2 + 5/24 = ((1/384) * (s - 1) ^ 0 * (2 - s) ^ 8 + (1/192) * (s - 1) ^ 1 * (2 - s) ^ 7 + (83/384) * (s - 1) ^ 2 * (2 - s) ^ 6 + (341/192) * (s - 1) ^ 3 * (2 - s) ^ 5 + (2273/384) * (s - 1) ^ 4 * (2 - s) ^ 4 + (81/8) * (s - 1) ^ 5 * (2 - s) ^ 3 + (73/8) * (s - 1) ^ 6 * (2 - s) ^ 2 + (4) * (s - 1) ^ 7 * (2 - s) ^ 1 + (1) * (s - 1) ^ 8 * (2 - s) ^ 0) := by ring
    rw [e7]; exact key7 _ _ (by linarith) (by linarith)
  have hb3 : 0 ≤ 21*s^8/32 - 739*s^7/128 + 5709*s^6/256 - 50*s^5 + 9285*s^4/128 - 569*s^3/8 + 757*s^2/16 - 81*s/4 + 35/8 := by
    have key8 : ∀ X Y : ℝ, 0 ≤ X → 0 ≤ Y → 0 ≤ (9/256) * X ^ 0 * Y ^ 8 + (5/64) * X ^ 1 * Y ^ 7 + (97/256) * X ^ 2 * Y ^ 6 + (149/64) * X ^ 3 * Y ^ 5 + (915/128) * X ^ 4 * Y ^ 4 + (183/16) * X ^ 5 * Y ^ 3 + (159/16) * X ^ 6 * Y ^ 2 + (4) * X ^ 7 * Y ^ 1 + (1) * X ^ 8 * Y ^ 0 := by intro X Y hX hY; positivity
    have e8 : 21*s^8/32 - 739*s^7/128 + 5709*s^6/256 - 50*s^5 + 9285*s^4/128 - 569*s^3/8 + 757*s^2/16 - 81*s/4 + 35/8 = ((9/256) * (s - 1) ^ 0 * (2 - s) ^ 8 + (5/64) * (s - 1) ^ 1 * (2 - s) ^ 7 + (97/256) * (s - 1) ^ 2 * (2 - s) ^ 6 + (149/64) * (s - 1) ^ 3 * (2 - s) ^ 5 + (915/128) * (s - 1) ^ 4 * (2 - s) ^ 4 + (183/16) * (s - 1) ^ 5 * (2 - s) ^ 3 + (159/16) * (s - 1) ^ 6 * (2 - s) ^ 2 + (4) * (s - 1) ^ 7 * (2 - s) ^ 1 + (1) * (s - 1) ^ 8 * (2 - s) ^ 0) := by ring
    rw [e8]; exact key8 _ _ (by linarith) (by linarith)
  have hb4 : 0 ≤ 9*s^8/8 - 87*s^7/8 + 1507*s^6/32 - 3867*s^5/32 + 13049*s^4/64 - 1877*s^3/8 + 1457*s^2/8 - 88*s + 81/4 := by
    have key9 : ∀ X Y : ℝ, 0 ≤ X → 0 ≤ Y → 0 ≤ (9/64) * X ^ 0 * Y ^ 8 + (9/32) * X ^ 1 * Y ^ 7 + (23/32) * X ^ 2 * Y ^ 6 + (97/32) * X ^ 3 * Y ^ 5 + (549/64) * X ^ 4 * Y ^ 4 + (51/4) * X ^ 5 * Y ^ 3 + (43/4) * X ^ 6 * Y ^ 2 + (4) * X ^ 7 * Y ^ 1 + (1) * X ^ 8 * Y ^ 0 := by intro X Y hX hY; positivity
    have e9 : 9*s^8/8 - 87*s^7/8 + 1507*s^6/32 - 3867*s^5/32 + 13049*s^4/64 - 1877*s^3/8 + 1457*s^2/8 - 88*s + 81/4 = ((9/64) * (s - 1) ^ 0 * (2 - s) ^ 8 + (9/32) * (s - 1) ^ 1 * (2 - s) ^ 7 + (23/32) * (s - 1) ^ 2 * (2 - s) ^ 6 + (97/32) * (s - 1) ^ 3 * (2 - s) ^ 5 + (549/64) * (s - 1) ^ 4 * (2 - s) ^ 4 + (51/4) * (s - 1) ^ 5 * (2 - s) ^ 3 + (43/4) * (s - 1) ^ 6 * (2 - s) ^ 2 + (4) * (s - 1) ^ 7 * (2 - s) ^ 1 + (1) * (s - 1) ^ 8 * (2 - s) ^ 0) := by ring
    rw [e9]; exact key9 _ _ (by linarith) (by linarith)
  have keyB : ∀ U V Z0 Z1 Z2 Z3 Z4 : ℝ, 0 ≤ U → 0 ≤ V → 0 ≤ Z0 → 0 ≤ Z1 → 0 ≤ Z2 → 0 ≤ Z3 → 0 ≤ Z4 → 0 ≤ 1 * Z0 * U ^ 0 * V ^ 4 + 4 * Z1 * U ^ 1 * V ^ 3 + 6 * Z2 * U ^ 2 * V ^ 2 + 4 * Z3 * U ^ 3 * V ^ 1 + 1 * Z4 * U ^ 4 * V ^ 0 := by
    intros; positivity
  have hLd : 0 ≤ (2 - s) ^ 2 / 4 - d := by linarith
  have eB : ((2 - s) ^ 2 / 4) ^ 4 * (4*d^4 + 10*d^3*s^2 - 18*d^3*s + 15*d^3 + 29*d^2*s^4/4 - 39*d^2*s^3/2 + 71*d^2*s^2/4 - 13*d^2*s/2 + 5*d^2/4 + 7*d*s^6/4 - 6*d*s^5 + 8*d*s^4 - 5*d*s^3 + 5*d*s^2/4 + s^8/16 - 3*s^7/8 + 7*s^6/8 - 7*s^5/8 + 5*s^4/16) = 1 * (s^8/16 - 3*s^7/8 + 7*s^6/8 - 7*s^5/8 + 5*s^4/16) * d ^ 0 * ((2 - s) ^ 2 / 4 - d) ^ 4 + 4 * (11*s^8/64 - 19*s^7/16 + 53*s^6/16 - 75*s^5/16 + 233*s^4/64 - 25*s^3/16 + 5*s^2/16) * d ^ 1 * ((2 - s) ^ 2 / 4 - d) ^ 3 + 6 * (137*s^8/384 - 539*s^7/192 + 3599*s^6/384 - 3329*s^5/192 + 7553*s^4/384 - 673*s^3/48 + 97*s^2/16 - 3*s/2 + 5/24) * d ^ 2 * ((2 - s) ^ 2 / 4 - d) ^ 2 + 4 * (21*s^8/32 - 739*s^7/128 + 5709*s^6/256 - 50*s^5 + 9285*s^4/128 - 569*s^3/8 + 757*s^2/16 - 81*s/4 + 35/8) * d ^ 3 * ((2 - s) ^ 2 / 4 - d) ^ 1 + 1 * (9*s^8/8 - 87*s^7/8 + 1507*s^6/32 - 3867*s^5/32 + 13049*s^4/64 - 1877*s^3/8 + 1457*s^2/8 - 88*s + 81/4) * d ^ 4 * ((2 - s) ^ 2 / 4 - d) ^ 0 := by ring
  have hR := keyB d ((2 - s) ^ 2 / 4 - d) (s^8/16 - 3*s^7/8 + 7*s^6/8 - 7*s^5/8 + 5*s^4/16) (11*s^8/64 - 19*s^7/16 + 53*s^6/16 - 75*s^5/16 + 233*s^4/64 - 25*s^3/16 + 5*s^2/16) (137*s^8/384 - 539*s^7/192 + 3599*s^6/384 - 3329*s^5/192 + 7553*s^4/384 - 673*s^3/48 + 97*s^2/16 - 3*s/2 + 5/24) (21*s^8/32 - 739*s^7/128 + 5709*s^6/256 - 50*s^5 + 9285*s^4/128 - 569*s^3/8 + 757*s^2/16 - 81*s/4 + 35/8) (9*s^8/8 - 87*s^7/8 + 1507*s^6/32 - 3867*s^5/32 + 13049*s^4/64 - 1877*s^3/8 + 1457*s^2/8 - 88*s + 81/4) hd hLd hb0 hb1 hb2 hb3 hb4
  rcases eq_or_lt_of_le (by positivity : (0:ℝ) ≤ (2 - s) ^ 2 / 4) with hz | hz
  · have hd0 : d = 0 := le_antisymm (by linarith) hd
    have eq0 : 4*d^4 + 10*d^3*s^2 - 18*d^3*s + 15*d^3 + 29*d^2*s^4/4 - 39*d^2*s^3/2 + 71*d^2*s^2/4 - 13*d^2*s/2 + 5*d^2/4 + 7*d*s^6/4 - 6*d*s^5 + 8*d*s^4 - 5*d*s^3 + 5*d*s^2/4 + s^8/16 - 3*s^7/8 + 7*s^6/8 - 7*s^5/8 + 5*s^4/16 = s^8/16 - 3*s^7/8 + 7*s^6/8 - 7*s^5/8 + 5*s^4/16 := by rw [hd0]; ring
    rw [eq0]; exact hb0
  · rw [← eB] at hR
    exact (mul_nonneg_iff_of_pos_left (pow_pos hz 4)).1 hR

lemma polyP_all {a b : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ 4*((a - b) ^ 2 / 4)^4 + 10*((a - b) ^ 2 / 4)^3*(a + b)^2 - 18*((a - b) ^ 2 / 4)^3*(a + b) + 15*((a - b) ^ 2 / 4)^3 + 29*((a - b) ^ 2 / 4)^2*(a + b)^4/4 - 39*((a - b) ^ 2 / 4)^2*(a + b)^3/2 + 71*((a - b) ^ 2 / 4)^2*(a + b)^2/4 - 13*((a - b) ^ 2 / 4)^2*(a + b)/2 + 5*((a - b) ^ 2 / 4)^2/4 + 7*((a - b) ^ 2 / 4)*(a + b)^6/4 - 6*((a - b) ^ 2 / 4)*(a + b)^5 + 8*((a - b) ^ 2 / 4)*(a + b)^4 - 5*((a - b) ^ 2 / 4)*(a + b)^3 + 5*((a - b) ^ 2 / 4)*(a + b)^2/4 + (a + b)^8/16 - 3*(a + b)^7/8 + 7*(a + b)^6/8 - 7*(a + b)^5/8 + 5*(a + b)^4/16 := by
  obtain ⟨a0, a1⟩ := ha; obtain ⟨b0, b1⟩ := hb
  have hd : 0 ≤ (a - b) ^ 2 / 4 := by positivity
  rcases le_total (a + b) 1 with hs | hs
  · exact polyP_lo (a + b) ((a - b) ^ 2 / 4) (by linarith) hs hd (by nlinarith [mul_nonneg a0 b0])
  · exact polyP_hi (a + b) ((a - b) ^ 2 / 4) hs (by linarith) hd
      (by nlinarith [mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 b1)])

/-- the cubic multiplier `φ(x) = -y + y² - 2y³`, `y = x - 1/2` -/
noncomputable def phim (x : ℝ) : ℝ := -(x - 1 / 2) + (x - 1 / 2) ^ 2 - 2 * (x - 1 / 2) ^ 3

lemma phim_abs {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) : |phim x| ≤ 1 := by
  obtain ⟨h0, h1⟩ := hx
  have hy1 : -(1/2 : ℝ) ≤ x - 1 / 2 := by linarith
  have hy2 : x - 1 / 2 ≤ 1 / 2 := by linarith
  have hsq : (x - 1 / 2) ^ 2 ≤ 1 / 4 := by nlinarith
  unfold phim
  rw [abs_le]; constructor <;> nlinarith [sq_nonneg (x - 1 / 2), mul_nonneg (sub_nonneg.2 hy2) (sq_nonneg (x - 1/2)),
    mul_nonneg (by linarith : (0:ℝ) ≤ x - 1 / 2 + 1 / 2) (sq_nonneg (x - 1/2))]

lemma measurable_phim : Measurable phim := by
  unfold phim; fun_prop

lemma q0 (a b : ℝ) : ((a + b) / 2) ^ 2 ≤ 1 / 4 - phim a * a - phim b * b := by
  have e : 1 / 4 - phim a * a - phim b * b - ((a + b) / 2) ^ 2 =
      (a - b) ^ 2 / 4 + 2 * ((a - 1/2) ^ 2) ^ 2 + 2 * ((b - 1/2) ^ 2) ^ 2 := by
    unfold phim; ring
  nlinarith [sq_nonneg (a - b), sq_nonneg ((a - 1/2) ^ 2), sq_nonneg ((b - 1/2) ^ 2)]

/-- the rational minorant `Q = ab(a+b)/D`, `D = (a²+b²)/2 + (a+b)²/4` -/
noncomputable def Qm (a b : ℝ) : ℝ := a * b * (a + b) / ((a ^ 2 + b ^ 2) / 2 + (a + b) ^ 2 / 4)

lemma q1Q {a b : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1) :
    (1 - Qm a b) ^ 2 ≤ 1 / 4 + phim a * (1 - a) + phim b * (1 - b) := by
  have eR : 1 / 4 + phim a * (1 - a) + phim b * (1 - b) =
      (1 - a) ^ 4 + (1 - b) ^ 4 + 1 / 8 + (a - 1/2) ^ 4 + (b - 1/2) ^ 4 := by
    unfold phim; ring
  rw [eR]
  set D := (a ^ 2 + b ^ 2) / 2 + (a + b) ^ 2 / 4 with hD
  rcases eq_or_lt_of_le (by positivity : (0:ℝ) ≤ D) with hD0 | hD0
  · have : Qm a b = 0 := by unfold Qm; rw [← hD, ← hD0, div_zero]
    rw [this]
    have ha0 : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (a + b)]
    have hb0 : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (a + b)]
    subst ha0 hb0; norm_num
  · have key := polyP_all ha hb
    have eP : 4*((a - b) ^ 2 / 4)^4 + 10*((a - b) ^ 2 / 4)^3*(a + b)^2 - 18*((a - b) ^ 2 / 4)^3*(a + b) + 15*((a - b) ^ 2 / 4)^3 + 29*((a - b) ^ 2 / 4)^2*(a + b)^4/4 - 39*((a - b) ^ 2 / 4)^2*(a + b)^3/2 + 71*((a - b) ^ 2 / 4)^2*(a + b)^2/4 - 13*((a - b) ^ 2 / 4)^2*(a + b)/2 + 5*((a - b) ^ 2 / 4)^2/4 + 7*((a - b) ^ 2 / 4)*(a + b)^6/4 - 6*((a - b) ^ 2 / 4)*(a + b)^5 + 8*((a - b) ^ 2 / 4)*(a + b)^4 - 5*((a - b) ^ 2 / 4)*(a + b)^3 + 5*((a - b) ^ 2 / 4)*(a + b)^2/4 + (a + b)^8/16 - 3*(a + b)^7/8 + 7*(a + b)^6/8 - 7*(a + b)^5/8 + 5*(a + b)^4/16 = ((1 - a) ^ 4 + (1 - b) ^ 4 + 1 / 8 + (a - 1/2) ^ 4 + (b - 1/2) ^ 4) * D ^ 2
        - (D - a * b * (a + b)) ^ 2 := by rw [hD]; ring
    rw [eP] at key
    have eQ : 1 - Qm a b = (D - a * b * (a + b)) / D := by
      unfold Qm; rw [← hD]; field_simp
    rw [eQ, div_pow, div_le_iff₀ (by positivity)]
    linarith

lemma Qm_le {a b : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1) :
    Qm a b ≤ a * b * Real.sqrt (2 / (a ^ 2 + b ^ 2)) := by
  obtain ⟨a0, a1⟩ := ha; obtain ⟨b0, b1⟩ := hb
  rcases eq_or_lt_of_le (by positivity : (0:ℝ) ≤ a ^ 2 + b ^ 2) with h0 | h0
  · have ha0 : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hb0 : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    subst ha0 hb0; simp [Qm]
  · set r := Real.sqrt (2 / (a ^ 2 + b ^ 2)) with hr
    have hr0 : 0 < r := Real.sqrt_pos.2 (by positivity)
    set z := (a ^ 2 + b ^ 2) / 2 with hz
    have hz0 : 0 < z := by rw [hz]; positivity
    have hrz : z * r ^ 2 = 1 := by
      rw [hr, Real.sq_sqrt (by positivity), hz]; field_simp
    set A := (a + b) / 2 with hA
    set D := (a ^ 2 + b ^ 2) / 2 + (a + b) ^ 2 / 4 with hD
    have hDzA : D = z + A ^ 2 := by rw [hD, hz, hA]; ring
    have hD0 : 0 < D := by rw [hDzA]; positivity
    have hkey : r * D - (a + b) = r * (z * r - A) ^ 2 := by
      rw [hDzA]; linear_combination (2 * A - r * z) * hrz + 2 * hA
    have hsD : (a + b) / D ≤ r := by
      rw [div_le_iff₀ hD0]; nlinarith [mul_nonneg hr0.le (sq_nonneg (z * r - A))]
    have : Qm a b = a * b * ((a + b) / D) := by unfold Qm; rw [← hD]; ring
    rw [this]
    exact mul_le_mul_of_nonneg_left hsD (mul_nonneg a0 b0)

lemma low_nonneg {a b : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ a * b * Real.sqrt (2 / (a ^ 2 + b ^ 2)) :=
  mul_nonneg (mul_nonneg ha.1 hb.1) (Real.sqrt_nonneg _)

end M2Sand

/-- **Aggregators between the power mean `M_{-2}` and the arithmetic mean are general-minimax.** -/
theorem RegGen_negquad_arith_sandwich_aux (f : ℝ → ℝ → ℝ) (hfm : Measurable (Function.uncurry f))
    (hsand : ∀ x₁ ∈ Set.Icc (0:ℝ) 1, ∀ x₂ ∈ Set.Icc (0:ℝ) 1,
      x₁ * x₂ * Real.sqrt (2 / (x₁ ^ 2 + x₂ ^ 2)) ≤ f x₁ x₂ ∧ f x₁ x₂ ≤ (x₁ + x₂) / 2) :
    RegGen.{u} f = ((1 / 4 : ℝ) : EReal) := by
  have hf : IsAggFn f := by
    intro a ha b hb
    obtain ⟨h1, h2⟩ := hsand a ha b hb
    exact ⟨(M2Sand.low_nonneg ha hb).trans h1, by linarith [ha.2, hb.2]⟩
  refine le_antisymm ((RegGen_multiplier_certificate.{u}).1 f M2Sand.phim 1 hf hfm
    M2Sand.measurable_phim (fun x hx => M2Sand.phim_abs hx) ?_) ?_
  · intro a ha b hb
    obtain ⟨h1, h2⟩ := hsand a ha b hb
    have hf0 : 0 ≤ f a b := (M2Sand.low_nonneg ha hb).trans h1
    have hf1 : f a b ≤ 1 := by linarith [ha.2, hb.2]
    constructor
    · exact (pow_le_pow_left₀ hf0 h2 2).trans (M2Sand.q0 a b)
    · have k1 : 0 ≤ 1 - f a b := by linarith
      have k2 : 1 - f a b ≤ 1 - M2Sand.Qm a b := by linarith [M2Sand.Qm_le ha hb]
      exact (pow_le_pow_left₀ k1 k2 2).trans (M2Sand.q1Q ha hb)
  · have hm : (1 / 2 : ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩
    obtain ⟨h1, h2⟩ := hsand _ hm _ hm
    have hs : Real.sqrt (2 / ((1 / 2 : ℝ) ^ 2 + (1 / 2) ^ 2)) = 2 := by
      rw [show 2 / ((1 / 2 : ℝ) ^ 2 + (1 / 2) ^ 2) = 2 ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    rw [hs] at h1
    have e : f (1 / 2) (1 / 2) = 1 / 2 := by norm_num at h1 h2; linarith
    have h := (RegGen_ge_diag.{u} f (1 / 2) ⟨by norm_num, by norm_num⟩).2
    refine le_trans (EReal.coe_le_coe_iff.2 ?_) h
    rw [e]; norm_num

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution (f : ℝ → ℝ → ℝ) (hfm : Measurable (Function.uncurry f))
    (hsand : ∀ x₁ ∈ Set.Icc (0:ℝ) 1, ∀ x₂ ∈ Set.Icc (0:ℝ) 1,
      x₁ * x₂ * Real.sqrt (2 / (x₁ ^ 2 + x₂ ^ 2)) ≤ f x₁ x₂ ∧ f x₁ x₂ ≤ (x₁ + x₂) / 2) :
    RegGen.{u} f = ((1 / 4 : ℝ) : EReal) :=
  RegGen_negquad_arith_sandwich_aux.{u} f hfm hsand
