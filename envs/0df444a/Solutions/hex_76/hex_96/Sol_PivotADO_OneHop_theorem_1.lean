-- Prove2me | solution 1 for PivotADO.OneHop.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:19:43.74037+00:00
-- url     : https://prove2.me/submissions/bdc484af-1319-4d2d-9fe8-a069d6f9794a

import Definitions.hex_fa.hex_83.Def_PivotADO_OneHop_Conjecture
import Definitions.hex_df.hex_a8.Def_PivotADO_OneHop_Oracle
import Theorems.hex_f8.hex_12.Thm_PivotADO_OneHop_counting_inequality
import Theorems.hex_53.hex_92.Thm_PivotADO_OneHop_two_mul_edges_ge_card
import Theorems.hex_f5.hex_cb.Thm_PivotADO_OneHop_moore_bound

set_option autoImplicit false
open scoped Classical

namespace PivotADO.OneHop.SolMain

open PivotADO.OneHop

noncomputable def sw {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) (h : G.Reachable u v) :
    G.Walk u v :=
  Classical.choose h.exists_walk_length_eq_edist

lemma sw_spec {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) (h : G.Reachable u v) :
    ((sw G u v h).length : ℕ∞) = G.edist u v :=
  Classical.choose_spec h.exists_walk_length_eq_edist

noncomputable def pathSys {n : ℕ} (G : SimpleGraph (Fin n)) : PathSystem G where
  path u v h := if u ≤ v then sw G u v h else (sw G v u h.symm).reverse
  shortest u v h := by
    split_ifs
    · exact sw_spec G u v h
    · rw [SimpleGraph.Walk.length_reverse, sw_spec, SimpleGraph.edist_comm]
  reverse u v h := by
    rcases lt_trichotomy u v with huv | rfl | huv
    · rw [if_neg (not_le.mpr huv), if_pos huv.le]
    · simp only [le_refl, if_true]
      have h0 : (sw G u u h).length = 0 := by
        have := sw_spec G u u h
        rw [SimpleGraph.edist_self] at this
        exact_mod_cast this
      generalize sw G u u h = w at h0 ⊢
      cases w with
      | nil => rfl
      | cons _ _ => simp at h0
    · rw [if_pos huv.le, if_neg (not_le.mpr huv), SimpleGraph.Walk.reverse_reverse]


lemma pow_two_t_le (d r : ℕ) (hd : 3 ≤ d) (hr : 1 ≤ r) :
    (d - 1) ^ (2 * alignmentDepth d r) ≤ 16 * (d - 1) ^ 4 * r ^ 2 := by
  unfold alignmentDepth
  set b := d - 1 with hb
  have hb2 : 1 < b := by omega
  have hx : 1 < 4 * r := by omega
  set c0 := Nat.clog b (4 * r) with hc0
  have hc0pos : 0 < c0 := Nat.clog_pos hb2 hx
  have hlt : b ^ c0.pred < 4 * r := Nat.pow_pred_clog_lt_self hb2 hx
  have hbc : b ^ c0 ≤ b * (4 * r) := by
    have : c0 = c0.pred + 1 := (Nat.succ_pred_eq_of_pos hc0pos).symm
    rw [this, pow_succ, mul_comm]
    exact Nat.mul_le_mul_left _ hlt.le
  calc b ^ (2 * (1 + c0)) = (b * b ^ c0) ^ 2 := by ring
    _ ≤ (b * (b * (4 * r))) ^ 2 := by gcongr
    _ = 16 * b ^ 4 * r ^ 2 := by ring

lemma lower_rpow (β C k g n : ℝ) (hβ : 1 < β) (hk : 1 ≤ k) (hn : 0 < n)
    (hg : 2 * Real.logb β n - C ≤ g) (c : ℝ) (hc : g / (k + 1) - 2 ≤ c) :
    n ^ (2 / (k + 1)) ≤ β ^ c * β ^ (C / (k + 1) + 2) := by
  have hk1 : 0 < k + 1 := by linarith
  have hβ0 : 0 < β := by linarith
  rw [← Real.rpow_add hβ0]
  have h1 : n ^ (2 / (k + 1)) = β ^ (Real.logb β n * (2 / (k + 1))) := by
    rw [Real.rpow_mul hβ0.le, Real.rpow_logb hβ0 hβ.ne' hn]
  rw [h1]
  apply Real.rpow_le_rpow_of_exponent_le hβ.le
  have h2 : Real.logb β n * (2 / (k + 1)) = (2 * Real.logb β n) / (k + 1) := by ring
  rw [h2]
  have h3 : (2 * Real.logb β n) / (k + 1) ≤ (g + C) / (k + 1) :=
    div_le_div_of_nonneg_right (by linarith) hk1.le
  have h4 : (g + C) / (k + 1) = g / (k + 1) + C / (k + 1) := by ring
  linarith

lemma pairDistance_ge (g : ℕ) (k : ℝ) (hk : 1 ≤ k) :
    (g : ℝ) / (k + 1) - 2 ≤ (pairDistance g k : ℝ) := by
  unfold pairDistance
  have hx : 0 ≤ (g : ℝ) / (k + 1) := div_nonneg (by positivity) (by linarith)
  have hfl := Nat.lt_floor_add_one ((g : ℝ) / (k + 1))
  rcases Nat.eq_zero_or_pos ⌊(g : ℝ) / (k + 1)⌋₊ with h0 | hpos
  · rw [h0] at hfl ⊢; simp; linarith
  · rw [Nat.cast_sub hpos]; push_cast; linarith

lemma pairDistance_mul_le (g : ℕ) (k : ℝ) (hk : 1 ≤ k) (h1 : 1 ≤ pairDistance g k) :
    k * (pairDistance g k : ℝ) + 1 ≤ g := by
  unfold pairDistance at *
  have hk1 : 0 < k + 1 := by linarith
  have hfl := Nat.floor_le (a := (g : ℝ) / (k + 1)) (div_nonneg (by positivity) hk1.le)
  have hpos : 1 ≤ ⌊(g : ℝ) / (k + 1)⌋₊ := by omega
  rw [Nat.cast_sub hpos] at *
  set F : ℝ := (⌊(g : ℝ) / (k + 1)⌋₊ : ℝ)
  have hF : F * (k + 1) ≤ g := by rwa [le_div_iff₀ hk1] at hfl
  have hc1 : (1 : ℝ) ≤ F - 1 := by
    have : (2 : ℝ) ≤ F := by
      have : 2 ≤ ⌊(g : ℝ) / (k + 1)⌋₊ := by omega
      simp only [F]; exact_mod_cast this
    linarith
  push_cast
  nlinarith

end PivotADO.OneHop.SolMain

namespace PivotADO.OneHop.SolMain
open PivotADO.OneHop

lemma edgeCount_regular {n : ℕ} (G : SimpleGraph (Fin n)) (d : ℕ) (hreg : G.IsRegularOfDegree d) :
    (edgeCount G : ℝ) = (d : ℝ) / 2 * n := by
  have h1 := G.sum_degrees_eq_twice_card_edges
  have h2 : ∑ v, G.degree v = n * d := by
    rw [Finset.sum_congr rfl (fun v _ => hreg v)]; simp
  have h3 : edgeCount G = G.edgeFinset.card := by
    unfold edgeCount
    rw [Nat.card_eq_fintype_card, SimpleGraph.edgeFinset_card]
  rw [h3]
  have : (2 : ℝ) * (G.edgeFinset.card : ℝ) = n * d := by exact_mod_cast (h1.symm.trans h2)
  linarith

lemma caseA (β A1 Lg E n d r X Y Z kc1 B2t : ℝ) (hβ : 1 ≤ β) (hA1 : 0 < A1) (hY : 0 < Y)
    (hn : 0 ≤ n) (hd : 0 ≤ d) (hE : 0 ≤ E) (hZ : Z ≤ X * Y)
    (hci : (1 / 4 : ℝ) * n * d * X ≤ 2 * kc1 * B2t * E)
    (hkc : kc1 ≤ A1 * Lg) (hkc0 : 0 ≤ kc1) (hB : B2t ≤ 16 * β ^ 4 * r ^ 2) (hB0 : 0 ≤ B2t) :
    d / (128 * A1 * (Y * β ^ 4)) * (n * Z) ≤ r ^ 2 * Lg * E := by
  have hβ4 : 0 < β ^ 4 := by positivity
  have hden : 0 < 128 * A1 * (Y * β ^ 4) := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hden]
  have e1 : 2 * kc1 * B2t * E ≤ 2 * (A1 * Lg) * (16 * β ^ 4 * r ^ 2) * E := by
    apply mul_le_mul_of_nonneg_right _ hE
    apply mul_le_mul (mul_le_mul_of_nonneg_left hkc (by norm_num)) hB hB0
    nlinarith
  have e2 : d * (n * Z) ≤ d * (n * (X * Y)) := by
    apply mul_le_mul_of_nonneg_left _ hd
    exact mul_le_mul_of_nonneg_left hZ hn
  nlinarith

lemma caseB (Lg E n r Z W : ℝ) (hW : 0 < W) (hn : 0 ≤ n) (hE : n ≤ 2 * E) (hLg : 1 ≤ Lg)
    (hZ : Z ≤ 16 * W * r ^ 2) (hZ0 : 0 ≤ Z) :
    1 / (32 * W) * (n * Z) ≤ r ^ 2 * Lg * E := by
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have hE0 : 0 ≤ E := by linarith
  have h1 : n * Z ≤ 2 * E * (16 * W * r ^ 2) := mul_le_mul hE hZ hZ0 (by linarith)
  have h2 : r ^ 2 * E ≤ r ^ 2 * Lg * E := by
    have : 0 ≤ r ^ 2 * E := by positivity
    nlinarith
  nlinarith

end PivotADO.OneHop.SolMain

open PivotADO.OneHop PivotADO.OneHop.SolMain

theorem solution (hconj : ConstantDegreeGirthConjecture) :
    ∀ k : ℝ, 1 ≤ k → ∃ (Δ : ℕ) (a b κ : ℝ),
      0 < a ∧ 0 < b ∧ 0 < κ ∧
      ∀ N : ℕ, ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
        N ≤ n ∧ (∀ v, G.degree v ≤ Δ) ∧
        a * (n : ℝ) ≤ (edgeCount G : ℝ) ∧ (edgeCount G : ℝ) ≤ b * (n : ℝ) ∧
        ∀ r : ℕ, 1 ≤ r → ∀ O : Oracle G r k,
          κ * (edgeCount G : ℝ) ^ (1 + 2 / (k + 1)) ≤
            (r : ℝ) ^ 2 * Real.log (n : ℝ) * (edgeCount O.storage.graph : ℝ) := by
  intro k hk
  obtain ⟨d, C, hd, hC, hG⟩ := hconj
  have hk1 : 0 < k + 1 := by linarith
  set β : ℝ := ((d - 1 : ℕ) : ℝ) with hβdef
  have hβeq : β = (d : ℝ) - 1 := by
    rw [hβdef, Nat.cast_sub (by omega : 1 ≤ d)]; simp
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hβ2 : (2 : ℝ) ≤ β := by rw [hβeq]; linarith
  have hβ1 : (1 : ℝ) < β := by linarith
  have hβ0 : (0 : ℝ) < β := by linarith
  have hlogβ : 0 < Real.log β := Real.log_pos hβ1
  set e : ℝ := C / (k + 1) with he
  set A1 : ℝ := 2 / Real.log β + 2 with hA1
  have hA1pos : 0 < A1 := by positivity
  set Y : ℝ := β ^ (e + 3) with hYdef
  have hY : 0 < Y := Real.rpow_pos_of_pos hβ0 _
  set W : ℝ := β ^ (e + 6) with hWdef
  have hW : 0 < W := Real.rpow_pos_of_pos hβ0 _
  have hdpos : (0 : ℝ) < d := by linarith
  set K1 : ℝ := d / (128 * A1 * (Y * β ^ 4)) with hK1
  set K2 : ℝ := 1 / (32 * W) with hK2
  have hK1pos : 0 < K1 := by positivity
  have hK2pos : 0 < K2 := by positivity
  set K : ℝ := min K1 K2 with hK
  have hKpos : 0 < K := lt_min hK1pos hK2pos
  set p : ℝ := 1 + 2 / (k + 1) with hp
  have hhalf : (0 : ℝ) < d / 2 := by positivity
  refine ⟨d, d / 2, d / 2, K / (d / 2) ^ p, hhalf, hhalf,
    div_pos hKpos (Real.rpow_pos_of_pos hhalf _), ?_⟩
  intro N
  obtain ⟨n, G, g, hN, hreg, hg, hbound⟩ := hG (max N 3)
  have hn3 : 3 ≤ n := le_trans (le_max_right _ _) hN
  have hm := edgeCount_regular G d hreg
  refine ⟨n, G, le_trans (le_max_left _ _) hN, fun v => (hreg v).le, by rw [hm], by rw [hm], ?_⟩
  intro r hr O
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  have hnpos : (0 : ℝ) < n := by linarith
  have hLg : 1 ≤ Real.log (n : ℝ) := by
    rw [Real.le_log_iff_exp_le hnpos]
    have := Real.exp_one_lt_d9
    linarith
  -- reduce to K * n^p
  have hred : K / (d / 2) ^ p * (edgeCount G : ℝ) ^ p = K * (n : ℝ) ^ p := by
    rw [hm, Real.mul_rpow hhalf.le hnpos.le]
    field_simp
  rw [hred]
  have hnp : (n : ℝ) ^ p = n * (n : ℝ) ^ (2 / (k + 1)) := by
    rw [hp, Real.rpow_add hnpos, Real.rpow_one]
  rw [hnp]
  set E : ℝ := (edgeCount O.storage.graph : ℝ) with hE
  have hE0 : 0 ≤ E := by positivity
  set c := pairDistance g k with hc
  set t := alignmentDepth d r with ht
  have hgC : 2 * Real.logb β (n : ℝ) - C ≤ g := by rw [hβeq]; exact hbound
  have hcge := pairDistance_ge g k hk
  have hlow := lower_rpow β C k g n hβ1 hk hnpos hgC c hcge
  have h2t : β ^ (2 * t) ≤ 16 * β ^ 4 * (r : ℝ) ^ 2 := by
    have := pow_two_t_le d r hd hr
    rw [hβdef]; exact_mod_cast this
  have hZ0 : 0 ≤ (n : ℝ) ^ (2 / (k + 1)) := by positivity
  by_cases hlarge : 2 * t + 1 ≤ c
  · -- main case
    have hci := counting_inequality G d g r k hreg hg hd hr hk O (pathSys G) hlarge
    simp only [Fintype.card_fin] at hci
    have hc1 : 1 ≤ c := by omega
    have hmoore := (moore_bound G d g hreg hg).2 hd
    simp only [Fintype.card_fin] at hmoore
    have hkc := pairDistance_mul_le g k hk hc1
    have hkcA : k * (c : ℝ) + 1 ≤ A1 * Real.log n := by
      have : (g : ℝ) ≤ 2 * Real.logb β n + 2 := by rw [hβeq]; exact hmoore
      have hlb : Real.logb β n = Real.log n / Real.log β := rfl
      have : 2 * Real.logb β n + 2 ≤ A1 * Real.log n := by
        rw [hlb, hA1]
        have : 2 * (Real.log n / Real.log β) = 2 / Real.log β * Real.log n := by ring
        rw [this, add_mul]; linarith
      linarith
    have hZ : (n : ℝ) ^ (2 / (k + 1)) ≤ β ^ (c - 1) * Y := by
      have hsplit : β ^ (c : ℝ) * β ^ (e + 2) = β ^ (c - 1) * Y := by
        rw [hYdef, ← Real.rpow_natCast, ← Real.rpow_add hβ0, ← Real.rpow_add hβ0]
        congr 1
        rw [Nat.cast_sub hc1]; push_cast; ring
      rw [← hsplit]; exact hlow
    have := caseA β A1 (Real.log n) E n d r (β ^ (c - 1)) Y ((n : ℝ) ^ (2 / (k + 1)))
      (k * c + 1) (β ^ (2 * t)) hβ1.le hA1pos hY hnpos.le hdpos.le hE0 hZ hci hkcA
      (by positivity) h2t (by positivity)
    calc K * (n * (n : ℝ) ^ (2 / (k + 1))) ≤ K1 * (n * (n : ℝ) ^ (2 / (k + 1))) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
      _ ≤ _ := this
  · -- small c case
    have htwo := two_mul_edges_ge_card G d r k hreg (by omega) hr hk O
    simp only [Fintype.card_fin] at htwo
    have hnE : (n : ℝ) ≤ 2 * E := by rw [hE]; exact_mod_cast htwo
    have hcle : c ≤ 2 * t := by omega
    have hβc : β ^ c ≤ β ^ (2 * t) := pow_le_pow_right₀ hβ1.le hcle
    have hZ : (n : ℝ) ^ (2 / (k + 1)) ≤ 16 * W * (r : ℝ) ^ 2 := by
      have h1 : β ^ (c : ℝ) * β ^ (e + 2) ≤ 16 * β ^ 4 * (r : ℝ) ^ 2 * β ^ (e + 2) := by
        rw [Real.rpow_natCast]
        exact mul_le_mul_of_nonneg_right (hβc.trans h2t) (by positivity)
      have h2 : 16 * β ^ 4 * (r : ℝ) ^ 2 * β ^ (e + 2) = 16 * W * (r : ℝ) ^ 2 := by
        have hW4 : β ^ (e + 6) = β ^ (e + 2) * β ^ (4 : ℕ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_add hβ0]; congr 1; push_cast; ring
        rw [hWdef, hW4]; ring
      linarith
    have := caseB (Real.log n) E n r ((n : ℝ) ^ (2 / (k + 1))) W hW hnpos.le hnE hLg hZ hZ0
    calc K * (n * (n : ℝ) ^ (2 / (k + 1))) ≤ K2 * (n * (n : ℝ) ^ (2 / (k + 1))) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ ≤ _ := this
