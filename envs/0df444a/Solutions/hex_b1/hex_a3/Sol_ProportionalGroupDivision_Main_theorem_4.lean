-- Prove2me | solution 1 for ProportionalGroupDivision.Main.theorem_4
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:36:03.479559+00:00
-- url     : https://prove2.me/submissions/befbccf6-0882-4107-bc3c-c3cea3078ad3
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_2a.hex_b2.Def_ProportionalGroupDivision_Main_Structured
import Definitions.hex_54.hex_ae.Def_ProportionalGroupDivision_Main_Discrepancy
import Theorems.hex_2c.hex_09.Thm_ProportionalGroupDivision_Main_lemma_14
import Theorems.hex_75.hex_67.Thm_ProportionalGroupDivision_Main_lemma_16
import Theorems.hex_fa.hex_e9.Thm_ProportionalGroupDivision_Main_theorem_6
import Theorems.hex_6a.hex_9a.Thm_ProportionalGroupDivision_Main_theorem_8
import Theorems.hex_69.hex_60.Thm_ProportionalGroupDivision_Main_theorem_9

open scoped BigOperators ENNReal
open ProportionalGroupDivision.Main

namespace T4aux

theorem logb_bound (ρ : ℝ) (hρ : 1 ≤ ρ) :
    Real.logb 2 (4 * ρ) * Real.sqrt (Real.logb 2 (4 * ρ)) ≤
      7 * Real.sqrt (Real.log ρ ^ 3 + 1) := by
  have hρ0 : 0 < ρ := by linarith
  set t := Real.log ρ with ht
  have t0 : 0 ≤ t := Real.log_nonneg hρ
  have hl2 : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  have hl2p : 0 < Real.log 2 := by linarith
  have hL : Real.logb 2 (4 * ρ) = 2 + t / Real.log 2 := by
    rw [Real.logb, Real.log_mul (by norm_num) hρ0.ne']
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]; norm_num
    rw [this]; field_simp; rw [ht]
  set L := Real.logb 2 (4 * ρ) with hLdef
  have hLle : L ≤ 2 + 3 / 2 * t := by
    rw [hL]
    have : t / Real.log 2 ≤ 3 / 2 * t := by
      rw [div_le_iff₀ hl2p]; nlinarith
    linarith
  have hL0 : 0 ≤ L := by rw [hL]; positivity
  have hsq : L * Real.sqrt L = Real.sqrt (L ^ 3) := by
    rw [show L ^ 3 = L ^ 2 * L by ring, Real.sqrt_mul (by positivity), Real.sqrt_sq hL0]
  rw [hsq, show (7:ℝ) = Real.sqrt 49 by
      rw [show (49:ℝ) = 7^2 by norm_num, Real.sqrt_sq (by norm_num)],
    ← Real.sqrt_mul (by norm_num)]
  apply Real.sqrt_le_sqrt
  have h3 : L ^ 3 ≤ (2 + 3 / 2 * t) ^ 3 := pow_le_pow_left₀ hL0 hLle 3
  have : (2 + 3 / 2 * t) ^ 3 ≤ 49 * (t ^ 3 + 1) := by
    nlinarith [sq_nonneg (t - 1), sq_nonneg t, mul_nonneg t0 (sq_nonneg (t-1)), pow_nonneg t0 3]
  linarith

theorem sqrt_mul_div (N k : ℝ) (hN : 0 ≤ N) (hk : 0 < k) :
    Real.sqrt (N * k) / k = Real.sqrt (N / k) := by
  rw [show N * k = (N / k) * (k * k) by field_simp, Real.sqrt_mul (by positivity),
    Real.sqrt_mul_self hk.le]
  field_simp

theorem ub_inst (C C' : ℝ) (hC : 0 < C) (hC' : 0 < C')
    (h8 : ∀ (k : ℕ) (hk : 0 < k) (n : Fin k → ℕ), Antitone n → (∀ i, 0 < n i) →
      ∀ (m : ℕ) (A : GroupMatrices n m) (Δ : (i : Fin k) → Fin (n i) → ℝ),
        (∀ i, IsStructured (A i) (Δ i)) →
      ∀ r d : ℝ, (∀ (i : Fin k) (j : Fin (n i)) (i' : Fin k) (j' : Fin (n i')),
          Δ i j / Δ i' j' ≤ r) →
        0 < d → d ≤ (n ⟨0, hk⟩ : ℝ) → (∀ (i : Fin k) (j : Fin (n i)), d ≤ Δ i j) →
        ∃ σ : Fin m → Fin k, ∀ (i : Fin k) (j : Fin (n i)),
          |rowGain A σ i j - rowShare A i j| ≤
            C' * Xi C ((n ⟨0, hk⟩ : ℝ) / d) r * Real.sqrt (Δ i j))
    (h9 : ∀ (k : ℕ) (hk : 0 < k)
      (n : Fin k → ℕ) (hmono : Antitone n) (hpos : ∀ i, 0 < n i) (m : ℕ) (A : GroupMatrices n m)
      (hA : IsUnitEntries A),
      ∃ w : Fin m → Option (Fin k),
      (((Finset.univ.filter (fun g => w g ≠ none)).card : ℝ) ≤
        (C' * Xi C ((n ⟨0, hk⟩ : ℝ) * k / ∑ i, (n i : ℝ)) ((n ⟨0, hk⟩ : ℝ) * k / ∑ i, (n i : ℝ))
            + 1) * Real.sqrt ((∑ i, (n i : ℝ)) * k)) ∧
      ∀ i : Fin k, ∃ (p : Equiv.Perm (Fin (n i))) (Δ : Fin (n i) → ℝ),
        (∀ ℓ, Δ (p ℓ) ≤ n ⟨0, hk⟩ ∧ (∑ i, (n i : ℝ)) / k ≤ Δ (p ℓ)) ∧ Antitone (Δ ∘ p) ∧
        IsStructured (fun (ℓ : Fin (n i)) (g : {g : Fin m // w g = none}) => A i (p ℓ) g)
          (Δ ∘ p) ∧
        ∀ j : Fin (n i),
          C' * Xi C ((n ⟨0, hk⟩ : ℝ) * k / ∑ i, (n i : ℝ))
              ((n ⟨0, hk⟩ : ℝ) * k / ∑ i, (n i : ℝ)) * Real.sqrt (Δ j) ≤
            max (∑ g ∈ Finset.univ.filter (fun g => w g = some i), A i j g)
              (C' * Xi C ((n ⟨0, hk⟩ : ℝ) * k / ∑ i, (n i : ℝ))
                ((n ⟨0, hk⟩ : ℝ) * k / ∑ i, (n i : ℝ)) * Real.sqrt ((∑ i, (n i : ℝ)) / k)))
    (k : ℕ) (hk : 0 < k) (n : Fin k → ℕ) (hmono : Antitone n) (hpos : ∀ i, 0 < n i)
    (m : ℕ) (A : GroupMatrices n m) (hA : IsUnitEntries A) :
    ∃ σ : Fin m → Fin k, ∀ (i : Fin k) (j : Fin (n i)),
      rowShare A i j - rowGain A σ i j ≤
        (2 * (C' * Xi C ((n ⟨0, hk⟩ : ℝ) * k / ∑ i, (n i : ℝ))
          ((n ⟨0, hk⟩ : ℝ) * k / ∑ i, (n i : ℝ))) + 1) * Real.sqrt ((∑ i, (n i : ℝ)) / k) := by
  set ρ : ℝ := (n ⟨0, hk⟩ : ℝ) * k / ∑ i, (n i : ℝ) with hρ
  set Nn : ℝ := ∑ i, (n i : ℝ) with hNn
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hNpos : 0 < Nn := by
    have : (0:ℝ) < (n ⟨0, hk⟩ : ℝ) := by exact_mod_cast hpos _
    calc (0:ℝ) < (n ⟨0, hk⟩ : ℝ) := this
      _ ≤ Nn := Finset.single_le_sum (f := fun i => (n i : ℝ)) (fun i _ => by positivity)
          (Finset.mem_univ _)
  have hNle : Nn ≤ k * (n ⟨0, hk⟩ : ℝ) := by
    calc Nn ≤ ∑ _i : Fin k, (n ⟨0, hk⟩ : ℝ) := Finset.sum_le_sum (fun i _ => by
          exact_mod_cast hmono (show (⟨0, hk⟩ : Fin k) ≤ i from Fin.mk_le_of_le_val (Nat.zero_le _)))
      _ = k * (n ⟨0, hk⟩ : ℝ) := by simp
  have hρ1 : 1 ≤ ρ := by rw [hρ, le_div_iff₀ hNpos]; linarith
  have hXi0 : 0 ≤ Xi C ρ ρ := by
    unfold Xi
    have : 0 ≤ Real.logb 2 (4 * ρ) := Real.logb_nonneg (by norm_num) (by linarith)
    positivity
  set T := C' * Xi C ρ ρ with hT
  have hT0 : 0 ≤ T := by positivity
  obtain ⟨w, hl, hw⟩ := h9 k hk n hmono hpos m A hA
  choose p Δ hΔb hΔa hΔs hΔg using hw
  let U := {g : Fin m // w g = none}
  let e : U ≃ Fin (Fintype.card U) := Fintype.equivFin U
  let B : GroupMatrices n (Fintype.card U) := fun i ℓ g' => A i (p i ℓ) (e.symm g')
  let Δ' : (i : Fin k) → Fin (n i) → ℝ := fun i ℓ => Δ i (p i ℓ)
  have hBs : ∀ i, IsStructured (B i) (Δ' i) := by
    intro i
    obtain ⟨h1, h2, h3, h4⟩ := hΔs i
    exact ⟨h1, h2, fun ℓ g' => h3 ℓ (e.symm g'), fun ℓ g' => h4 ℓ (e.symm g')⟩
  have hd : (0:ℝ) < Nn / k := by positivity
  have hdle : Nn / k ≤ (n ⟨0, hk⟩ : ℝ) := by rw [div_le_iff₀ hkR]; linarith
  have hratio : ∀ (i : Fin k) (j : Fin (n i)) (i' : Fin k) (j' : Fin (n i')),
      Δ' i j / Δ' i' j' ≤ ρ := by
    intro i j i' j'
    have h1 := (hΔb i j).1
    have h2 := (hΔb i' j').2
    have h0 : (0:ℝ) ≤ (n ⟨0, hk⟩ : ℝ) := by positivity
    calc Δ' i j / Δ' i' j' ≤ (n ⟨0, hk⟩ : ℝ) / (Nn / k) :=
          div_le_div₀ h0 h1 hd h2
      _ = ρ := by rw [hρ]; field_simp
  obtain ⟨σ', hσ'⟩ := h8 k hk n hmono hpos (Fintype.card U) B Δ' hBs ρ (Nn / k) hratio hd hdle
    (fun i j => (hΔb i j).2)
  have hnd : (n ⟨0, hk⟩ : ℝ) / (Nn / k) = ρ := by rw [hρ]; field_simp
  rw [hnd] at hσ'
  let σ : Fin m → Fin k := fun g =>
    if h : w g = none then σ' (e ⟨g, h⟩) else (w g).get (Option.ne_none_iff_isSome.mp h)
  refine ⟨σ, fun i j => ?_⟩
  set ℓ := (p i).symm j with hℓ
  have hpℓ : p i ℓ = j := by simp [hℓ]
  have hBrow : ∀ g', B i ℓ g' = A i j (e.symm g') := by intro g'; simp only [B, hpℓ]
  have hΔ' : Δ' i ℓ = Δ i j := by simp only [Δ', hpℓ]
  -- decomposition of sums
  have hsplit : ∀ f : Fin m → ℝ, ∑ g, f g = ∑ u : U, f u + ∑ u : {g : Fin m // ¬ w g = none}, f u :=
    fun f => (Fintype.sum_subtype_add_sum_subtype (fun g => w g = none) f).symm
  have hUsum : ∀ f : Fin m → ℝ, ∑ u : U, f u = ∑ g' : Fin (Fintype.card U), f (e.symm g') :=
    fun f => (Fintype.sum_equiv e _ _ (fun u => by simp)).trans rfl
  -- the gifted part
  set G := ∑ g ∈ Finset.univ.filter (fun g => w g = some i), A i j g with hG
  have hG0 : 0 ≤ G := Finset.sum_nonneg (fun g _ => (hA i j g).1)
  have hSN : ∑ u : {g : Fin m // ¬ w g = none}, A i j u ≤
      ((Finset.univ.filter (fun g => w g ≠ none)).card : ℝ) := by
    calc ∑ u : {g : Fin m // ¬ w g = none}, A i j u ≤ ∑ _u : {g : Fin m // ¬ w g = none}, (1:ℝ) :=
          Finset.sum_le_sum (fun u _ => (hA i j u).2)
      _ = _ := by simp [Fintype.card_subtype]
  -- gain decomposition
  have hσN : ∀ u : {g : Fin m // ¬ w g = none},
      (if σ u = i then A i j u else 0) = (if w u = some i then A i j u else 0) := by
    intro u
    have hu := u.2
    obtain ⟨i', hi'⟩ := Option.ne_none_iff_exists'.mp hu
    have hs : σ u = i' := by simp [σ, hu, hi']
    rw [hs, hi']
    simp
  have e1 := hsplit (fun g => if σ g = i then A i j g else 0)
  have e2 : ∑ u : {g : Fin m // ¬ w g = none}, (if σ u = i then A i j u else 0) = G := by
    rw [hG, Finset.sum_filter, hsplit (fun g => if w g = some i then A i j g else 0)]
    have h1 : ∑ u : U, (if w u = some i then A i j u else 0) = 0 :=
      Finset.sum_eq_zero (fun u _ => by rw [u.2]; simp)
    rw [h1, zero_add]
    exact Finset.sum_congr rfl (fun u _ => hσN u)
  have e3 : ∑ u : U, (if σ u = i then A i j u else 0) =
      ∑ g' : Fin (Fintype.card U), (if σ' g' = i then B i ℓ g' else 0) := by
    rw [hUsum (fun g => if σ g = i then A i j g else 0)]
    apply Finset.sum_congr rfl
    intro g' _
    have hs : σ (e.symm g') = σ' g' := by
      simp only [σ, (e.symm g').2, dite_true]
      simp
    rw [hs, hBrow]
  have hgain : rowGain A σ i j = G + rowGain B σ' i ℓ := by
    unfold rowGain bundle
    rw [Finset.sum_filter, Finset.sum_filter, e1, e2, e3]
    ring
  have hSA : ∑ g, A i j g = ∑ g' : Fin (Fintype.card U), B i ℓ g' +
      ∑ u : {g : Fin m // ¬ w g = none}, A i j u := by
    rw [hsplit (fun g => A i j g), hUsum (fun g => A i j g)]
    congr 1
    exact Finset.sum_congr rfl (fun g' _ => (hBrow g').symm)
  have hshareA : rowShare A i j = rowShare B i ℓ + (∑ u : {g : Fin m // ¬ w g = none}, A i j u) / k := by
    unfold rowShare; rw [hSA]; ring
  have h8i := hσ' i ℓ
  rw [hΔ'] at h8i
  have h8i' := (abs_le.mp h8i).1
  have h9i := hΔg i j
  have hmax : T * Real.sqrt (Δ i j) - G ≤ T * Real.sqrt (Nn / k) := by
    rcases le_max_iff.mp h9i with h | h
    · have : 0 ≤ T * Real.sqrt (Nn / k) := by positivity
      linarith
    · linarith
  have hcard : (∑ u : {g : Fin m // ¬ w g = none}, A i j u) / k ≤ (T + 1) * Real.sqrt (Nn / k) := by
    rw [div_le_iff₀ hkR]
    have := hSN.trans hl
    rw [← sqrt_mul_div Nn k hNpos.le hkR] 
    have e : (T + 1) * (Real.sqrt (Nn * k) / k) * k = (T + 1) * Real.sqrt (Nn * k) := by
      field_simp
    rw [e]; exact this
  rw [hshareA, hgain]
  nlinarith

theorem seg_sum {M q j : ℕ} (hq : 0 < q) (hj : j * q + q ≤ M) (F : Fin M → ℝ) :
    ∑ g : Fin M, (if (g : ℕ) / q = j then F g else 0) =
      ∑ g' : Fin q, F ⟨j * q + g', by omega⟩ := by
  rw [← Finset.sum_filter]
  symm
  apply Finset.sum_bij (fun (g' : Fin q) _ => (⟨j * q + g', by omega⟩ : Fin M))
  · intro g' _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [show j * q + (g' : ℕ) = (g' : ℕ) + q * j by ring, Nat.add_mul_div_left _ _ hq,
      Nat.div_eq_of_lt g'.isLt, zero_add]
  · intro a _ b _ h
    simp only [Fin.mk.injEq] at h
    exact Fin.ext (by omega)
  · intro g hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
    refine ⟨⟨(g : ℕ) % q, Nat.mod_lt _ hq⟩, Finset.mem_univ _, ?_⟩
    apply Fin.ext
    simp only
    have := Nat.div_add_mod (g : ℕ) q
    rw [hg] at this
    linarith [mul_comm q j]
  · intro _ _; rfl

theorem seg_mod {q j : ℕ} (hq : 0 < q) (g' : ℕ) (hg : g' < q) : (j * q + g') % q = g' := by
  rw [show j * q + g' = g' + q * j by ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hg]

theorem seg_div {q j : ℕ} (hq : 0 < q) (g' : ℕ) (hg : g' < q) : (j * q + g') / q = j := by
  rw [show j * q + g' = g' + q * j by ring, Nat.add_mul_div_left _ _ hq,
      Nat.div_eq_of_lt hg, zero_add]



set_option maxHeartbeats 1600000 in
theorem lb_large
    (h16 : ∀ (r k : ℕ), 1 ≤ r → 2 ≤ k →
      ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
        ∃ B : Matrix (Fin (2 * r)) (Fin m) ℝ, (∀ i g, B i g = 0 ∨ B i g = 1) ∧
          ∀ v : Fin m → ℝ, (∀ g, v g = 0 ∨ v g = 1) →
            ∃ i : Fin (2 * r),
              ∑ g, B i g * v g ≤
                ∑ g, B i g * (1 / (k : ℝ)) - Real.sqrt ((r : ℝ) - 1) / 16 +
                  max 0 (∑ g, v g - (m : ℝ) / k))
    (k : ℕ) (hk : 2 ≤ k) (n : Fin k → ℕ) (hpos : ∀ i, 0 < n i)
    (hbig : (2 ^ 14 : ℝ) ≤ (∑ i, (n i : ℝ)) / k) :
    ENNReal.ofReal (1 / 1024 * Real.sqrt ((∑ i, (n i : ℝ)) / k)) ≤ discOne n := by
  set N : ℕ := ∑ i, n i with hN
  have hNR : (N : ℝ) = ∑ i, (n i : ℝ) := by rw [hN]; push_cast; rfl
  rw [← hNR] at hbig ⊢
  set x : ℝ := (N : ℝ) / k with hx
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : 0 < k := by omega
  have hkpos : (0 : ℝ) < k := by linarith
  have hxN : (N : ℝ) = x * k := by rw [hx]; field_simp
  -- r
  set r : ℕ := N / (4 * k) with hr
  have h4kr : 4 * k * r ≤ N := by rw [hr, mul_comm]; exact Nat.div_mul_le_self N (4 * k)
  have hNlt : N < 4 * k * (r + 1) := Nat.lt_mul_div_succ N (by omega)
  have hr1 : 1 ≤ r := by
    rw [hr, Nat.le_div_iff_mul_le (by omega)]
    have : (4 * k : ℝ) ≤ N := by rw [hxN]; nlinarith
    have h' : ((1 * (4 * k) : ℕ) : ℝ) ≤ N := by push_cast; linarith
    exact_mod_cast h'
  have hrR1 : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  have h4krR : 4 * (k : ℝ) * r ≤ N := by exact_mod_cast h4kr
  have hNltR : (N : ℝ) < 4 * k * (r + 1) := by exact_mod_cast hNlt
  have h2r : 0 < 2 * r := by omega
  -- numerics
  set c : ℝ := 1 / 1024 * Real.sqrt x with hc
  have hc0 : 0 ≤ c := by positivity
  set K : ℝ := Real.sqrt ((r : ℝ) - 1) / 16 - c with hK
  have hnum : 2 * c ≤ K - 1 / 2 := by
    have hy : 128 ≤ Real.sqrt x := by
      rw [show (128 : ℝ) = Real.sqrt (2 ^ 14) by
        rw [show (2 : ℝ) ^ 14 = 128 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt hbig
    have hr8 : x / 9 ≤ (r : ℝ) - 1 := by
      have : x * k < 4 * k * (r + 1) := by rw [← hxN]; exact hNltR
      have hx4 : x < 4 * (r + 1) := by nlinarith
      nlinarith
    have hsq : Real.sqrt x / 3 ≤ Real.sqrt ((r : ℝ) - 1) := by
      have := Real.sqrt_le_sqrt hr8
      rwa [Real.sqrt_div (by linarith) 9, show (9:ℝ) = 3 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)] at this
    rw [hK, hc]; linarith
  have hK2 : 1 / 2 ≤ K := by linarith
  -- goods
  obtain ⟨m₀, hm₀⟩ := h16 r k hr1 hk
  set M : ℕ := N * (m₀ + 1) with hM
  have hN1 : 1 ≤ N := by
    have := Finset.single_le_sum (f := fun i => n i) (fun i _ => Nat.zero_le _)
      (Finset.mem_univ (⟨0, hk0⟩ : Fin k))
    have h0 := hpos ⟨0, hk0⟩
    exact Nat.succ_le_of_lt (lt_of_lt_of_le h0 this)
  have hMpos : 0 < M := by positivity
  let s : Fin k → ℕ := fun i => n i / (2 * r)
  let q : Fin k → ℕ := fun i => M / max 1 (s i)
  have hniN : ∀ i, n i ≤ N := fun i =>
    Finset.single_le_sum (f := fun i => n i) (fun i _ => Nat.zero_le _) (Finset.mem_univ i)
  have hq : ∀ i, m₀ + 1 ≤ q i := by
    intro i
    have h1 : max 1 (s i) ≤ N := max_le hN1 ((Nat.div_le_self _ _).trans (hniN i))
    have : M / N ≤ M / max 1 (s i) := Nat.div_le_div_left h1 (by positivity)
    have e : M / N = m₀ + 1 := by rw [hM]; exact Nat.mul_div_cancel_left _ (by omega)
    simp only [q]; omega
  have hqpos : ∀ i, 0 < q i := fun i => by have := hq i; omega
  choose B hB01 hBp using fun i => hm₀ (q i) (by have := hq i; omega)
  let A : GroupMatrices n M := fun i a g =>
    if n i < 2 * r then 1 else
      if (a : ℕ) / (2 * r) < s i ∧ (g : ℕ) / q i = (a : ℕ) / (2 * r) then
        B i ⟨(a : ℕ) % (2 * r), Nat.mod_lt _ h2r⟩ ⟨(g : ℕ) % q i, Nat.mod_lt _ (hqpos i)⟩
      else 0
  have hA : IsUnitEntries A := by
    intro i a g
    simp only [A]
    split_ifs
    · norm_num
    · rcases hB01 i ⟨(a : ℕ) % (2 * r), Nat.mod_lt _ h2r⟩ ⟨(g : ℕ) % q i, Nat.mod_lt _ (hqpos i)⟩
        with h | h <;> rw [h] <;> norm_num
    · norm_num
  have key : ∀ σ : Fin M → Fin k, ∃ (i : Fin k) (j : Fin (n i)),
      c ≤ rowShare A i j - rowGain A σ i j := by
    intro σ
    by_contra hcon
    push Not at hcon
    let cnt : Fin k → ℝ := fun i => ∑ g : Fin M, if σ g = i then (1:ℝ) else 0
    have hsumcnt : ∑ i, cnt i = M := by
      simp only [cnt]
      rw [Finset.sum_comm]
      simp
    have hgain_eq : ∀ i (j : Fin (n i)),
        rowGain A σ i j = ∑ g : Fin M, if σ g = i then A i j g else 0 := by
      intro i j; unfold rowGain bundle; rw [Finset.sum_filter]
    have hlb : ∀ i, (if 2 * r ≤ n i then (s i : ℝ) * (K - 1 / 2) else -c) < cnt i - M / k := by
      intro i
      by_cases hl : 2 * r ≤ n i
      · rw [if_pos hl]
        have hs1 : 1 ≤ s i := by
          show 1 ≤ n i / (2 * r)
          rw [Nat.le_div_iff_mul_le h2r]; omega
        have hmax : max 1 (s i) = s i := max_eq_right hs1
        have hqdef : q i = M / s i := by show M / max 1 (s i) = M / s i; rw [hmax]
        have hsq : s i * q i ≤ M := by rw [hqdef]; exact Nat.mul_div_le M (s i)
        have hMlt : M < s i * (q i + 1) := by rw [hqdef]; exact Nat.lt_mul_div_succ M (by omega)
        let cntj : ℕ → ℝ := fun j => ∑ g : Fin M,
          if (g : ℕ) / q i = j then (if σ g = i then (1:ℝ) else 0) else 0
        have hpig : ∑ j ∈ Finset.range (s i), cntj j ≤ cnt i := by
          simp only [cntj, cnt]
          rw [Finset.sum_comm]
          apply Finset.sum_le_sum
          intro g _
          rw [Finset.sum_ite_eq]
          split_ifs <;> norm_num
        obtain ⟨j0, hj0mem, hj0⟩ := Finset.exists_le_of_sum_le (s := Finset.range (s i))
            (f := fun j => (s i : ℝ) * cntj j) (g := fun _ => cnt i)
            (by simp only [Finset.nonempty_range_iff]; omega) (by
              rw [← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
              exact mul_le_mul_of_nonneg_left hpig (by positivity))
        have hj0s : j0 < s i := Finset.mem_range.mp hj0mem
        have hjM : j0 * q i + q i ≤ M := by
          have : (j0 + 1) * q i ≤ s i * q i := Nat.mul_le_mul_right _ (by omega)
          rw [add_mul, one_mul] at this; omega
        let v : Fin (q i) → ℝ := fun g' => if σ ⟨j0 * q i + g', by omega⟩ = i then 1 else 0
        have hv01 : ∀ g, v g = 0 ∨ v g = 1 := fun g => by simp only [v]; split_ifs <;> simp
        obtain ⟨t, ht⟩ := hBp i v hv01
        have ha : j0 * (2 * r) + (t : ℕ) < n i := by
          have h1 : (j0 + 1) * (2 * r) ≤ s i * (2 * r) := Nat.mul_le_mul_right _ (by omega)
          have h2 : s i * (2 * r) ≤ n i := Nat.div_mul_le_self (n i) (2 * r)
          have := t.isLt
          rw [add_mul, one_mul] at h1; omega
        let a : Fin (n i) := ⟨j0 * (2 * r) + t, ha⟩
        have hadiv : (a : ℕ) / (2 * r) = j0 := seg_div h2r _ t.isLt
        have hamod : (a : ℕ) % (2 * r) = t := seg_mod h2r _ t.isLt
        let Bt : ℕ → ℝ := fun y => if h : y < q i then B i t ⟨y, h⟩ else 0
        have hArow : ∀ g : Fin M, A i a g =
            if (g : ℕ) / q i = j0 then Bt ((g : ℕ) % q i) else 0 := by
          intro g
          simp only [A]
          rw [if_neg (by omega)]
          have ht' : (⟨(a : ℕ) % (2 * r), Nat.mod_lt _ h2r⟩ : Fin (2 * r)) = t := Fin.ext hamod
          by_cases hg : (g : ℕ) / q i = j0
          · rw [if_pos ⟨by rw [hadiv]; exact hj0s, by rw [hadiv]; exact hg⟩, if_pos hg, ht']
            simp only [Bt, dif_pos (Nat.mod_lt _ (hqpos i))]
          · rw [if_neg (by rw [hadiv]; tauto), if_neg hg]
        have hBt : ∀ g' : Fin (q i), Bt ((j0 * q i + (g' : ℕ)) % q i) = B i t g' := by
          intro g'
          rw [seg_mod (hqpos i) _ g'.isLt]
          simp only [Bt, dif_pos g'.isLt]
        have hgainv : rowGain A σ i a = ∑ g' : Fin (q i), B i t g' * v g' := by
          rw [hgain_eq]
          have : ∀ g : Fin M, (if σ g = i then A i a g else 0) =
              if (g : ℕ) / q i = j0 then (if σ g = i then Bt ((g : ℕ) % q i) else 0) else 0 := by
            intro g; rw [hArow]; split_ifs <;> rfl
          rw [Finset.sum_congr rfl (fun g _ => this g), seg_sum (hqpos i) hjM]
          apply Finset.sum_congr rfl
          intro g' _
          simp only [v, Fin.val_mk, hBt]
          split_ifs <;> simp
        have hsharev : rowShare A i a = ∑ g' : Fin (q i), B i t g' * (1 / (k : ℝ)) := by
          unfold rowShare
          rw [Finset.sum_congr rfl (fun g _ => hArow g), seg_sum (hqpos i) hjM, Finset.sum_div]
          apply Finset.sum_congr rfl
          intro g' _
          simp only [Fin.val_mk, hBt]
          ring
        have hsumv : ∑ g', v g' = cntj j0 := by
          simp only [cntj]; rw [seg_sum (hqpos i) hjM]
        have h := hcon i a
        rw [hsharev, hgainv] at h
        rw [hsumv] at ht
        have hmx : K < max 0 (cntj j0 - (q i : ℝ) / k) := by rw [hK]; linarith
        have hK0 : 0 < K := by linarith
        have hmx2 : K < cntj j0 - (q i : ℝ) / k := by
          rcases le_or_gt (cntj j0 - (q i : ℝ) / k) 0 with h' | h'
          · rw [max_eq_left h'] at hmx; linarith
          · rwa [max_eq_right h'.le] at hmx
        have hsR : (1:ℝ) ≤ s i := by exact_mod_cast hs1
        have hMltR : (M:ℝ) < s i * (q i + 1) := by exact_mod_cast hMlt
        have e1 : (s i : ℝ) * K < cnt i - (s i : ℝ) * q i / k := by
          have := mul_lt_mul_of_pos_left hmx2 (by linarith : (0:ℝ) < s i)
          have e : (s i : ℝ) * (cntj j0 - q i / k) = s i * cntj j0 - s i * q i / k := by ring
          have hj0' : (s i : ℝ) * cntj j0 ≤ cnt i := hj0
          linarith
        have e2 : (M:ℝ) / k - (s i : ℝ) / k < (s i : ℝ) * q i / k := by
          rw [← sub_div, div_lt_div_iff_of_pos_right hkpos]; linarith
        have e3 : (s i : ℝ) / k ≤ (s i : ℝ) / 2 :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) hkR
        nlinarith
      · rw [if_neg hl]
        have hsm : n i < 2 * r := by omega
        have h := hcon i ⟨0, hpos i⟩
        have hAone : ∀ g, A i ⟨0, hpos i⟩ g = 1 := fun g => by simp only [A]; rw [if_pos hsm]
        have hsh : rowShare A i ⟨0, hpos i⟩ = M / k := by
          unfold rowShare; simp [hAone]
        have hga : rowGain A σ i ⟨0, hpos i⟩ = cnt i := by
          rw [hgain_eq]; simp only [hAone, cnt]
        rw [hsh, hga] at h; linarith
    have hsumd : ∑ i, (cnt i - M / k) = 0 := by
      rw [Finset.sum_sub_distrib, hsumcnt, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      field_simp; ring
    have hlt := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk0⟩⟩)
      (fun i (_ : i ∈ Finset.univ) => hlb i)
    rw [hsumd] at hlt
    let T : Fin k → ℝ := fun i => if 2 * r ≤ n i then (s i : ℝ) else 0
    let U : Fin k → ℝ := fun i => if 2 * r ≤ n i then 0 else 2 * (r : ℝ)
    have hS : ∀ i, (n i : ℝ) ≤ 4 * (r : ℝ) * T i + U i := by
      intro i
      simp only [T, U]
      split_ifs with hl
      · have h1 : n i < 2 * r * (s i + 1) := Nat.lt_mul_div_succ (n i) h2r
        have hs1 : 1 ≤ s i := by
          show 1 ≤ n i / (2 * r)
          rw [Nat.le_div_iff_mul_le h2r]; omega
        have : n i ≤ 4 * r * s i := by nlinarith
        have : (n i : ℝ) ≤ 4 * r * s i := by exact_mod_cast this
        linarith
      · have : n i < 2 * r := by omega
        have : (n i : ℝ) ≤ 2 * r := by exact_mod_cast this.le
        linarith
    have hU : ∀ i, U i ≤ 2 * (r : ℝ) := fun i => by
      simp only [U]; split_ifs <;> linarith
    have hSsum : (k:ℝ) / 2 ≤ ∑ i, T i := by
      have h1 : ∑ i, (n i : ℝ) ≤ ∑ i, (4 * (r : ℝ) * T i + U i) :=
        Finset.sum_le_sum (fun i _ => hS i)
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← hNR] at h1
      have h2 : ∑ i, U i ≤ ∑ _i : Fin k, (2 * (r : ℝ)) := Finset.sum_le_sum (fun i _ => hU i)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
      have h3 : 4 * (r : ℝ) * ((k : ℝ) / 2) ≤ 4 * (r : ℝ) * ∑ i, T i := by nlinarith
      exact le_of_mul_le_mul_left h3 (by positivity)
    have hlb2 : ∀ i, (K - 1 / 2) * T i - c ≤
        (if 2 * r ≤ n i then (s i : ℝ) * (K - 1 / 2) else -c) := by
      intro i; simp only [T]; split_ifs
      · nlinarith
      · linarith
    have h3 : ∑ i, ((K - 1 / 2) * T i - c) ≤
        ∑ i, (if 2 * r ≤ n i then (s i : ℝ) * (K - 1 / 2) else -c) :=
      Finset.sum_le_sum (fun i _ => hlb2 i)
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at h3
    have h4 : (K - 1 / 2) * ((k:ℝ) / 2) ≤ (K - 1 / 2) * ∑ i, T i :=
      mul_le_mul_of_nonneg_left hSsum (by linarith)
    have h5 : 0 ≤ ((k:ℝ) / 2) * (K - 1 / 2 - 2 * c) :=
      mul_nonneg (by positivity) (by linarith)
    have h6 : (K - 1 / 2) * ((k:ℝ) / 2) - (k : ℝ) * c = ((k:ℝ) / 2) * (K - 1 / 2 - 2 * c) := by ring
    linarith
  have hinst : ENNReal.ofReal c ≤ instanceDisc A := by
    unfold instanceDisc
    refine le_iInf (fun σ => ?_)
    obtain ⟨i, j, h⟩ := key σ
    calc ENNReal.ofReal c ≤ ENNReal.ofReal (rowShare A i j - rowGain A σ i j) :=
          ENNReal.ofReal_le_ofReal h
      _ ≤ shortfall A σ := by
          unfold shortfall
          exact le_iSup₂ (f := fun (i : Fin k) (j : Fin (n i)) =>
            ENNReal.ofReal (rowShare A i j - rowGain A σ i j)) i j
  calc ENNReal.ofReal c ≤ instanceDisc A := hinst
    _ ≤ discOne n := by
      unfold discOne
      exact le_iSup_of_le M (le_iSup_of_le hMpos (le_iSup_of_le A (le_iSup_of_le hA le_rfl)))


end T4aux

open T4aux in
theorem solution :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      ∀ (k : ℕ) (hk : 2 ≤ k) (n : Fin k → ℕ), Antitone n → (∀ i, 0 < n i) →
        ENNReal.ofReal (a * Real.sqrt ((∑ i, (n i : ℝ)) / k)) ≤ discOne n ∧
        discOne n ≤ ENNReal.ofReal (b * Real.sqrt ((∑ i, (n i : ℝ)) / k *
          (Real.log ((n ⟨0, by omega⟩ : ℝ) * k / ∑ i, (n i : ℝ)) ^ 3 + 1))) := by
  obtain ⟨C, hC, hTD⟩ := theorem_6
  obtain ⟨C', hC', h8⟩ := theorem_8 C hTD
  refine ⟨1 / 1024, 14 * C' * C + 1, by norm_num, by positivity, ?_⟩
  intro k hk n hmono hpos
  have hk0 : 0 < k := by omega
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hn0le : ∀ i, (n i : ℝ) ≤ n ⟨0, hk0⟩ := fun i => by
    exact_mod_cast hmono (show (⟨0, hk0⟩ : Fin k) ≤ i from Fin.le_def.mpr (Nat.zero_le _))
  have hn0pos : (0 : ℝ) < n ⟨0, hk0⟩ := by exact_mod_cast hpos _
  have hNpos : 0 < ∑ i, (n i : ℝ) := by
    have h := Finset.single_le_sum (f := fun i => (n i : ℝ)) (fun i _ => by positivity)
      (Finset.mem_univ (⟨0, hk0⟩ : Fin k))
    linarith
  constructor
  · by_cases hx : (2 ^ 14 : ℝ) ≤ (∑ i, (n i : ℝ)) / k
    · exact lb_large (fun r k hr hk => lemma_16 r k hr hk) k hk n hpos hx
    · push Not at hx
      have hsx : Real.sqrt ((∑ i, (n i : ℝ)) / k) ≤ 128 := by
        rw [show (128 : ℝ) = Real.sqrt (2 ^ 14) by
          rw [show (2 : ℝ) ^ 14 = 128 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt hx.le
      refine le_trans (ENNReal.ofReal_le_ofReal ?_) (lemma_14 k hk n hmono hpos)
      have : (1 : ℝ) / 2 ≤ ((k : ℝ) - 1) / k := by
        rw [le_div_iff₀ (by linarith)]; linarith
      linarith
  · show discOne n ≤ ENNReal.ofReal ((14 * C' * C + 1) * Real.sqrt ((∑ i, (n i : ℝ)) / k *
          (Real.log ((n ⟨0, hk0⟩ : ℝ) * k / ∑ i, (n i : ℝ)) ^ 3 + 1)))
    have hρ1 : 1 ≤ (n ⟨0, hk0⟩ : ℝ) * k / ∑ i, (n i : ℝ) := by
      rw [le_div_iff₀ hNpos, one_mul]
      have h := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hn0le i)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
      linarith
    have hlb := logb_bound _ hρ1
    have ht0 : 0 ≤ Real.log ((n ⟨0, hk0⟩ : ℝ) * k / ∑ i, (n i : ℝ)) := Real.log_nonneg hρ1
    have hQ1 : 1 ≤ Real.sqrt (Real.log ((n ⟨0, hk0⟩ : ℝ) * k / ∑ i, (n i : ℝ)) ^ 3 + 1) := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_le_sqrt (by nlinarith [pow_nonneg ht0 3])
    have hXi : Xi C ((n ⟨0, hk0⟩ : ℝ) * k / ∑ i, (n i : ℝ))
        ((n ⟨0, hk0⟩ : ℝ) * k / ∑ i, (n i : ℝ)) ≤
        C * (7 * Real.sqrt (Real.log ((n ⟨0, hk0⟩ : ℝ) * k / ∑ i, (n i : ℝ)) ^ 3 + 1)) := by
      unfold Xi
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hlb hC.le
    have hcoef : 2 * (C' * Xi C ((n ⟨0, hk0⟩ : ℝ) * k / ∑ i, (n i : ℝ))
        ((n ⟨0, hk0⟩ : ℝ) * k / ∑ i, (n i : ℝ))) + 1 ≤
        (14 * C' * C + 1) * Real.sqrt (Real.log ((n ⟨0, hk0⟩ : ℝ) * k / ∑ i, (n i : ℝ)) ^ 3 + 1) := by
      have := mul_le_mul_of_nonneg_left hXi (by linarith : (0 : ℝ) ≤ 2 * C')
      nlinarith
    unfold discOne
    refine iSup_le fun m => iSup_le fun _ => iSup_le fun A => iSup_le fun hA => ?_
    obtain ⟨σ, hσ⟩ := ub_inst C C' hC hC' h8 (theorem_9 C C' hC hC') k hk0 n hmono hpos m A hA
    unfold instanceDisc
    refine le_trans (iInf_le _ σ) ?_
    unfold shortfall
    refine iSup₂_le fun i j => ENNReal.ofReal_le_ofReal ?_
    refine le_trans (hσ i j) ?_
    rw [Real.sqrt_mul (by positivity)]
    have hs0 : 0 ≤ Real.sqrt ((∑ i, (n i : ℝ)) / k) := Real.sqrt_nonneg _
    nlinarith [mul_le_mul_of_nonneg_right hcoef hs0]
