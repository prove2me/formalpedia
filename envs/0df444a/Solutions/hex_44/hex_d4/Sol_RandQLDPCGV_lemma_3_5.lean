-- Prove2me | solution 1 for RandQLDPCGV.lemma_3_5
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T23:39:12.512285+00:00
-- url     : https://prove2.me/submissions/d77e9754-7ebf-40e8-9d55-40b05df85639

import Mathlib
import Definitions.hex_80.hex_5d.Def_RandQLDPCGV_Concat
import Theorems.hex_aa.hex_9b.Thm_RandQLDPCGV_proposition_3_2
import Theorems.hex_6a.hex_23.Thm_RandQLDPCGV_lemma_3_3

open RandQLDPCGV
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
set_option linter.style.longLine false
set_option linter.style.haveILetI false
namespace P32

variable {p : ℕ}

lemma symp_apply {ι : Type*} [Fintype ι] (v w : QV p ι) :
    symp v w = ∑ i, ((v i).1 * (w i).2 - (v i).2 * (w i).1) := rfl

lemma symp_antisymm {ι : Type*} [Fintype ι] (v w : QV p ι) : symp v w = - symp w v := by
  rw [symp_apply, symp_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma symp_self {ι : Type*} [Fintype ι] (v : QV p ι) : symp v v = 0 := by
  rw [symp_apply]
  exact Finset.sum_eq_zero fun _ _ => by ring

lemma symp_single {ι : Type*} [Fintype ι] [DecidableEq ι] (v : QV p ι) (i : ι)
    (x : ZMod p × ZMod p) : symp v (Pi.single i x) = (v i).1 * x.2 - (v i).2 * x.1 := by
  rw [symp_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_apply, hj]
  · intro h
    exact absurd (Finset.mem_univ i) h

lemma symp_left {ι : Type*} [Fintype ι] (v : QV p ι) (hv : ∀ w, symp v w = 0) : v = 0 := by
  classical
  funext i
  have h1 := hv (Pi.single i (0, 1))
  have h2 := hv (Pi.single i (1, 0))
  rw [symp_single] at h1 h2
  simp only [mul_one, mul_zero, sub_zero, zero_sub, neg_eq_zero] at h1 h2
  ext
  · simpa using h1
  · simpa using h2

lemma symp_right {ι : Type*} [Fintype ι] (w : QV p ι) (hw : ∀ v, symp v w = 0) : w = 0 := by
  apply symp_left w
  intro v
  rw [symp_antisymm, hw v, neg_zero]

lemma mem_sympPerp {ι : Type*} [Fintype ι] (L : Submodule (ZMod p) (QV p ι)) (v : QV p ι) :
    v ∈ sympPerp L ↔ ∀ u ∈ L, symp u v = 0 := Iff.rfl

lemma symp_blocks {κ ν : Type*} [Fintype κ] [Fintype ν] (w z : QV p (κ × ν)) :
    symp w z = ∑ i, symp (block w i) (block z i) := by
  rw [symp_apply, Fintype.sum_prod_type]
  rfl

lemma block_Phi {κ μ ν : Type*} [Fintype κ] [Fintype μ] [Fintype ν]
    (φ : κ → (QV p μ →ₗ[ZMod p] QV p ν)) (u : QV p (κ × μ)) (i : κ) :
    block (PhiMap φ u) i = φ i (block u i) := by
  funext t
  simp [PhiMap, block, blockMap]
  rfl

lemma symplectic_injective {μ : Type*} [Fintype μ] (φ : QV p μ →ₗ[ZMod p] QV p μ)
    (hφ : IsSymplectic φ) : Function.Injective φ := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro y hy
  rw [LinearMap.mem_ker] at hy
  apply symp_right y
  intro u
  rw [← hφ u y, hy, map_zero]

lemma symplectic_comp {μ : Type*} [Fintype μ] (φ ψ : QV p μ →ₗ[ZMod p] QV p μ)
    (hφ : IsSymplectic φ) (hψ : IsSymplectic ψ) : IsSymplectic (ψ ∘ₗ φ) := by
  intro u v
  simp only [LinearMap.comp_apply]
  rw [hψ, hφ]

/-- The symplectic transvection `x ↦ x + c ⟨w, x⟩ w`. -/
noncomputable def tv {μ : Type*} [Fintype μ] (w : QV p μ) (c : ZMod p) :
    QV p μ →ₗ[ZMod p] QV p μ :=
  LinearMap.id + (c • (symp w : QV p μ →ₗ[ZMod p] ZMod p)).smulRight w

lemma tv_apply {μ : Type*} [Fintype μ] (w : QV p μ) (c : ZMod p) (x : QV p μ) :
    tv w c x = x + (c * symp w x) • w := by
  simp [tv, LinearMap.smulRight_apply]

lemma tv_symplectic {μ : Type*} [Fintype μ] (w : QV p μ) (c : ZMod p) : IsSymplectic (tv w c) := by
  intro x y
  rw [tv_apply, tv_apply]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [symp_self w, symp_antisymm x w]
  ring

/-- The symplectic group acts transitively on nonzero vectors. -/
lemma exists_symplectic {μ : Type*} [Fintype μ] [Fact p.Prime] (u v : QV p μ) (hu : u ≠ 0)
    (hv : v ≠ 0) : ∃ ψ : QV p μ →ₗ[ZMod p] QV p μ, IsSymplectic ψ ∧ ψ u = v := by
  -- one transvection when `⟨u, v⟩ ≠ 0`
  have one : ∀ a b : QV p μ, symp a b ≠ 0 →
      ∃ ψ : QV p μ →ₗ[ZMod p] QV p μ, IsSymplectic ψ ∧ ψ a = b := by
    intro a b hab
    refine ⟨tv (b - a) (-(symp a b)⁻¹), tv_symplectic _ _, ?_⟩
    rw [tv_apply]
    have e1 : symp (b - a) a = - symp a b := by
      rw [map_sub, LinearMap.sub_apply, symp_self, sub_zero, symp_antisymm]
    rw [e1]
    have e2 : -(symp a b)⁻¹ * -symp a b = 1 := by
      rw [neg_mul_neg, inv_mul_cancel₀ hab]
    rw [e2, one_smul]
    abel
  by_cases huv : symp u v = 0
  · -- go through an intermediate vector
    obtain ⟨x1, hx1⟩ : ∃ x, symp u x ≠ 0 := by
      by_contra h
      push Not at h
      exact hu (symp_left u h)
    obtain ⟨x2, hx2⟩ : ∃ x, symp v x ≠ 0 := by
      by_contra h
      push Not at h
      exact hv (symp_left v h)
    obtain ⟨x, hux, hvx⟩ : ∃ x, symp u x ≠ 0 ∧ symp v x ≠ 0 := by
      by_cases h1 : symp v x1 = 0
      · by_cases h2 : symp u x2 = 0
        · refine ⟨x1 + x2, ?_, ?_⟩
          · rw [map_add, h2, add_zero]
            exact hx1
          · rw [map_add, h1, zero_add]
            exact hx2
        · exact ⟨x2, h2, hx2⟩
      · exact ⟨x1, hx1, h1⟩
    obtain ⟨ψ1, hψ1, h1⟩ := one u x hux
    have hxv : symp x v ≠ 0 := by
      rw [symp_antisymm]
      exact neg_ne_zero.mpr hvx
    obtain ⟨ψ2, hψ2, h2⟩ := one x v hxv
    refine ⟨ψ2 ∘ₗ ψ1, symplectic_comp ψ1 ψ2 hψ1 hψ2, ?_⟩
    simp [h1, h2]
  · exact one u v huv

end P32

namespace L43

/-- The weight generating function of a product alphabet. -/
lemma sum_pow_wt {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι] [DecidableEq ι] (lam : ℝ) :
    ∑ e : QV p ι, lam ^ (wt e) = (1 + ((p : ℝ) ^ 2 - 1) * lam) ^ Fintype.card ι := by
  classical
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hwt : ∀ e : QV p ι, lam ^ (wt e) = ∏ i, (if e i ≠ 0 then lam else 1) := by
    intro e
    unfold wt
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  simp_rw [hwt]
  rw [← Fintype.prod_sum (fun _ (a : ZMod p × ZMod p) => if a ≠ 0 then lam else 1)]
  rw [Finset.prod_const, Finset.card_univ]
  congr 1
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const]
  have hc : (Finset.univ.filter fun a : ZMod p × ZMod p => ¬ a ≠ 0) = {0} := by
    ext a
    simp
  rw [hc, Finset.card_singleton]
  have hc2 : (Finset.univ.filter fun a : ZMod p × ZMod p => a ≠ 0).card = p ^ 2 - 1 := by
    rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ]
    simp [Fintype.card_prod, ZMod.card]
    ring
  rw [hc2, nsmul_eq_mul, one_smul]
  have hp1 : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  push_cast [Nat.cast_sub hp1]
  ring

/-- The volume bound for Hamming balls over the alphabet `F_p²`. -/
lemma card_wt_le {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι] [DecidableEq ι] (hh : ℕ) :
    ((Finset.univ.filter fun e : QV p ι => wt e ≤ hh).card : ℝ) ≤
      ((p : ℝ) ^ 2) ^ ((Fintype.card ι : ℝ) * Htilde (p ^ 2) ((hh : ℝ) / (Fintype.card ι : ℝ))) := by
  classical
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  set N := Fintype.card ι with hN
  set q : ℝ := (p : ℝ) ^ 2 with hq
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hq1 : (1 : ℝ) < q := by rw [hq]; nlinarith
  have hq0 : (0 : ℝ) < q := by linarith
  have hlq : 0 < Real.log q := Real.log_pos hq1
  -- the total count
  have htot : ((Finset.univ.filter fun e : QV p ι => wt e ≤ hh).card : ℝ) ≤ q ^ (N : ℝ) := by
    have h1 : (Finset.univ.filter fun e : QV p ι => wt e ≤ hh).card ≤ Fintype.card (QV p ι) :=
      Finset.card_le_univ _
    have h2 : (Fintype.card (QV p ι) : ℝ) = q ^ (N : ℝ) := by
      rw [Real.rpow_natCast, hq, hN]
      simp [QV, Fintype.card_fun, Fintype.card_prod, ZMod.card]
      ring
    rw [← h2]
    exact_mod_cast h1
  unfold Htilde
  split_ifs with ht
  · -- the entropy branch
    set t : ℝ := (hh : ℝ) / N with htdef
    rcases Nat.eq_zero_or_pos N with hN0 | hNpos
    · -- no coordinates: the only vector is `0`
      have hcard : (Finset.univ.filter fun e : QV p ι => wt e ≤ hh).card ≤ 1 := by
        have h1 : (Finset.univ.filter fun e : QV p ι => wt e ≤ hh).card ≤ Fintype.card (QV p ι) :=
          Finset.card_le_univ _
        have h2 : Fintype.card (QV p ι) = 1 := by
          simp [QV, Fintype.card_fun, ← hN, hN0]
        omega
      have : (1 : ℝ) ≤ q ^ ((N : ℝ) * BeatingGV42.Hq (p ^ 2) t) := by
        rw [hN0]
        simp
      calc ((Finset.univ.filter fun e : QV p ι => wt e ≤ hh).card : ℝ) ≤ 1 := by exact_mod_cast hcard
        _ ≤ _ := this
    have hNR : (0 : ℝ) < N := by exact_mod_cast hNpos
    rcases Nat.eq_zero_or_pos hh with hh0 | hhpos
    · -- radius zero: only the zero vector
      have hcard : (Finset.univ.filter fun e : QV p ι => wt e ≤ hh).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro a ha b hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hh0, nonpos_iff_eq_zero] at ha hb
        have hza : a = 0 := by
          unfold wt at ha
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at ha
          funext i
          simpa using ha (Finset.mem_univ i)
        have hzb : b = 0 := by
          unfold wt at hb
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hb
          funext i
          simpa using hb (Finset.mem_univ i)
        rw [hza, hzb]
      have ht0 : t = 0 := by rw [htdef, hh0]; simp
      have : (1 : ℝ) ≤ q ^ ((N : ℝ) * BeatingGV42.Hq (p ^ 2) t) := by
        rw [ht0]
        simp [BeatingGV42.Hq, Real.qaryEntropy]
      calc ((Finset.univ.filter fun e : QV p ι => wt e ≤ hh).card : ℝ) ≤ 1 := by exact_mod_cast hcard
        _ ≤ _ := this
    -- `0 < t ≤ 1 − 1/q`
    have hhR : (0 : ℝ) < hh := by exact_mod_cast hhpos
    have ht0 : 0 < t := by rw [htdef]; positivity
    have ht' : t ≤ 1 - 1 / q := by
      have : ((p ^ 2 : ℕ) : ℝ) = q := by rw [hq]; push_cast; ring
      rw [this] at ht
      exact ht
    have ht1 : t < 1 := by
      have : 0 < 1 / q := by positivity
      linarith
    have h1t : 0 < 1 - t := by linarith
    set lam : ℝ := t / ((q - 1) * (1 - t)) with hlam
    have hlam0 : 0 < lam := by
      rw [hlam]
      apply div_pos ht0
      apply mul_pos (by linarith) h1t
    -- Markov-type bound
    have hgen := sum_pow_wt (p := p) (ι := ι) lam
    have hmark : ((Finset.univ.filter fun e : QV p ι => wt e ≤ hh).card : ℝ) * lam ^ hh ≤
        (1 + (q - 1) * lam) ^ N := by
      have hlam1 : lam ≤ 1 := by
        rw [hlam, div_le_one (mul_pos (by linarith) h1t)]
        -- t ≤ (q - 1)(1 - t) ⟺ t q ≤ q - 1 ⟺ t ≤ 1 - 1/q
        have : t * q ≤ q - 1 := by
          have := mul_le_mul_of_nonneg_right ht' hq0.le
          rw [sub_mul, one_div, inv_mul_cancel₀ hq0.ne'] at this
          linarith
        nlinarith
      rw [← hgen]
      calc ((Finset.univ.filter fun e : QV p ι => wt e ≤ hh).card : ℝ) * lam ^ hh
          = ∑ _e ∈ Finset.univ.filter (fun e : QV p ι => wt e ≤ hh), lam ^ hh := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ e ∈ Finset.univ.filter (fun e : QV p ι => wt e ≤ hh), lam ^ (wt e) := by
            apply Finset.sum_le_sum
            intro e he
            rw [Finset.mem_filter] at he
            exact pow_le_pow_of_le_one hlam0.le hlam1 he.2
        _ ≤ ∑ e : QV p ι, lam ^ (wt e) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun e _ _ => pow_nonneg hlam0.le _)
    have h1lam : 1 + (q - 1) * lam = 1 / (1 - t) := by
      have hq1' : q - 1 ≠ 0 := by linarith
      have h1t' : 1 - t ≠ 0 := h1t.ne'
      rw [hlam]
      field_simp
      ring
    -- the entropy identity
    have hH : q ^ ((N : ℝ) * BeatingGV42.Hq (p ^ 2) t) = (1 / (1 - t)) ^ N / lam ^ hh := by
      have hqE : BeatingGV42.Hq (p ^ 2) t * Real.log q = Real.qaryEntropy (p ^ 2) t := by
        unfold BeatingGV42.Hq
        have : Real.log ((p ^ 2 : ℕ) : ℝ) = Real.log q := by rw [hq]; push_cast; ring_nf
        rw [this]
        field_simp
      rw [Real.rpow_def_of_pos hq0]
      have hhN : (hh : ℝ) = t * N := by rw [htdef]; field_simp
      have hcast : (((p ^ 2 : ℕ) : ℤ) - 1 : ℤ) = ((p ^ 2 - 1 : ℕ) : ℤ) := by
        have hp1' : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
        push_cast [Nat.cast_sub hp1']
        ring
      have hqE2 : Real.qaryEntropy (p ^ 2) t =
          t * Real.log (q - 1) - t * Real.log t - (1 - t) * Real.log (1 - t) := by
        unfold Real.qaryEntropy Real.binEntropy
        have e1 : (((p ^ 2 : ℕ) : ℤ) - 1 : ℤ) = ((p ^ 2 - 1 : ℕ) : ℤ) := hcast
        have e2 : ((((p ^ 2 : ℕ) : ℤ) - 1 : ℤ) : ℝ) = q - 1 := by
          rw [hq]
          push_cast
          ring
        rw [e2, Real.log_inv, Real.log_inv]
        ring
      have hlog : Real.log ((1 / (1 - t)) ^ N / lam ^ hh) =
          N * (t * Real.log (q - 1) - t * Real.log t - (1 - t) * Real.log (1 - t)) := by
        rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow, one_div,
          Real.log_inv, hlam, Real.log_div ht0.ne' (by positivity),
          Real.log_mul (by linarith) h1t.ne', hhN]
        ring
      rw [← Real.exp_log (show 0 < (1 / (1 - t)) ^ N / lam ^ hh by positivity), hlog]
      congr 1
      rw [← hqE2, ← hqE]
      ring
    rw [hH, le_div_iff₀ (by positivity), ← h1lam]
    exact hmark
  · -- the trivial branch
    rw [mul_one]
    exact htot

end L43

namespace T45

open Real

lemma qE_eq (q : ℕ) (x : ℝ) :
    qaryEntropy q x = x * log ((q : ℝ) - 1) - x * log x - (1 - x) * log (1 - x) := by
  unfold qaryEntropy binEntropy
  have : (((q : ℤ) - 1 : ℤ) : ℝ) = (q : ℝ) - 1 := by push_cast; ring
  rw [this, log_inv, log_inv]
  ring

lemma qE_tangent (q : ℕ) (δ x : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    qaryEntropy q x ≤ qaryEntropy q δ + (log ((q : ℝ) - 1) - log δ + log (1 - δ)) * (x - δ) := by
  rw [qE_eq, qE_eq]
  have hA : x * (log δ - log x) ≤ δ - x := by
    rcases eq_or_lt_of_le hx0 with hx | hx
    · rw [← hx]
      simp
      linarith
    · have h1 := log_le_sub_one_of_pos (show 0 < δ / x by positivity)
      rw [log_div hδ0.ne' hx.ne'] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 hx.le
      have e : x * (δ / x - 1) = δ - x := by field_simp
      linarith
  have hB : (1 - x) * (log (1 - δ) - log (1 - x)) ≤ x - δ := by
    have h1x : 0 < 1 - x := by linarith
    have h1d : 0 < 1 - δ := by linarith
    have h1 := log_le_sub_one_of_pos (show 0 < (1 - δ) / (1 - x) by positivity)
    rw [log_div h1d.ne' h1x.ne'] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 h1x.le
    have e : (1 - x) * ((1 - δ) / (1 - x) - 1) = x - δ := by field_simp; ring
    linarith
  nlinarith [hA, hB]

lemma qE_top (q : ℕ) (hq : 2 ≤ q) : qaryEntropy q (1 - 1 / (q : ℝ)) = log q := by
  rw [qE_eq]
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have e1 : 1 - (1 - 1 / (q : ℝ)) = 1 / q := by ring
  have e2 : 1 - 1 / (q : ℝ) = ((q : ℝ) - 1) / q := by field_simp
  rw [e1, e2, log_div (by linarith) hq0.ne', one_div, log_inv]
  field_simp
  ring

lemma Hq_top (q : ℕ) (hq : 2 ≤ q) : BeatingGV42.Hq q (1 - 1 / (q : ℝ)) = 1 := by
  unfold BeatingGV42.Hq
  rw [qE_top q hq]
  have : 0 < log (q : ℝ) := log_pos (by exact_mod_cast (show 1 < q by omega))
  field_simp

lemma Hq_mono (q : ℕ) (hq : 2 ≤ q) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1 - 1 / (q : ℝ)) :
    BeatingGV42.Hq q a ≤ BeatingGV42.Hq q b := by
  unfold BeatingGV42.Hq
  have hl : 0 < log (q : ℝ) := log_pos (by exact_mod_cast (show 1 < q by omega))
  apply div_le_div_of_nonneg_right _ hl.le
  exact (qaryEntropy_strictMonoOn hq).monotoneOn ⟨ha, hab.trans hb⟩ ⟨ha.trans hab, hb⟩ hab

lemma Htilde_mono (q : ℕ) (hq : 2 ≤ q) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Htilde q a ≤ Htilde q b := by
  unfold Htilde
  split_ifs with h1 h2 h2
  · exact Hq_mono q hq ha hab h2
  · calc BeatingGV42.Hq q a ≤ BeatingGV42.Hq q (1 - 1 / (q : ℝ)) := Hq_mono q hq ha h1 le_rfl
      _ = 1 := Hq_top q hq
  · exfalso
    exact h1 (hab.trans h2)
  · exact le_rfl

/-- The key comparison `δ φ(x) ≤ x φ(δ)` for `x ≥ δ ≥ 1 − p^{r−1}`. -/
lemma key (p : ℕ) [Fact p.Prime] (r δ x : ℝ) (hr1 : r < 1) (hr0 : 0 < r) (hδ0 : 0 < δ)
    (hδq : δ ≤ 1 - 1 / ((p ^ 2 : ℕ) : ℝ)) (hδx : δ ≤ x) (hstar : 1 - (p : ℝ) ^ (r - 1) ≤ δ) :
    δ * (r - 1 + 2 * Htilde (p ^ 2) x) ≤ x * (r - 1 + 2 * BeatingGV42.Hq (p ^ 2) δ) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hq2 : 2 ≤ p ^ 2 := by nlinarith
  have hP1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hP0 : (0 : ℝ) < p := by linarith
  set Q : ℝ := ((p ^ 2 : ℕ) : ℝ) with hQ
  have hQ1 : (1 : ℝ) < Q := by rw [hQ]; exact_mod_cast (show 1 < p ^ 2 by omega)
  have hQ0 : (0 : ℝ) < Q := by linarith
  have hlogQ : log Q = 2 * log p := by
    rw [hQ]
    push_cast
    rw [log_pow]
    push_cast
    ring
  have hlp : 0 < log (p : ℝ) := log_pos hP1
  have hlQ : 0 < log Q := by rw [hlogQ]; linarith
  have hδ1 : δ < 1 := by
    have : 0 < 1 / Q := by positivity
    linarith
  -- the case `x ≤ 1 − 1/Q`
  have case1 : ∀ y : ℝ, δ ≤ y → y ≤ 1 - 1 / Q →
      δ * (r - 1 + 2 * BeatingGV42.Hq (p ^ 2) y) ≤ y * (r - 1 + 2 * BeatingGV42.Hq (p ^ 2) δ) := by
    intro y hδy hy
    have hy1 : y < 1 := by
      have : 0 < 1 / Q := by positivity
      linarith
    have htan := qE_tangent (p ^ 2) δ y hδ0 hδ1 (by linarith) hy1
    set D := log (((p ^ 2 : ℕ) : ℝ) - 1) - log δ + log (1 - δ) with hD
    have hid : qaryEntropy (p ^ 2) δ - δ * D = - log (1 - δ) := by
      rw [qE_eq, hD]
      ring
    have hlog1 : log (1 - δ) ≤ (r - 1) * log p := by
      have h1 : 0 < 1 - δ := by linarith
      have h2 : 1 - δ ≤ (p : ℝ) ^ (r - 1) := by linarith
      calc log (1 - δ) ≤ log ((p : ℝ) ^ (r - 1)) := log_le_log h1 h2
        _ = (r - 1) * log p := by rw [log_rpow hP0]
    unfold BeatingGV42.Hq
    rw [← hQ]
    have key2 : δ * ((r - 1) * log Q + 2 * qaryEntropy (p ^ 2) y) ≤
        y * ((r - 1) * log Q + 2 * qaryEntropy (p ^ 2) δ) := by
      have hmul : δ * qaryEntropy (p ^ 2) y ≤ δ * (qaryEntropy (p ^ 2) δ + D * (y - δ)) :=
        mul_le_mul_of_nonneg_left htan hδ0.le
      have hfac : 0 ≤ (y - δ) * ((r - 1) * log Q - 2 * log (1 - δ)) := by
        apply mul_nonneg (by linarith)
        rw [hlogQ]
        nlinarith
      nlinarith [hmul, hfac, hid]
    have e1 : δ * (r - 1 + 2 * (qaryEntropy (p ^ 2) y / log Q)) =
        δ * ((r - 1) * log Q + 2 * qaryEntropy (p ^ 2) y) / log Q := by
      field_simp
    have e2 : y * (r - 1 + 2 * (qaryEntropy (p ^ 2) δ / log Q)) =
        y * ((r - 1) * log Q + 2 * qaryEntropy (p ^ 2) δ) / log Q := by
      field_simp
    rw [e1, e2]
    exact div_le_div_of_nonneg_right key2 hlQ.le
  unfold Htilde
  rw [← hQ]
  split_ifs with hx
  · exact case1 x hδx hx
  · push Not at hx
    have h1 := case1 (1 - 1 / Q) (hδq.trans (by rw [hQ])) le_rfl
    rw [hQ, Hq_top (p ^ 2) hq2, ← hQ] at h1
    -- `δ (r + 1) ≤ (1 − 1/Q) K` forces `K > 0`
    have hK : 0 < r - 1 + 2 * BeatingGV42.Hq (p ^ 2) δ := by
      by_contra hK
      push Not at hK
      have hx1 : 0 < 1 - 1 / Q := by
        have : 1 / Q < 1 := by rw [div_lt_one hQ0]; exact hQ1
        linarith
      have : (1 - 1 / Q) * (r - 1 + 2 * BeatingGV42.Hq (p ^ 2) δ) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hx1.le hK
      nlinarith
    calc δ * (r - 1 + 2 * 1) = δ * (r - 1 + 2 * 1) := rfl
      _ ≤ (1 - 1 / Q) * (r - 1 + 2 * BeatingGV42.Hq (p ^ 2) δ) := h1
      _ ≤ x * (r - 1 + 2 * BeatingGV42.Hq (p ^ 2) δ) :=
          mul_le_mul_of_nonneg_right hx.le hK.le

end T45

namespace T45b

open Real

lemma theta_bounds (p : ℕ) [Fact p.Prime] (ninn m : ℕ) (hninn : 1 ≤ ninn) :
    0 ≤ (p : ℝ) ^ (-((ninn + m : ℕ) : ℝ)) / (1 - (p : ℝ) ^ (-((2 * ninn : ℕ) : ℝ))) ∧
    (p : ℝ) ^ (-((ninn + m : ℕ) : ℝ)) / (1 - (p : ℝ) ^ (-((2 * ninn : ℕ) : ℝ))) ≤
      (p : ℝ) ^ (1 - ((ninn + m : ℕ) : ℝ)) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hP1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hP0 : (0 : ℝ) < p := by linarith
  have hninn1R : (1 : ℝ) ≤ ninn := by exact_mod_cast hninn
  have h4 : (p : ℝ) ^ (-((2 * ninn : ℕ) : ℝ)) ≤ 1 / 2 := by
    rw [Real.rpow_neg hP0.le]
    have h2 : (2 : ℝ) ≤ (p : ℝ) ^ ((2 * ninn : ℕ) : ℝ) := by
      calc (2 : ℝ) ≤ p := by exact_mod_cast hp2
        _ = (p : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (p : ℝ) ^ ((2 * ninn : ℕ) : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hP1.le (by push_cast; linarith)
    have h3 : 0 < (p : ℝ) ^ ((2 * ninn : ℕ) : ℝ) := by positivity
    rw [inv_le_comm₀ h3 (by norm_num)]
    linarith
  have h5 : 0 < 1 - (p : ℝ) ^ (-((2 * ninn : ℕ) : ℝ)) := by linarith
  have hpos : 0 < (p : ℝ) ^ (-((ninn + m : ℕ) : ℝ)) := by positivity
  refine ⟨div_nonneg hpos.le h5.le, ?_⟩
  rw [div_le_iff₀ h5]
  have e : (p : ℝ) ^ (1 - ((ninn + m : ℕ) : ℝ)) = p * (p : ℝ) ^ (-((ninn + m : ℕ) : ℝ)) := by
    rw [sub_eq_add_neg, Real.rpow_add hP0, Real.rpow_one]
  rw [e]
  set a := (p : ℝ) ^ (-((ninn + m : ℕ) : ℝ))
  set b := (p : ℝ) ^ (-((2 * ninn : ℕ) : ℝ))
  have hP2 : (2 : ℝ) ≤ p := by exact_mod_cast hp2
  -- a ≤ p a (1 − b) since p (1 − b) ≥ 2 · 1/2 = 1
  have h6 : 1 ≤ (p : ℝ) * (1 - b) := by nlinarith [mul_nonneg (sub_nonneg.mpr hP2) h5.le]
  have h7 := mul_le_mul_of_nonneg_left h6 hpos.le
  linarith

lemma exp_bound (r R η ζ κ Hd Ht Ht' n ninn w d₀ m : ℝ) (hm : m = r * ninn)
    (hP1 : ninn * (w * (r - 1 + 2 * Ht')) ≤ ninn * (n * (r - 1 + 2 * Hd)))
    (hP2 : r * ninn * ((1 - ζ) * (1 - R) / 2 * n) ≤ r * ninn * d₀)
    (hP3 : (η + ζ) * r * (1 - R) * (n * ninn) ≤ κ / 4 * (n * ninn))
    (hP4 : κ * (n * ninn) = (1 - r * R - 2 * Hd) * (n * ninn))
    (hD : 2 * r * ninn ≤ κ / 4 * (n * ninn)) (hE : 2 * n ≤ κ / 4 * (n * ninn)) (hw : w ≤ n) :
    η * (r * ninn * n * (1 - R)) + n + (2 * m) * (w - d₀ + 1) + w * (1 - (ninn + m)) +
      2 * (w * ninn) * Ht' ≤ -(κ / 4) * (n * ninn) := by
  subst hm
  linarith [hP1, hP2, hP3, hP4, hD, hE, hw]

end T45b

set_option maxHeartbeats 2000000 in
/-- Lemma 3.5 (arXiv:2610.02648v1, p. 11): for every rate `R ∈ (0,1)` and `γ > 0` there are
`η, ζ ∈ (0,1)` such that, for all large `n, m`, if `L_out ⩽ F_p^{2mn}` is an `[[n, Rn, d]]_{p^m}`
code that is `η`-degenerate below `d₀ = ⌈(1 − ζ)(1 − R)n/2⌉`, then `{Φ(L_out)}_Φ` (Random Model 1)
is an ensemble of `[[mn, Rmn]]_p` codes with `Pr_Φ[z ∈ L_con^{⊥sym} \ L_con] ≤ p^{−mn(1−R−γ)}` for
every nonzero `z` (Eq. (2)); and for every `ε > 0`, once `γ ≤ γ₀(ε)`, the relative distance is at
least `δ_GV(p, R) − ε` with probability at least `1 − exp(−c n)`. -/
theorem solution {p : ℕ} [Fact p.Prime] (R : ℝ) (hR0 : 0 < R) (hR1 : R < 1) :
    ∃ γ₀ : ℝ → ℝ, (∀ ε > 0, 0 < γ₀ ε) ∧
    ∀ γ > 0, ∃ η ζ : ℝ, 0 < η ∧ η < 1 ∧ 0 < ζ ∧ ζ < 1 ∧ ∃ n₀ m₀ : ℕ, ∃ c > 0,
      ∀ n ≥ n₀, ∀ m ≥ m₀, ∀ k : ℕ, (k : ℝ) = R * n →
      ∀ Lout : Submodule (ZMod p) (QV p (Fin n × Fin m)), IsStabCode Lout k →
      IsDegenerateBelow Lout ⌈(1 - ζ) * (1 - R) * n / 2⌉₊ η →
        (∀ Φ ∈ model1Space p (Fin n) (Fin m), IsIsotropic (model1Code Lout Φ) ∧
          Module.finrank (ZMod p) (model1Code Lout Φ) + m * k = m * n) ∧
        (∀ z : QV p (Fin n × Fin m), z ≠ 0 →
          unifProb (model1Space p (Fin n) (Fin m)) (fun Φ => z ∈ logicals (model1Code Lout Φ)) ≤
            (p : ℝ) ^ (-((m * n : ℕ) : ℝ) * (1 - R - γ))) ∧
        (∀ ε > 0, γ ≤ γ₀ ε →
          1 - Real.exp (-c * n) ≤ unifProb (model1Space p (Fin n) (Fin m))
            (fun Φ => DistAtLeast wt (model1Code Lout Φ) ((deltaGV p R - ε) * (m * n)))) := by
  classical
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hq2 : 2 ≤ p ^ 2 := by nlinarith
  have hP1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hP0 : (0 : ℝ) < p := by linarith
  have hlp : 0 < Real.log p := Real.log_pos hP1
  set Q : ℝ := ((p ^ 2 : ℕ) : ℝ) with hQ
  have hQeq : Q = (p : ℝ) ^ 2 := by rw [hQ]; push_cast; ring
  have hQ1 : (1 : ℝ) < Q := by rw [hQeq]; nlinarith
  have hQ0 : (0 : ℝ) < Q := by linarith
  have hlQ : 0 < Real.log Q := Real.log_pos hQ1
  have h1R : 0 < 1 - R := by linarith
  have hHq_strict : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 - 1 / Q →
      BeatingGV42.Hq (p ^ 2) a < BeatingGV42.Hq (p ^ 2) b := by
    intro a b ha hab hb
    unfold BeatingGV42.Hq
    rw [← hQ]
    apply div_lt_div_of_pos_right _ hlQ
    exact Real.qaryEntropy_strictMonoOn hq2 ⟨ha, hab.le.trans hb⟩ ⟨ha.trans hab.le, hb⟩ hab
  set g := deltaGV p R with hg
  have hset_ne : (0 : ℝ) ∈ {x : ℝ | 0 ≤ x ∧ x ≤ 1 - 1 / ((p ^ 2 : ℕ) : ℝ) ∧
      BeatingGV42.Hq (p ^ 2) x ≤ (1 - R) / 2} := by
    refine ⟨le_rfl, ?_, ?_⟩
    · have : 1 / Q < 1 := by rw [div_lt_one hQ0]; exact hQ1
      rw [← hQ]
      linarith
    · simp only [BeatingGV42.Hq, Real.qaryEntropy_zero, zero_div]
      linarith
  have hgq : g ≤ 1 - 1 / Q := by
    rw [hg]
    unfold deltaGV RLCDiscrepancy.Supplement.hqInv
    apply csSup_le ⟨0, hset_ne⟩
    rintro x ⟨_, hx, _⟩
    rw [hQ]
    exact hx
  -- `H(max 0 (g − ε)) < (1 − R)/2`
  have hHlt : ∀ ε > 0, BeatingGV42.Hq (p ^ 2) (max 0 (g - ε)) < (1 - R) / 2 := by
    intro ε hε
    rcases le_total (g - ε) 0 with hle | hle
    · rw [max_eq_left hle]
      simp only [BeatingGV42.Hq, Real.qaryEntropy_zero, zero_div]
      linarith
    · rw [max_eq_right hle]
      by_contra hcon
      push Not at hcon
      have hgle : g ≤ g - ε := by
        rw [hg]
        unfold deltaGV RLCDiscrepancy.Supplement.hqInv
        apply csSup_le ⟨0, hset_ne⟩
        rintro x ⟨hx0, hxq, hxy⟩
        by_contra hlt
        push Not at hlt
        have h1 := hHq_strict (g - ε) x hle hlt (by rw [hQ]; exact hxq)
        linarith
      linarith
  refine ⟨fun ε => (1 - R - 2 * BeatingGV42.Hq (p ^ 2) (max 0 (g - ε))) / 2, ?_, ?_⟩
  · intro ε hε
    have := hHlt ε hε
    linarith
  intro γ hγ
  set ζ := min (1 / 2) (γ / (6 * (1 - R))) with hζ
  have hζ0 : 0 < ζ := lt_min (by norm_num) (by positivity)
  have hζ1 : ζ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hζγ : ζ * (1 - R) ≤ γ / 6 := by
    have h1 : ζ ≤ γ / (6 * (1 - R)) := min_le_right _ _
    have h2 := mul_le_mul_of_nonneg_right h1 h1R.le
    have h3 : γ / (6 * (1 - R)) * (1 - R) = γ / 6 := by field_simp
    linarith
  refine ⟨ζ, ζ, hζ0, hζ1, hζ0, hζ1, ⌈12 / γ⌉₊ + 1, ⌈1 / (γ * Real.log p)⌉₊ + 1, γ * Real.log p,
    by positivity, ?_⟩
  intro n hn m hm k hk Lout hL hdeg
  have hn1 : 1 ≤ n := by omega
  have hm1 : 1 ≤ m := by omega
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm1
  have hnR : 12 / γ ≤ (n : ℝ) := by
    have := Nat.le_ceil (12 / γ)
    have h2 : ((⌈12 / γ⌉₊ : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : ⌈12 / γ⌉₊ ≤ n)
    linarith
  have hmR : 1 / (γ * Real.log p) ≤ (m : ℝ) := by
    have := Nat.le_ceil (1 / (γ * Real.log p))
    have h2 : ((⌈1 / (γ * Real.log p)⌉₊ : ℕ) : ℝ) ≤ m := by
      exact_mod_cast (by omega : ⌈1 / (γ * Real.log p)⌉₊ ≤ m)
    linarith
  obtain ⟨hd1, hdd, -, -, hcnt⟩ := hdeg
  set d₀ := ⌈(1 - ζ) * (1 - R) * n / 2⌉₊ with hd₀
  have hd0R : (1 - ζ) * (1 - R) * n / 2 ≤ (d₀ : ℝ) := Nat.le_ceil _
  -- size of `L_out`
  have hfr : Module.finrank (ZMod p) Lout + m * k = m * n := by
    have := hL.2
    simpa [Fintype.card_fin] using this
  have hcardL : (Nat.card Lout : ℝ) = (p : ℝ) ^ ((Module.finrank (ZMod p) Lout : ℕ) : ℝ) := by
    rw [Real.rpow_natCast, Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod p),
      ZMod.card]
    push_cast
    ring
  have hfrR : ((Module.finrank (ZMod p) Lout : ℕ) : ℝ) = m * n * (1 - R) := by
    have : ((Module.finrank (ZMod p) Lout : ℕ) : ℝ) + (m : ℝ) * k = (m : ℝ) * n := by
      exact_mod_cast hfr
    rw [hk] at this
    linarith
  -- part 2: the pointwise bound
  have hpoint : ∀ z : QV p (Fin n × Fin m), z ≠ 0 →
      unifProb (model1Space p (Fin n) (Fin m)) (fun Φ => z ∈ logicals (model1Code Lout Φ)) ≤
        (p : ℝ) ^ (-((m * n : ℕ) : ℝ) * (1 - R - γ)) := by
    intro z hz
    rw [proposition_3_2 Lout hL.1 z]
    set S := blockSupp z with hS
    have hs1 : 1 ≤ S.card := by
      rw [Nat.one_le_iff_ne_zero]
      intro h0
      apply hz
      rw [Finset.card_eq_zero] at h0
      funext ⟨i, j⟩
      have : i ∉ S := by rw [h0]; exact Finset.notMem_empty i
      simp only [hS, blockSupp, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at this
      exact congrFun this j
    have hsn : S.card ≤ n := by simpa using Finset.card_le_univ S
    have hsR : (S.card : ℝ) ≤ n := by exact_mod_cast hsn
    have h33 := lemma_3_3 Lout hL d₀ hd1 hdd S
    set a : ℝ := (p : ℝ) ^ (2 * m) with ha
    have ha4 : 4 ≤ a := by
      rw [ha]
      calc (4 : ℝ) = 2 ^ 2 := by norm_num
        _ ≤ (p : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hp2) 2
        _ ≤ (p : ℝ) ^ (2 * m) := pow_le_pow_right₀ hP1.le (by omega)
    have ha1 : 0 < a - 1 := by linarith
    -- `A_S ≤ a^{s − d₀ + 1} |L|^η`
    have hAS : (countSupp (logicals Lout) S : ℝ) ≤ a ^ ((S.card : ℤ) - d₀ + 1) * (Nat.card Lout : ℝ) ^ ζ :=
      h33.trans (mul_le_mul_of_nonneg_left hcnt (by positivity))
    have hzp : (a - 1) ^ (-(S.card : ℤ)) = ((a - 1) ^ S.card)⁻¹ := by
      rw [zpow_neg, zpow_natCast]
    rw [hzp]
    -- rewrite everything as powers of `p`
    have hE1 : ((a - 1) ^ S.card)⁻¹ * a ^ S.card ≤ (p : ℝ) ^ (γ * m * n / 3) := by
      have h1 : ((a - 1) ^ S.card)⁻¹ * a ^ S.card = (a / (a - 1)) ^ S.card := by
        rw [div_pow]
        field_simp
      rw [h1]
      have h2 : a / (a - 1) ≤ Real.exp (1 / (a - 1)) := by
        have := Real.add_one_le_exp (1 / (a - 1))
        have e : a / (a - 1) = 1 / (a - 1) + 1 := by
          rw [div_add_one ha1.ne']
          congr 1
          ring
        rw [e]
        exact this
      have h3 : (a / (a - 1)) ^ S.card ≤ Real.exp (1 / (a - 1)) ^ n := by
        calc (a / (a - 1)) ^ S.card ≤ (a / (a - 1)) ^ n := by
              apply pow_le_pow_right₀ _ hsn
              rw [le_div_iff₀ ha1]
              linarith
          _ ≤ Real.exp (1 / (a - 1)) ^ n := pow_le_pow_left₀ (by positivity) h2 n
      refine h3.trans ?_
      rw [← Real.exp_nat_mul, Real.rpow_def_of_pos hP0]
      apply Real.exp_le_exp.mpr
      have h4 : 1 / (a - 1) ≤ 1 / 3 := by
        rw [div_le_div_iff₀ ha1 (by norm_num)]
        linarith
      have h5 : 1 ≤ γ * Real.log p * m := by
        rw [div_le_iff₀ (by positivity)] at hmR
        linarith
      have h6 : (n : ℝ) * (1 / (a - 1)) ≤ n * (1 / 3) := mul_le_mul_of_nonneg_left h4 hnpos.le
      have h7 := mul_le_mul_of_nonneg_left h5 (show (0 : ℝ) ≤ n / 3 by positivity)
      linarith
    have hE2 : a ^ ((S.card : ℤ) - d₀ + 1) = a ^ S.card * (p : ℝ) ^ ((2 * m : ℝ) * (1 - d₀)) := by
      have ha0 : a ≠ 0 := by linarith
      rw [show ((S.card : ℤ) - d₀ + 1) = (S.card : ℤ) + (1 - (d₀ : ℤ)) by ring, zpow_add₀ ha0,
        zpow_natCast]
      congr 1
      rw [ha, ← Real.rpow_intCast, ← Real.rpow_natCast, ← Real.rpow_mul hP0.le]
      push_cast
      ring_nf
    have hE3 : (Nat.card Lout : ℝ) ^ ζ = (p : ℝ) ^ (ζ * (m * n * (1 - R))) := by
      rw [hcardL, ← Real.rpow_mul hP0.le, hfrR, mul_comm]
    calc ((a - 1) ^ S.card)⁻¹ * (countSupp (logicals Lout) S : ℝ)
        ≤ ((a - 1) ^ S.card)⁻¹ * (a ^ ((S.card : ℤ) - d₀ + 1) * (Nat.card Lout : ℝ) ^ ζ) :=
          mul_le_mul_of_nonneg_left hAS (by positivity)
      _ = (((a - 1) ^ S.card)⁻¹ * a ^ S.card) * ((p : ℝ) ^ ((2 * m : ℝ) * (1 - d₀)) *
            (p : ℝ) ^ (ζ * (m * n * (1 - R)))) := by
          rw [hE2, hE3]
          ring
      _ ≤ (p : ℝ) ^ (γ * m * n / 3) * ((p : ℝ) ^ ((2 * m : ℝ) * (1 - d₀)) *
            (p : ℝ) ^ (ζ * (m * n * (1 - R)))) :=
          mul_le_mul_of_nonneg_right hE1 (by positivity)
      _ = (p : ℝ) ^ (γ * m * n / 3 + (2 * m : ℝ) * (1 - d₀) + ζ * (m * n * (1 - R))) := by
          rw [Real.rpow_add hP0, Real.rpow_add hP0]
          ring
      _ ≤ (p : ℝ) ^ (-((m * n : ℕ) : ℝ) * (1 - R - γ)) := by
          apply Real.rpow_le_rpow_of_exponent_le hP1.le
          push_cast
          have hA : 2 * (m : ℝ) * ((1 - ζ) * (1 - R) * n / 2) ≤ 2 * m * d₀ :=
            mul_le_mul_of_nonneg_left hd0R (by positivity)
          have hB : 2 * (m : ℝ) ≤ γ * m * n / 6 := by
            have h8 : 12 ≤ γ * n := by
              rw [div_le_iff₀ hγ] at hnR
              linarith
            have := mul_le_mul_of_nonneg_left h8 (show (0 : ℝ) ≤ m / 6 by positivity)
            linarith
          have hC : 2 * ζ * (1 - R) * (m * n) ≤ γ / 3 * (m * n) :=
            mul_le_mul_of_nonneg_right (by linarith [hζγ]) (by positivity)
          have hγmn : 0 ≤ γ * m * n := by positivity
          linarith [hA, hB, hC]
  -- part 1
  have hpart1 : ∀ Φ ∈ model1Space p (Fin n) (Fin m), IsIsotropic (model1Code Lout Φ) ∧
      Module.finrank (ZMod p) (model1Code Lout Φ) + m * k = m * n := by
    intro Φ hΦ
    have hΦs : ∀ i, IsSymplectic (Φ i) := hΦ
    have hsymp : ∀ u v, symp (PhiMap Φ u) (PhiMap Φ v) = symp u v := by
      intro u v
      rw [P32.symp_blocks, P32.symp_blocks]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [P32.block_Phi, P32.block_Phi, hΦs i]
    have hinj : Function.Injective (PhiMap Φ) := by
      intro u v h
      funext iℓ
      obtain ⟨i, ℓ⟩ := iℓ
      have h1 := congrArg (fun w => block w i) h
      simp only [P32.block_Phi] at h1
      exact congrFun (P32.symplectic_injective _ (hΦs i) h1) ℓ
    refine ⟨?_, ?_⟩
    · intro x hx
      obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hx
      rw [P32.mem_sympPerp]
      intro y hy
      obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hy
      rw [hsymp]
      exact (P32.mem_sympPerp _ _).mp (hL.1 hu) v hv
    · have : Module.finrank (ZMod p) (model1Code Lout Φ) = Module.finrank (ZMod p) Lout :=
        (Submodule.equivMapOfInjective _ hinj Lout).finrank_eq.symm
      rw [this]
      exact hfr
  refine ⟨hpart1, hpoint, ?_⟩
  -- part 3
  intro ε hε hγε
  set δ' := max 0 (g - ε) with hδ'
  have hδ'0 : 0 ≤ δ' := le_max_left _ _
  have hQq : 0 ≤ 1 - 1 / Q := by
    have : 1 / Q < 1 := by rw [div_lt_one hQ0]; exact hQ1
    linarith
  have hδ'q : δ' ≤ 1 - 1 / Q := max_le hQq (by linarith)
  set t : ℝ := (deltaGV p R - ε) * (m * n) with ht
  set h : ℕ := ⌊t⌋₊ with hhdef
  have hhN : (h : ℝ) ≤ δ' * (m * n) := by
    rcases le_or_gt 0 t with ht0 | ht0
    · calc (h : ℝ) ≤ t := Nat.floor_le ht0
        _ ≤ δ' * (m * n) := by
            rw [ht]
            exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    · have : h = 0 := Nat.floor_eq_zero.mpr (by linarith)
      rw [this, Nat.cast_zero]
      positivity
  haveI hfinL : Finite (QV p (Fin m) →ₗ[ZMod p] QV p (Fin m)) := Module.finite_of_finite (ZMod p)
  letI : Fintype (Fin n → (QV p (Fin m) →ₗ[ZMod p] QV p (Fin m))) := Fintype.ofFinite _
  set SPF : Finset (Fin n → (QV p (Fin m) →ₗ[ZMod p] QV p (Fin m))) :=
    Finset.univ.filter fun Φ => Φ ∈ model1Space p (Fin n) (Fin m) with hSPF
  have hspace : model1Space p (Fin n) (Fin m) = ↑SPF := by
    ext Φ
    simp [hSPF]
  have hunif : ∀ (E : (Fin n → (QV p (Fin m) →ₗ[ZMod p] QV p (Fin m))) → Prop) [DecidablePred E],
      unifProb (model1Space p (Fin n) (Fin m)) E = ((SPF.filter E).card : ℝ) / SPF.card := by
    intro E _
    unfold unifProb
    rw [hspace, Set.ncard_coe_finset]
    congr 2
    rw [← Set.ncard_coe_finset]
    congr 1
    ext Ψ
    simp
  have hid : (fun _ => LinearMap.id) ∈ SPF := by
    simp only [hSPF, Finset.mem_filter, Finset.mem_univ, true_and]
    intro i u v
    rfl
  have hSPpos : (0 : ℝ) < SPF.card := by exact_mod_cast Finset.card_pos.mpr ⟨_, hid⟩
  set Z : Finset (QV p (Fin n × Fin m)) := Finset.univ.filter fun z => z ≠ 0 ∧ wt z ≤ h with hZ
  set D : (Fin n → (QV p (Fin m) →ₗ[ZMod p] QV p (Fin m))) → Prop :=
    fun Φ => DistAtLeast wt (model1Code Lout Φ) ((deltaGV p R - ε) * (m * n)) with hDdef
  have hsub : SPF.filter (fun Φ => ¬ D Φ) ⊆
      Z.biUnion (fun z => SPF.filter fun Φ => z ∈ logicals (model1Code Lout Φ)) := by
    intro Φ hΦ
    simp only [Finset.mem_filter] at hΦ
    obtain ⟨hΦS, hnD⟩ := hΦ
    simp only [hDdef, DistAtLeast] at hnD
    push Not at hnD
    obtain ⟨v, hv1, hv2, hvt⟩ := hnD
    rw [Finset.mem_biUnion]
    refine ⟨v, ?_, Finset.mem_filter.mpr ⟨hΦS, hv1, hv2⟩⟩
    simp only [hZ, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun h0 => hv2 (h0 ▸ (model1Code Lout Φ).zero_mem), ?_⟩
    rw [hhdef]
    apply Nat.le_floor
    rw [ht]
    exact hvt.le
  have hbad : ((SPF.filter fun Φ => ¬ D Φ).card : ℝ) / SPF.card ≤
      Z.card * (p : ℝ) ^ (-((m * n : ℕ) : ℝ) * (1 - R - γ)) := by
    have h1 : ((SPF.filter fun Φ => ¬ D Φ).card : ℝ) ≤
        ∑ z ∈ Z, ((SPF.filter fun Φ => z ∈ logicals (model1Code Lout Φ)).card : ℝ) := by
      have := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      exact_mod_cast this
    have h2 : ∀ z ∈ Z, ((SPF.filter fun Φ => z ∈ logicals (model1Code Lout Φ)).card : ℝ) / SPF.card ≤
        (p : ℝ) ^ (-((m * n : ℕ) : ℝ) * (1 - R - γ)) := by
      intro z hz
      have hz0 : z ≠ 0 := (Finset.mem_filter.mp hz).2.1
      have := hpoint z hz0
      rw [hunif] at this
      exact this
    calc ((SPF.filter fun Φ => ¬ D Φ).card : ℝ) / SPF.card
        ≤ (∑ z ∈ Z, ((SPF.filter fun Φ => z ∈ logicals (model1Code Lout Φ)).card : ℝ)) / SPF.card :=
          (div_le_div_iff_of_pos_right hSPpos).mpr h1
      _ = ∑ z ∈ Z, ((SPF.filter fun Φ => z ∈ logicals (model1Code Lout Φ)).card : ℝ) / SPF.card := by
          rw [Finset.sum_div]
      _ ≤ ∑ _z ∈ Z, (p : ℝ) ^ (-((m * n : ℕ) : ℝ) * (1 - R - γ)) := Finset.sum_le_sum h2
      _ = Z.card * (p : ℝ) ^ (-((m * n : ℕ) : ℝ) * (1 - R - γ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  -- volume of the ball
  have hZcard : (Z.card : ℝ) ≤ (p : ℝ) ^ (2 * ((m : ℝ) * n) * BeatingGV42.Hq (p ^ 2) δ') := by
    have h1 : Z ⊆ Finset.univ.filter fun e : QV p (Fin n × Fin m) => wt e ≤ h := by
      intro z hz
      simp only [hZ, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      exact hz.2
    have h2 := L43.card_wt_le (p := p) (ι := Fin n × Fin m) h
    have hcard : (Fintype.card (Fin n × Fin m) : ℝ) = (m : ℝ) * n := by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      push_cast
      ring
    rw [hcard] at h2
    have h3 : Htilde (p ^ 2) ((h : ℝ) / ((m : ℝ) * n)) ≤ BeatingGV42.Hq (p ^ 2) δ' := by
      have h4 : (h : ℝ) / ((m : ℝ) * n) ≤ δ' := by
        rw [div_le_iff₀ (by positivity)]
        exact hhN
      calc Htilde (p ^ 2) ((h : ℝ) / ((m : ℝ) * n)) ≤ Htilde (p ^ 2) δ' :=
            T45.Htilde_mono (p ^ 2) hq2 (by positivity) h4
        _ = BeatingGV42.Hq (p ^ 2) δ' := by
            unfold Htilde
            rw [if_pos (by rw [← hQ]; exact hδ'q)]
    calc (Z.card : ℝ) ≤ ((Finset.univ.filter fun e : QV p (Fin n × Fin m) => wt e ≤ h).card : ℝ) := by
          exact_mod_cast Finset.card_le_card h1
      _ ≤ ((p : ℝ) ^ 2) ^ (((m : ℝ) * n) * Htilde (p ^ 2) ((h : ℝ) / ((m : ℝ) * n))) := h2
      _ ≤ ((p : ℝ) ^ 2) ^ (((m : ℝ) * n) * BeatingGV42.Hq (p ^ 2) δ') := by
          apply Real.rpow_le_rpow_of_exponent_le (by nlinarith)
          exact mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = (p : ℝ) ^ (2 * ((m : ℝ) * n) * BeatingGV42.Hq (p ^ 2) δ') := by
          rw [show ((p : ℝ) ^ 2) = (p : ℝ) ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul hP0.le]
          ring_nf
  -- combine
  have hγ0 : γ ≤ (1 - R - 2 * BeatingGV42.Hq (p ^ 2) δ') / 2 := hγε
  have hfinal : ((SPF.filter fun Φ => ¬ D Φ).card : ℝ) / SPF.card ≤ Real.exp (-(γ * Real.log p) * n) := by
    refine hbad.trans ?_
    calc (Z.card : ℝ) * (p : ℝ) ^ (-((m * n : ℕ) : ℝ) * (1 - R - γ))
        ≤ (p : ℝ) ^ (2 * ((m : ℝ) * n) * BeatingGV42.Hq (p ^ 2) δ') *
            (p : ℝ) ^ (-((m * n : ℕ) : ℝ) * (1 - R - γ)) :=
          mul_le_mul_of_nonneg_right hZcard (by positivity)
      _ = (p : ℝ) ^ (2 * ((m : ℝ) * n) * BeatingGV42.Hq (p ^ 2) δ' +
            -((m * n : ℕ) : ℝ) * (1 - R - γ)) := by rw [Real.rpow_add hP0]
      _ ≤ (p : ℝ) ^ (-(γ * n)) := by
          apply Real.rpow_le_rpow_of_exponent_le hP1.le
          push_cast
          have h1 : 2 * BeatingGV42.Hq (p ^ 2) δ' - (1 - R) + γ ≤ -γ := by linarith
          have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ m * n by positivity)
          have h3 : γ * n ≤ γ * (m * n) := by
            have : (n : ℝ) ≤ m * n :=
              le_mul_of_one_le_left hnpos.le (by exact_mod_cast hm1)
            exact mul_le_mul_of_nonneg_left this hγ.le
          nlinarith
      _ = Real.exp (-(γ * Real.log p) * n) := by
          rw [Real.rpow_def_of_pos hP0]
          congr 1
          ring
  rw [hunif]
  have hsplit := Finset.card_filter_add_card_filter_not (s := SPF) (p := D)
  have hsplitR : ((SPF.filter D).card : ℝ) + ((SPF.filter fun Φ => ¬ D Φ).card : ℝ) = SPF.card := by
    exact_mod_cast hsplit
  rw [div_le_iff₀ hSPpos] at hfinal
  rw [le_div_iff₀ hSPpos]
  have : ((SPF.filter D).card : ℝ) = ((SPF.filter fun Φ => D Φ).card : ℝ) := rfl
  linarith
