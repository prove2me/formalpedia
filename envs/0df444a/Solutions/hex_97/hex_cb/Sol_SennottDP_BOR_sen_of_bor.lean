-- Prove2me | solution 1 for SennottDP.BOR.sen_of_bor
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T08:41:21.069657+00:00
-- url     : https://prove2.me/submissions/d6d126c3-b5cd-4fbe-ad16-7832621d9288

import Mathlib
import Definitions.hex_1c.hex_42.Def_SennottDP_BOR_ChainMatrix
import Theorems.hex_be.hex_77.Thm_SennottDP_BOR_chain_bridges
import Theorems.hex_e4.hex_05.Thm_SennottDP_BOR_sen12_of_standard
import Theorems.hex_54.hex_a7.Thm_SennottDP_BOR_passage_finite_of_leads
import Theorems.hex_f1.hex_f3.Thm_SennottDP_BOR_relValue_le_passageCost
import Theorems.hex_ef.hex_29.Thm_SennottDP_Tauberian_abelian_inequalities
import Theorems.hex_fb.hex_32.Thm_SennottDP_Discounted_value_function_min_solution_doe

open scoped ENNReal NNReal
open Filter Topology

namespace SennottDP.BOR

open Classical

section Aux
variable {S : Type} [Countable S] {Act : Type} {M : SennottDP.Discounted.MDC S Act}
lemma stateProb_eq_pw (d : RandStationaryPolicy M) (i : S) (t : ℕ) (j : S) :
    stateProb d.toPolicy i t j = pw (kerG d ∅) t i j := (chain_bridges M d).1 i t j

lemma firstPassHit_eq_fh (d : RandStationaryPolicy M) (i : S) (G : Set S) (t : ℕ) (j : S) :
    firstPassHit d.toPolicy i G t j = fh d G i t j := (chain_bridges M d).2.1 i G t j

lemma expCost_eq_mc (d : RandStationaryPolicy M) (i : S) (t : ℕ) :
    expCost d.toPolicy i t = ∑' j, pw (kerG d ∅) t i j * cst d j := (chain_bridges M d).2.2.1 i t

lemma passageCost_eq_mc (d : RandStationaryPolicy M) (i : S) (G : Set S) :
    passageCost d.toPolicy i G = ∑' t, ∑' j, pw (kerG d G) t i j * cst d j :=
  (chain_bridges M d).2.2.2 i G

lemma kerG_split (d : RandStationaryPolicy M) (z k j : S) :
    kerG d ∅ k j = kerG d {z} k j + (if j = z then kerG d ∅ k z else 0) := by
  unfold kerG
  by_cases h : j = z
  · subst h; simp
  · simp [h]

lemma kerG_sum_le (d : RandStationaryPolicy M) (k : S) : ∑' j, kerG d ∅ k j ≤ 1 := by
  simp only [kerG, Set.mem_empty_iff_false, if_false]
  rw [ENNReal.tsum_comm]
  calc ∑' a, ∑' j, d.dist k a * M.P k a j = ∑' a, d.dist k a * ∑' j, M.P k a j := by
        simp_rw [ENNReal.tsum_mul_left]
    _ = ∑ a ∈ M.A k, d.dist k a * ∑' j, M.P k a j := by
        rw [tsum_eq_sum]
        intro a ha; simp [d.dist_supp k a ha]
    _ = ∑ a ∈ M.A k, d.dist k a := by
        refine Finset.sum_congr rfl (fun a ha => ?_)
        rw [M.P_sum k a ha, mul_one]
    _ = 1 := d.dist_sum k
    _ ≤ 1 := le_rfl

lemma pw_sum_le (d : RandStationaryPolicy M) : ∀ t i, ∑' j, pw (kerG d ∅) t i j ≤ 1 := by
  intro t
  induction t with
  | zero => intro i; simp [pw]
  | succ t ih =>
    intro i
    simp only [pw]
    rw [ENNReal.tsum_comm]
    calc ∑' k, ∑' j, pw (kerG d ∅) t i k * kerG d ∅ k j
        = ∑' k, pw (kerG d ∅) t i k * ∑' j, kerG d ∅ k j := by simp_rw [ENNReal.tsum_mul_left]
      _ ≤ ∑' k, pw (kerG d ∅) t i k * 1 := by
          gcongr with k; exact kerG_sum_le d k
      _ ≤ 1 := by simpa using ih i

lemma pw_le_one (d : RandStationaryPolicy M) (t : ℕ) (i j : S) : pw (kerG d ∅) t i j ≤ 1 :=
  le_trans (ENNReal.le_tsum j) (pw_sum_le d t i)

lemma pw_decomp (d : RandStationaryPolicy M) (z : S) : ∀ t i j,
    pw (kerG d ∅) t i j = pw (kerG d {z}) t i j +
      ∑ s ∈ Finset.range t, pw (kerG d ∅) (s+1) i z * pw (kerG d {z}) (t - 1 - s) z j := by
  intro t
  induction t with
  | zero => intro i j; simp [pw]
  | succ t ih =>
    intro i j
    have e1 : pw (kerG d ∅) (t+1) i j = ∑' k, pw (kerG d ∅) t i k * kerG d {z} k j +
        (if j = z then pw (kerG d ∅) (t+1) i z else 0) := by
      simp only [pw]
      simp_rw [kerG_split d z _ j, mul_add]
      rw [ENNReal.tsum_add]
      congr 1
      by_cases h : j = z
      · subst h; simp
      · simp [h]
    rw [e1]
    simp_rw [ih]
    simp_rw [add_mul, Finset.sum_mul]
    rw [ENNReal.tsum_add, Finset.sum_range_succ, Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
    have e2 : ∀ s ∈ Finset.range t, ∑' k, pw (kerG d ∅) (s+1) i z * pw (kerG d {z}) (t - 1 - s) z k
        * kerG d {z} k j = pw (kerG d ∅) (s+1) i z * pw (kerG d {z}) (t + 1 - 1 - s) z j := by
      intro s hs
      have hs' : t + 1 - 1 - s = (t - 1 - s) + 1 := by
        have := Finset.mem_range.1 hs; omega
      rw [hs']
      simp only [pw]
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr (fun k => ?_); ring
    rw [Finset.sum_congr rfl e2]
    have e3 : (if j = z then pw (kerG d ∅) (t+1) i z else 0) =
        pw (kerG d ∅) (t+1) i z * pw (kerG d {z}) (t + 1 - 1 - t) z j := by
      simp only [Nat.add_sub_cancel, Nat.sub_self, pw]
      by_cases h : z = j
      · subst h; simp
      · simp [h, Ne.symm h]
    rw [e3]
    simp only [pw]
    ring

lemma expCost_le_mc (d : RandStationaryPolicy M) (z i : S) (t : ℕ) :
    expCost d.toPolicy i t ≤ (∑' j, pw (kerG d {z}) t i j * cst d j) + passageCost d.toPolicy z {z} := by
  rw [expCost_eq_mc]
  simp_rw [pw_decomp d z t i, add_mul, Finset.sum_mul]
  rw [ENNReal.tsum_add, Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  gcongr
  rw [passageCost_eq_mc]
  calc ∑ s ∈ Finset.range t, ∑' j, pw (kerG d ∅) (s+1) i z * pw (kerG d {z}) (t - 1 - s) z j * cst d j
      ≤ ∑ s ∈ Finset.range t, ∑' j, pw (kerG d {z}) (t - 1 - s) z j * cst d j := by
        gcongr with s hs j
        exact mul_le_of_le_one_left (zero_le) (pw_le_one d _ _ _)
    _ = ∑ u ∈ Finset.range t, ∑' j, pw (kerG d {z}) u z j * cst d j := by
        exact Finset.sum_range_reflect (fun u => ∑' j, pw (kerG d {z}) u z j * cst d j) t
    _ ≤ ∑' u, ∑' j, pw (kerG d {z}) u z j * cst d j := ENNReal.sum_le_tsum _

lemma expCost_z_le (d : RandStationaryPolicy M) (z : S) (t : ℕ) :
    expCost d.toPolicy z t ≤ 2 * passageCost d.toPolicy z {z} := by
  refine (expCost_le_mc d z z t).trans ?_
  rw [two_mul]
  gcongr
  rw [passageCost_eq_mc]
  exact ENNReal.le_tsum (f := fun t => ∑' j, pw (kerG d {z}) t z j * cst d j) t

lemma avgCost_z_le (d : RandStationaryPolicy M) (z : S) :
    avgCost d.toPolicy z ≤ 2 * passageCost d.toPolicy z {z} := by
  unfold avgCost
  refine limsup_le_of_le (by isBoundedDefault) (eventually_atTop.2 ⟨1, fun n hn => ?_⟩)
  apply ENNReal.div_le_of_le_mul
  unfold horizonCost
  calc ∑ t ∈ Finset.range n, expCost d.toPolicy z t ≤ ∑ t ∈ Finset.range n, 2 * passageCost d.toPolicy z {z} :=
        Finset.sum_le_sum (fun t _ => expCost_z_le d z t)
    _ = 2 * passageCost d.toPolicy z {z} * n := by simp [mul_comm]

lemma one_sub_ofReal' {α : ℝ} (hα0 : 0 < α) : 1 - ENNReal.ofReal α = ENNReal.ofReal (1 - α) := by
  rw [ENNReal.ofReal_sub 1 hα0.le, ENNReal.ofReal_one]

lemma valueFn_le_of_sen2 (z : S) (Mf : S → ℝ) (hM2 : SEN2 M z Mf) (α : ℝ) (h0 : 0 < α) (h1 : α < 1)
    (hz : valueFn M α z ≠ ⊤) (j : S) : valueFn M α j ≤ valueFn M α z + ENNReal.ofReal (Mf j) := by
  have h := hM2.2 α h0 h1 j
  unfold relValue at h
  by_contra hlt
  push_neg at hlt
  rcases ne_or_eq (valueFn M α j) ⊤ with hj | hj
  · rw [← EReal.coe_ennreal_toReal hj, ← EReal.coe_ennreal_toReal hz, ← EReal.coe_sub,
      EReal.coe_le_coe_iff] at h
    have := (ENNReal.toReal_lt_toReal (ENNReal.add_ne_top.2 ⟨hz, ENNReal.ofReal_ne_top⟩) hj).2 hlt
    rw [ENNReal.toReal_add hz ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (hM2.1 j)] at this
    linarith
  · rw [hj, ← EReal.coe_ennreal_toReal hz] at h
    simp at h

lemma relValue_eq_coe (z : S) (α : ℝ) (k : S) (hk : valueFn M α k ≠ ⊤) (hz : valueFn M α z ≠ ⊤) :
    relValue M z α k = (((valueFn M α k).toReal - (valueFn M α z).toReal : ℝ) : EReal) := by
  unfold relValue
  rw [← EReal.coe_ennreal_toReal hk, ← EReal.coe_ennreal_toReal hz, ← EReal.coe_sub]

lemma histProb_eq_disc (θ : SennottDP.Discounted.Policy M) (i : S) : ∀ n s as,
    histProb θ i n s as = SennottDP.Discounted.histProb M θ i n s as := by
  intro n
  induction n with
  | zero => intro s as; rfl
  | succ n ih =>
    intro s as
    simp only [histProb, SennottDP.Discounted.histProb, ih]

lemma expCost_eq_disc (θ : SennottDP.Discounted.Policy M) (i : S) (t : ℕ) :
    expCost θ i t = SennottDP.Discounted.expCost M θ i t := by
  unfold expCost SennottDP.Discounted.expCost stepCost
  simp_rw [histProb_eq_disc]

lemma valueFn_eq_disc (α : ℝ) (i : S) :
    valueFn M α i = SennottDP.Discounted.valueFn M α.toNNReal i := by
  unfold valueFn SennottDP.Discounted.valueFn discCost SennottDP.Discounted.discountedCost
  simp_rw [expCost_eq_disc]
  rfl

/-- The discount optimality equation gives `V_α(i) ≥ B + α inf_k V_α(k)` when every action at
`i` costs at least `B`. -/
lemma valueFn_ge_doe (α : ℝ) (h0 : 0 < α) (h1 : α < 1) (i : S) (B : ℝ≥0∞)
    (hB : ∀ a ∈ M.A i, B ≤ M.C i a) :
    B + ENNReal.ofReal α * (⨅ k, valueFn M α k) ≤ valueFn M α i := by
  have hα0 : (0 : ℝ≥0) < α.toNNReal := Real.toNNReal_pos.2 h0
  have hα1 : α.toNNReal < 1 := by
    rw [Real.toNNReal_lt_one]; exact h1
  have hdoe := (SennottDP.Discounted.value_function_min_solution_doe M α.toNNReal hα0 hα1).1 i
  rw [valueFn_eq_disc, hdoe]
  unfold SennottDP.Discounted.bellman
  refine Finset.le_inf' _ _ (fun a ha => ?_)
  unfold SennottDP.Discounted.bellmanQ
  have hof : ENNReal.ofReal α = ((α.toNNReal : ℝ≥0) : ℝ≥0∞) := rfl
  rw [← hof]
  gcongr
  · exact hB a ha
  · calc ⨅ k, valueFn M α k = ∑' j, M.P i a j * ⨅ k, valueFn M α k := by
          rw [ENNReal.tsum_mul_right, M.P_sum i a ha, one_mul]
      _ ≤ ∑' j, M.P i a j * SennottDP.Discounted.valueFn M α.toNNReal j := by
          gcongr with j
          rw [← valueFn_eq_disc]
          exact iInf_le _ j

/-- Abelian estimate near `α = 1` for a `z` standard policy. -/
lemma abel_near_one (d : RandStationaryPolicy M) (z : S) (hd : IsZStandard d.toPolicy z)
    (δ : ℝ≥0∞) (hδ : 0 < δ) : ∃ α0 : ℝ, 0 ≤ α0 ∧ α0 < 1 ∧ ∀ α : ℝ, α0 < α → α < 1 →
      ENNReal.ofReal (1 - α) * valueFn M α z ≤ avgCost d.toPolicy z + δ := by
  set u : ℕ → ℝ≥0∞ := fun t => expCost d.toPolicy z t
  have hu0 : u 0 ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.mul_ne_top (by norm_num) (hd z).2.ne)
    (expCost_z_le d z 0)
  have hJd : avgCost d.toPolicy z ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (by norm_num) (hd z).2.ne) (avgCost_z_le d z)
  have hab := (SennottDP.Tauberian.abelian_inequalities u hu0).2.2
  have hces : limsup (SennottDP.Tauberian.cesaroMean u) atTop = avgCost d.toPolicy z := rfl
  rw [hces] at hab
  have hlt : limsup (SennottDP.Tauberian.abelMean u) (𝓝[<] (1 : ℝ≥0)) < avgCost d.toPolicy z + δ :=
    lt_of_le_of_lt hab (ENNReal.lt_add_right hJd hδ.ne')
  have hev := eventually_lt_of_limsup_lt hlt
  obtain ⟨l, hl1, hsub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' (show (0 : ℝ≥0) < 1 by norm_num)).1 hev
  refine ⟨(l : ℝ), l.2, by exact_mod_cast hl1, fun α hα hα1 => ?_⟩
  have hα0 : 0 ≤ α := le_trans l.2 hα.le
  have hmem : α.toNNReal ∈ Set.Ioo l 1 := by
    constructor
    · rw [Real.lt_toNNReal_iff_coe_lt]; exact hα
    · rw [Real.toNNReal_lt_one]; exact hα1
  have h1 : SennottDP.Tauberian.abelMean u α.toNNReal ≤ avgCost d.toPolicy z + δ := (show _ < _ from hsub hmem).le
  refine le_trans ?_ h1
  unfold SennottDP.Tauberian.abelMean SennottDP.Tauberian.U
  have hof : ((α.toNNReal : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal α := rfl
  have hαpos : 0 < α := lt_of_le_of_lt l.2 hα
  rw [hof, one_sub_ofReal' hαpos]
  gcongr
  exact iInf_le _ d.toPolicy

lemma ennreal_le_add_of_ereal (a b c : ℝ≥0∞) (ha : a ≠ ⊤) (hb : b ≠ ⊤)
    (h : (a : EReal) - (b : EReal) ≤ (c : EReal)) : a ≤ b + c := by
  by_cases hc : c = ⊤
  · rw [hc]; simp
  rw [← EReal.coe_ennreal_toReal ha, ← EReal.coe_ennreal_toReal hb, ← EReal.coe_ennreal_toReal hc,
    ← EReal.coe_sub, EReal.coe_le_coe_iff] at h
  rw [← ENNReal.toReal_le_toReal ha (ENNReal.add_ne_top.2 ⟨hb, hc⟩), ENNReal.toReal_add hb hc]
  linarith

lemma valueFn_mono_alpha {α β : ℝ} (h0 : 0 ≤ α) (hαβ : α ≤ β) (k : S) :
    valueFn M α k ≤ valueFn M β k := by
  unfold valueFn discCost
  refine iInf_mono (fun θ => ENNReal.tsum_le_tsum (fun t => ?_))
  gcongr

lemma valueFn_ne_top_of_sen1 (z : S) (h : SEN1 M z) (α : ℝ) (h0 : 0 < α) (h1 : α < 1) :
    valueFn M α z ≠ ⊤ := by
  obtain ⟨B, hB⟩ := h
  have hb := hB α h0 h1
  intro htop
  rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by linarith)).ne'] at hb
  exact ENNReal.coe_ne_top (top_le_iff.1 hb)

lemma posRec_of_standard' (d : RandStationaryPolicy M) (z : S) (hd : IsZStandard d.toPolicy z) :
    PosRecurrent d.toPolicy z := by
  have hm := (hd z).1
  have hh1 : hitProb d.toPolicy z {z} = 1 := by
    by_contra hne; rw [meanPassage, if_neg hne] at hm; exact lt_irrefl _ hm
  exact ⟨hh1, hm⟩

/-- (SEN3) holds under the (BOR) assumptions (proof of Theorem 7.5.6, p. 146). -/
theorem sen3_of_bor_R (z : S) (d : RandStationaryPolicy M) (ε : ℝ) (hBOR : BORAssumptions M z d ε) :
    ∃ L : ℝ, SEN3 M z L := by
  obtain ⟨hd, ⟨hε, hDfin⟩, hB3⟩ := hBOR
  set Jd := avgCost d.toPolicy z
  set Dset := lowCostSet M (Jd + ENNReal.ofReal ε)
  set δ := ENNReal.ofReal (ε / 2)
  have hδ : 0 < δ := ENNReal.ofReal_pos.2 (by linarith)
  have hδδ : δ + δ = ENNReal.ofReal ε := by
    rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; congr 1; ring
  obtain ⟨α0, hα00, hα01, habel⟩ := abel_near_one d z hd δ hδ
  set α1 := max α0 (1/2)
  have hα1pos : 0 < α1 := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hα1lt : α1 < 1 := max_lt hα01 (by norm_num)
  obtain ⟨hS1, Mf, hM2⟩ := sen12_of_standard M z ⟨d, hd⟩
  have hVz : ∀ α, 0 < α → α < 1 → valueFn M α z ≠ ⊤ := fun α h0 h1 => valueFn_ne_top_of_sen1 z hS1 α h0 h1
  -- costs from `z` to the states of `D`
  have hck : ∀ k ∈ Dset, ∃ ck : ℝ≥0∞, ck ≠ ⊤ ∧
      ∀ α, 0 < α → α < 1 → valueFn M α z ≤ valueFn M α k + ck := by
    intro k hk
    by_cases hkz : k = z
    · exact ⟨0, by simp, fun α _ _ => by rw [hkz, add_zero]⟩
    obtain ⟨θ, hθ⟩ : ∃ θ : SennottDP.Discounted.Policy M, InRStar θ z {k} := by
      by_cases hkR : k ∈ recClass M d z
      · have hP := passage_finite_of_leads M d z k hkz (posRec_of_standard' d z hd) hkR.1
        exact ⟨d.toPolicy, hP.1, hP.2 (hd z).2 (fun n => ne_top_of_le_ne_top
          (ENNReal.mul_ne_top (by norm_num) (hd z).2.ne) (expCost_z_le d z n))⟩
      · exact hB3 k ⟨hk, hkR⟩
    refine ⟨passageCost θ z {k}, hθ.2.ne, fun α h0 h1 => ?_⟩
    have hVk : valueFn M α k < ⊤ := lt_of_le_of_lt (valueFn_le_of_sen2 z Mf hM2 α h0 h1 (hVz α h0 h1) k)
      (ENNReal.add_lt_top.2 ⟨lt_top_iff_ne_top.2 (hVz α h0 h1), ENNReal.ofReal_lt_top⟩)
    have hrel := (relValue_le_passageCost M k).1 α h0 h1 hVk z (Ne.symm hkz) θ hθ
    exact ennreal_le_add_of_ereal _ _ _ (hVz α h0 h1) hVk.ne hrel
  choose! ck hckfin hckle using hck
  set L1 := ∑ k ∈ hDfin.toFinset, (ck k).toReal + ε / 2
  set L2 := (valueFn M α1 z).toReal
  have hL1 : 0 ≤ L1 := by
    have : 0 ≤ ∑ k ∈ hDfin.toFinset, (ck k).toReal := Finset.sum_nonneg (fun _ _ => ENNReal.toReal_nonneg)
    have hL1def : L1 = ∑ k ∈ hDfin.toFinset, (ck k).toReal + ε / 2 := rfl
    linarith
  have hL2 : 0 ≤ L2 := ENNReal.toReal_nonneg
  refine ⟨L1 + L2, by linarith, fun α h0 h1 i => ?_⟩
  by_cases hVi : valueFn M α i = ⊤
  · unfold relValue
    rw [hVi, ← EReal.coe_ennreal_toReal (hVz α h0 h1)]
    simp
  rw [relValue_eq_coe z α i hVi (hVz α h0 h1), EReal.coe_le_coe_iff]
  by_cases hαα : α ≤ α1
  · have hmono := valueFn_mono_alpha (M := M) h0.le hαα z
    have : (valueFn M α z).toReal ≤ L2 :=
      ENNReal.toReal_mono (hVz α1 hα1pos hα1lt) hmono
    have : 0 ≤ (valueFn M α i).toReal := ENNReal.toReal_nonneg
    linarith
  · push_neg at hαα
    set m := ⨅ k, valueFn M α k
    have hm : m ≤ valueFn M α z := iInf_le _ z
    have hmfin : m ≠ ⊤ := ne_top_of_le_ne_top (hVz α h0 h1) hm
    have hab := habel α (lt_of_le_of_lt (le_max_left _ _) hαα) h1
    have hfar : ∀ k, k ∉ Dset → m + δ ≤ valueFn M α k := by
      intro k hk
      have hB : ∀ a ∈ M.A k, Jd + ENNReal.ofReal ε ≤ M.C k a := by
        intro a ha
        by_contra hlt
        push_neg at hlt
        exact hk ⟨a, ha, hlt.le⟩
      refine le_trans ?_ (valueFn_ge_doe α h0 h1 k _ hB)
      have hsplit : m = ENNReal.ofReal (1 - α) * m + ENNReal.ofReal α * m := by
        rw [← add_mul, ← ENNReal.ofReal_add (by linarith) h0.le, sub_add_cancel, ENNReal.ofReal_one,
          one_mul]
      calc m + δ = ENNReal.ofReal (1 - α) * m + ENNReal.ofReal α * m + δ := by rw [← hsplit]
        _ ≤ (Jd + δ) + ENNReal.ofReal α * m + δ := by
            gcongr
            exact le_trans (by gcongr) hab
        _ = Jd + (δ + δ) + ENNReal.ofReal α * m := by ring
        _ = _ := by rw [hδδ]
    have hnear : ∃ k ∈ Dset, valueFn M α k ≤ m + δ := by
      by_contra hno
      push_neg at hno
      have hall : ∀ k, m + δ ≤ valueFn M α k := by
        intro k
        by_cases hk : k ∈ Dset
        · exact (hno k hk).le
        · exact hfar k hk
      have : m + δ ≤ m := le_iInf hall
      exact absurd this (not_le.2 (ENNReal.lt_add_right hmfin hδ.ne'))
    obtain ⟨k, hk, hkm⟩ := hnear
    have hchain : valueFn M α z ≤ valueFn M α i + δ + ck k := by
      calc valueFn M α z ≤ valueFn M α k + ck k := hckle k hk α h0 h1
        _ ≤ m + δ + ck k := by gcongr
        _ ≤ valueFn M α i + δ + ck k := by gcongr; exact iInf_le _ i
    have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2
      ⟨hVi, ENNReal.ofReal_ne_top⟩, hckfin k hk⟩) hchain
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨hVi, ENNReal.ofReal_ne_top⟩) (hckfin k hk),
      ENNReal.toReal_add hVi ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by linarith)] at hreal
    have hsum : (ck k).toReal ≤ ∑ k ∈ hDfin.toFinset, (ck k).toReal :=
      Finset.single_le_sum (f := fun k => (ck k).toReal) (fun _ _ => ENNReal.toReal_nonneg)
        (hDfin.mem_toFinset.2 hk)
    have hL1def : L1 = ∑ k ∈ hDfin.toFinset, (ck k).toReal + ε / 2 := rfl
    linarith

theorem sen_of_bor_R (z : S) (d : RandStationaryPolicy M) (ε : ℝ) (hBOR : BORAssumptions M z d ε) :
    ∃ Mf : S → ℝ, ∃ L : ℝ, SENWith M z Mf L := by
  obtain ⟨L, hL⟩ := sen3_of_bor_R z d ε hBOR
  obtain ⟨hS1, Mf, hM2⟩ := sen12_of_standard M z ⟨d, hBOR.1⟩
  exact ⟨Mf, L, hS1, hM2, hL⟩

end Aux

end SennottDP.BOR

open SennottDP.BOR in
theorem solution {S Act : Type} [Countable S] (M : SennottDP.Discounted.MDC S Act) (z : S)
    (d : RandStationaryPolicy M) (ε : ℝ) (hBOR : BORAssumptions M z d ε) :
    ∃ Mf : S → ℝ, ∃ L : ℝ, SENWith M z Mf L :=
  sen_of_bor_R z d ε hBOR
