-- Prove2me | solution 1 for AutobidInapprox.proposition_2_4_existence_reserves
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T04:50:52.147042+00:00
-- url     : https://prove2.me/submissions/abd66137-6f49-47f2-947d-83cbe2ccd382

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model
import Theorems.hex_f8.hex_a6.Thm_FanGlicksberg_kakutani_fan_glicksberg

noncomputable section
open Classical
open AutobidInapprox Filter Topology

namespace P24R

variable {N S : Type} [Fintype N] [Fintype S] (I : Instance N S)

theorem continuous_fold_max (j : S) (s : Finset N) :
    Continuous (fun m : N → ℝ => s.fold max 0 (fun i' => m i' * I.val i' j)) := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp only [Finset.fold_insert ha]
    exact ((continuous_apply a).mul continuous_const).max ih

theorem continuous_price (i : N) (j : S) : Continuous (fun m : N → ℝ => I.price m i j) := by
  unfold Instance.price Instance.highestOther Instance.bid
  exact continuous_const.max (continuous_fold_max I j _)

/-- Clamping to `[1, M]`. -/
def clampM (M t : ℝ) : ℝ := max 1 (min M t)

/-- Surplus of autobidder `i`. -/
def surplus (m : N → ℝ) (x : N → S → ℝ) (i : N) : ℝ :=
  ∑ j, x i j * I.val i j - ∑ j, x i j * I.price m i j

def F (z : (N → ℝ) × (N → S → ℝ)) : N → ℝ := fun i => clampM I.M (z.1 i + surplus I z.1 z.2 i)

theorem continuous_F : Continuous (F I) := by
  apply continuous_pi; intro i
  unfold F clampM surplus
  have hp : ∀ j, Continuous fun z : (N → ℝ) × (N → S → ℝ) => I.price z.1 i j :=
    fun j => (continuous_price I i j).comp continuous_fst
  fun_prop

/-- Allocations giving items only to highest bidders clearing the reserve; an item may stay partly
unsold only when no bid exceeds its positive reserve. -/
def Xset (m : N → ℝ) : Set (N → S → ℝ) :=
  {x | (∀ i j, 0 ≤ x i j) ∧ (∀ j, ∑ i, x i j ≤ 1) ∧
    (∀ i j, 0 < x i j → I.IsTopBid m i j ∧ I.reserve j ≤ I.bid m i j) ∧
    (∀ j, ∑ i, x i j < 1 → 0 < I.reserve j ∧ ∀ k, I.bid m k j ≤ I.reserve j)}

def Kset : Set ((N → ℝ) × (N → S → ℝ)) :=
  {z | (∀ i, 1 ≤ z.1 i ∧ z.1 i ≤ I.M) ∧ (∀ i j, 0 ≤ z.2 i j) ∧ ∀ j, ∑ i, z.2 i j ≤ 1}

def Phi (z : (N → ℝ) × (N → S → ℝ)) : Set ((N → ℝ) × (N → S → ℝ)) :=
  ({F I z} : Set (N → ℝ)) ×ˢ Xset I z.1

theorem clampM_mem (hM : 1 ≤ I.M) (t : ℝ) : 1 ≤ clampM I.M t ∧ clampM I.M t ≤ I.M := by
  unfold clampM
  exact ⟨le_max_left _ _, max_le hM (min_le_left _ _)⟩

theorem x_le_one {x : N → S → ℝ} (h0 : ∀ i j, 0 ≤ x i j) (h1 : ∀ j, ∑ i, x i j ≤ 1)
    (i : N) (j : S) : x i j ≤ 1 :=
  le_trans (Finset.single_le_sum (fun i _ => h0 i j) (Finset.mem_univ i)) (h1 j)

theorem isClosed_Kset : IsClosed (Kset I) := by
  have h1 : IsClosed {z : (N → ℝ) × (N → S → ℝ) | ∀ i, 1 ≤ z.1 i ∧ z.1 i ≤ I.M} := by
    simp only [Set.setOf_forall]
    refine isClosed_iInter fun i => ?_
    exact (isClosed_le continuous_const ((continuous_apply i).comp continuous_fst)).inter
      (isClosed_le ((continuous_apply i).comp continuous_fst) continuous_const)
  have h2 : IsClosed {z : (N → ℝ) × (N → S → ℝ) | ∀ i j, 0 ≤ z.2 i j} := by
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_le continuous_const
        ((continuous_apply j).comp ((continuous_apply i).comp continuous_snd))
  have h3 : IsClosed {z : (N → ℝ) × (N → S → ℝ) | ∀ j, ∑ i, z.2 i j ≤ 1} := by
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun j => isClosed_le
      (continuous_finsetSum _ fun i _ =>
        (continuous_apply j).comp ((continuous_apply i).comp continuous_snd)) continuous_const
  have : Kset I = {z : (N → ℝ) × (N → S → ℝ) | ∀ i, 1 ≤ z.1 i ∧ z.1 i ≤ I.M} ∩
      ({z | ∀ i j, 0 ≤ z.2 i j} ∩ {z | ∀ j, ∑ i, z.2 i j ≤ 1}) := by
    ext z; simp [Kset]
  rw [this]; exact h1.inter (h2.inter h3)

theorem isCompact_Kset : IsCompact (Kset I) := by
  have hc : IsCompact ((Set.univ.pi fun _ : N => Set.Icc (1 : ℝ) I.M) ×ˢ
      (Set.univ.pi fun _ : N => Set.univ.pi fun _ : S => Set.Icc (0 : ℝ) 1)) :=
    (isCompact_univ_pi fun _ => isCompact_Icc).prod
      (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc)
  refine hc.of_isClosed_subset (isClosed_Kset I) ?_
  rintro ⟨m, x⟩ ⟨hm, h0, h1⟩
  refine ⟨fun i _ => hm i, fun i _ j _ => ⟨h0 i j, x_le_one h0 h1 i j⟩⟩

theorem convex_Kset : Convex ℝ (Kset I) := by
  rintro ⟨m, x⟩ ⟨hm, h0, h1⟩ ⟨m', x'⟩ ⟨hm', h0', h1'⟩ a b ha hb hab
  refine ⟨fun i => ?_, fun i j => ?_, fun j => ?_⟩
  · simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have := hm i; have := hm' i
    constructor <;> nlinarith
  · simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have := h0 i j; have := h0' i j
    positivity
  · simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have := mul_le_mul_of_nonneg_left (h1 j) ha; have := mul_le_mul_of_nonneg_left (h1' j) hb
    linarith

theorem convex_Xset (m : N → ℝ) : Convex ℝ (Xset I m) := by
  rintro x ⟨h0, h1, ht, hu⟩ x' ⟨h0', h1', ht', hu'⟩ a b ha hb hab
  refine ⟨fun i j => ?_, fun j => ?_, fun i j hpos => ?_, fun j hlt => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have := h0 i j; have := h0' i j; positivity
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have := mul_le_mul_of_nonneg_left (h1 j) ha; have := mul_le_mul_of_nonneg_left (h1' j) hb
    linarith
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hpos
    by_cases hx : 0 < x i j
    · exact ht i j hx
    · by_cases hx' : 0 < x' i j
      · exact ht' i j hx'
      · push_neg at hx hx'
        nlinarith [mul_nonneg ha (h0 i j), mul_nonneg hb (h0' i j)]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hlt
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hlt
    by_cases hx : ∑ i, x i j < 1
    · exact hu j hx
    · by_cases hx' : ∑ i, x' i j < 1
      · exact hu' j hx'
      · push_neg at hx hx'
        exfalso
        have := mul_le_mul_of_nonneg_left hx ha; have := mul_le_mul_of_nonneg_left hx' hb
        linarith

theorem isClosed_imp {P : Prop} (f : (N → S → ℝ) → ℝ) (hf : Continuous f) (c : ℝ) :
    IsClosed {x : N → S → ℝ | f x < c → P} := by
  by_cases h : P
  · simp [h]
  · have : {x : N → S → ℝ | f x < c → P} = {x | c ≤ f x} := by
      ext x; simp only [Set.mem_setOf_eq]; constructor
      · intro hx; by_contra hc; push_neg at hc; exact h (hx hc)
      · intro hx hc; linarith
    rw [this]; exact isClosed_le continuous_const hf

theorem isClosed_Xset (m : N → ℝ) : IsClosed (Xset I m) := by
  have : Xset I m = {x : N → S → ℝ | ∀ i j, 0 ≤ x i j} ∩ ({x | ∀ j, ∑ i, x i j ≤ 1} ∩
      ((⋂ i, ⋂ j, {x | 0 < x i j → I.IsTopBid m i j ∧ I.reserve j ≤ I.bid m i j}) ∩
      ⋂ j, {x | ∑ i, x i j < 1 → 0 < I.reserve j ∧ ∀ k, I.bid m k j ≤ I.reserve j})) := by
    ext x; simp [Xset]
  rw [this]
  refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter
    (isClosed_iInter fun i => isClosed_iInter fun j => ?_) (isClosed_iInter fun j => ?_)))
  · simp only [Set.setOf_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_le continuous_const ((continuous_apply j).comp (continuous_apply i))
  · simp only [Set.setOf_forall]
    exact isClosed_iInter fun j => isClosed_le
      (continuous_finsetSum _ fun i _ => (continuous_apply j).comp (continuous_apply i))
      continuous_const
  · have := isClosed_imp (P := ¬ (I.IsTopBid m i j ∧ I.reserve j ≤ I.bid m i j))
      (fun x : N → S → ℝ => -x i j) (by fun_prop) 0
    by_cases h : I.IsTopBid m i j ∧ I.reserve j ≤ I.bid m i j
    · simp [h]
    · have e : {x : N → S → ℝ | 0 < x i j → I.IsTopBid m i j ∧ I.reserve j ≤ I.bid m i j} =
          {x | x i j ≤ 0} := by
        ext x; simp only [Set.mem_setOf_eq]; constructor
        · intro hx; by_contra hc; push_neg at hc; exact h (hx hc)
        · intro hx hc; linarith
      rw [e]; exact isClosed_le ((continuous_apply j).comp (continuous_apply i)) continuous_const
  · exact isClosed_imp (fun x : N → S → ℝ => ∑ i, x i j) (by fun_prop) 1

theorem Xset_nonempty [Nonempty N] (hr : ∀ j, 0 ≤ I.reserve j) (m : N → ℝ)
    (hm : ∀ i, 0 ≤ m i) (hv : ∀ i j, 0 ≤ I.val i j) : (Xset I m).Nonempty := by
  have hmax : ∀ j : S, ∃ i ∈ (Finset.univ : Finset N), ∀ i' ∈ (Finset.univ : Finset N),
      I.bid m i' j ≤ I.bid m i j := fun j =>
    Finset.exists_max_image Finset.univ (fun i => I.bid m i j) Finset.univ_nonempty
  choose g _ hg using hmax
  -- sell item `j` iff the top bid clears the reserve or the reserve is zero
  let sell : S → Prop := fun j => I.reserve j < I.bid m (g j) j ∨ I.reserve j = 0
  refine ⟨fun i j => if i = g j ∧ sell j then 1 else 0, fun i j => by dsimp only; split_ifs <;> norm_num,
    fun j => ?_, fun i j hpos => ?_, fun j hlt => ?_⟩
  · by_cases hs : sell j
    · simp [hs]
    · simp [hs]
  · have hij : i = g j ∧ sell j := by by_contra h; simp [h] at hpos
    obtain ⟨rfl, hs⟩ := hij
    refine ⟨fun i' => hg j i' (Finset.mem_univ _), ?_⟩
    rcases hs with hs | hs
    · exact hs.le
    · rw [hs]; exact mul_nonneg (hm _) (hv _ _)
  · have hs : ¬ sell j := by
      intro hs; simp [hs] at hlt
    simp only [sell, not_or, not_lt] at hs
    exact ⟨lt_of_le_of_ne (hr j) (Ne.symm hs.2), fun k => le_trans (hg j k (Finset.mem_univ _)) hs.1⟩

theorem Phi_sub (hM : 1 ≤ I.M) (z : (N → ℝ) × (N → S → ℝ)) : Phi I z ⊆ Kset I := by
  rintro ⟨m', x'⟩ ⟨hm', h0, h1, _⟩
  simp only [Set.mem_singleton_iff] at hm'
  refine ⟨fun i => ?_, h0, h1⟩
  rw [hm']; exact clampM_mem I hM _

theorem Phi_uhc (hM : 1 ≤ I.M) : UpperHemicontinuousOn (Phi I) (Kset I) := by
  intro z₀ _
  apply UpperHemicontinuousAt.upperHemicontinuousWithinAt
  apply UpperHemicontinuousAt.of_sequences (isCompact_Kset I).isSeqCompact
    (Eventually.of_forall fun z => Phi_sub I hM z)
  intro z hz w hw w₀ hw₀
  have hb : ∀ k : N, ∀ j : S, Tendsto (fun n => I.bid (z n).1 k j) atTop (𝓝 (I.bid z₀.1 k j)) := by
    intro k j
    unfold Instance.bid
    exact ((((continuous_apply k).comp continuous_fst).mul continuous_const).tendsto _).comp hz
  have hxt : ∀ i j, Tendsto (fun n => (w n).2 i j) atTop (𝓝 (w₀.2 i j)) := fun i j =>
    ((show Continuous fun z : (N → ℝ) × (N → S → ℝ) => z.2 i j by fun_prop).tendsto _).comp hw₀
  have hst : ∀ j, Tendsto (fun n => ∑ i, (w n).2 i j) atTop (𝓝 (∑ i, w₀.2 i j)) := fun j =>
    ((show Continuous fun z : (N → ℝ) × (N → S → ℝ) => ∑ i, z.2 i j by fun_prop).tendsto _).comp hw₀
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- first component
    show w₀.1 ∈ ({F I z₀} : Set (N → ℝ))
    rw [Set.mem_singleton_iff]
    have h1 : Tendsto (fun n => (w n).1) atTop (𝓝 w₀.1) := (continuous_fst.tendsto _).comp hw₀
    have h2 : Tendsto (fun n => (w n).1) atTop (𝓝 (F I z₀)) := by
      have : (fun n => (w n).1) = fun n => F I (z n) := by
        funext n; exact Set.mem_singleton_iff.1 (hw n).1
      rw [this]; exact ((continuous_F I).tendsto _).comp hz
    exact tendsto_nhds_unique h1 h2
  · intro i j
    exact ge_of_tendsto' (hxt i j) fun n => (hw n).2.1 i j
  · intro j
    exact le_of_tendsto' (hst j) fun n => (hw n).2.2.1 j
  · intro i j hpos
    have hev : ∀ᶠ n in atTop, 0 < (w n).2 i j := (hxt i j).eventually (lt_mem_nhds hpos)
    refine ⟨fun i' => le_of_tendsto_of_tendsto (hb i' j) (hb i j)
      (hev.mono fun n hn => ((hw n).2.2.2.1 i j hn).1 i'), ?_⟩
    exact ge_of_tendsto (hb i j) (hev.mono fun n hn => ((hw n).2.2.2.1 i j hn).2)
  · intro j hlt
    have hev : ∀ᶠ n in atTop, ∑ i, (w n).2 i j < 1 := (hst j).eventually (gt_mem_nhds hlt)
    have hev2 := hev.mono fun n hn => (hw n).2.2.2.2 j hn
    obtain ⟨n, hn⟩ := hev2.exists
    refine ⟨hn.1, fun k => ?_⟩
    exact le_of_tendsto (hb k j) (hev2.mono fun n hn => hn.2 k)

theorem eff_eq (hr : ∀ j, 0 ≤ I.reserve j) (hsig : ∀ i j, I.signal i j = 0) (i : N) (j : S) :
    I.effReserve i j = I.reserve j := by
  unfold Instance.effReserve; rw [hsig i j]; exact max_eq_left (hr j)

theorem price_le_bid (hr : ∀ j, 0 ≤ I.reserve j) (hsig : ∀ i j, I.signal i j = 0)
    (hv0 : ∀ i j, 0 ≤ I.val i j) (m : N → ℝ) (i : N) (hm : 0 ≤ m i) (j : S)
    (ht : I.IsTopBid m i j) (hres : I.reserve j ≤ I.bid m i j) :
    I.price m i j ≤ m i * I.val i j := by
  unfold Instance.price
  rw [eff_eq I hr hsig]
  refine max_le hres ?_
  unfold Instance.highestOther
  exact (Finset.fold_max_le _).2 ⟨mul_nonneg hm (hv0 i j), fun i' _ => ht i'⟩

theorem pay_le (hr : ∀ j, 0 ≤ I.reserve j) (hsig : ∀ i j, I.signal i j = 0)
    (hv0 : ∀ i j, 0 ≤ I.val i j) (m : N → ℝ) (x : N → S → ℝ)
    (i : N) (hm : 0 ≤ m i) (hx : x ∈ Xset I m) :
    ∑ j, x i j * I.price m i j ≤ m i * ∑ j, x i j * I.val i j := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rcases (hx.1 i j).lt_or_eq with h | h
  · calc x i j * I.price m i j ≤ x i j * (m i * I.val i j) :=
          mul_le_mul_of_nonneg_left (price_le_bid I hr hsig hv0 m i hm j (hx.2.2.1 i j h).1
            (hx.2.2.1 i j h).2) (hx.1 i j)
      _ = m i * (x i j * I.val i j) := by ring
  · rw [← h]; simp

end P24R

theorem solution {N S : Type} [Fintype N] [Fintype S]
    (I : Instance N S) (hV : I.Valid) (hsig : ∀ i j, I.signal i j = 0) :
    ∃ (m : N → ℝ) (x : N → S → ℝ), I.IsEquilibrium m x := by
  obtain ⟨hv0, hM, hr, _⟩ := hV
  have heff := P24R.eff_eq I hr hsig
  rcases isEmpty_or_nonempty N with hN | hN
  · refine ⟨fun _ => 1, fun _ _ => 0, fun i => isEmptyElim i, fun i => isEmptyElim i,
      fun i => isEmptyElim i, fun j => ⟨by simp, fun _ i => isEmptyElim i⟩, fun i => isEmptyElim i,
      fun i => isEmptyElim i⟩
  · have hKne : (P24R.Kset I).Nonempty :=
      ⟨(fun _ => 1, fun _ _ => 0), fun _ => ⟨le_rfl, hM⟩, fun _ _ => le_rfl, fun j => by simp⟩
    obtain ⟨⟨m, x⟩, hzK, hz⟩ := FanGlicksberg.kakutani_fan_glicksberg (P24R.Kset I) hKne
      (P24R.isCompact_Kset I) (P24R.convex_Kset I) (P24R.Phi I) (P24R.Phi_uhc I hM)
      (fun z _ => P24R.Phi_sub I hM z)
      (fun z hz => ⟨(P24R.F I z, (P24R.Xset_nonempty I hr z.1
          (fun i => by linarith [(hz.1 i).1]) hv0).some), rfl,
        (P24R.Xset_nonempty I hr z.1 (fun i => by linarith [(hz.1 i).1]) hv0).some_mem⟩)
      (fun z _ => (convex_singleton _).prod (P24R.convex_Xset I _))
      (fun z _ => isClosed_singleton.prod (P24R.isClosed_Xset I _))
    obtain ⟨hmF, hx⟩ := hz
    simp only [Set.mem_singleton_iff] at hmF hx
    have hmi : ∀ i, m i = P24R.clampM I.M (m i + P24R.surplus I m x i) := fun i =>
      congrFun hmF i
    have hrange : ∀ i, 1 ≤ m i ∧ m i ≤ I.M := fun i => by
      rw [hmi i]; exact P24R.clampM_mem I hM _
    have hs : ∀ i, 0 ≤ P24R.surplus I m x i ∧ (m i ≠ I.M → P24R.surplus I m x i = 0) := by
      intro i
      have hpay := P24R.pay_le I hr hsig hv0 m x i (by linarith [(hrange i).1]) hx
      have hV0 : 0 ≤ ∑ j, x i j * I.val i j :=
        Finset.sum_nonneg fun j _ => mul_nonneg (hx.1 i j) (hv0 i j)
      have hc := hmi i
      unfold P24R.clampM at hc
      set s := P24R.surplus I m x i with hsdef
      have hsurp : s = ∑ j, x i j * I.val i j - ∑ j, x i j * I.price m i j := rfl
      by_cases hlo : m i + s < 1
      · exfalso
        have : min I.M (m i + s) < 1 := lt_of_le_of_lt (min_le_right _ _) hlo
        rw [max_eq_left this.le] at hc
        have hge : (1 - m i) * ∑ j, x i j * I.val i j ≤ s := by rw [hsurp]; nlinarith
        rw [hc] at hge; simp at hge; linarith
      · push_neg at hlo
        have hmin : 1 ≤ min I.M (m i + s) := le_min hM hlo
        rw [max_eq_right hmin] at hc
        by_cases hhi : m i + s ≤ I.M
        · rw [min_eq_right hhi] at hc
          exact ⟨by linarith, fun _ => by linarith⟩
        · push_neg at hhi
          rw [min_eq_left hhi.le] at hc
          exact ⟨by linarith, fun h => absurd hc h⟩
    refine ⟨m, x, hrange, fun i j => ⟨hx.1 i j, P24R.x_le_one hx.1 hx.2.1 i j⟩,
      fun i j hpos => ⟨(hx.2.2.1 i j hpos).1, ?_⟩, fun j => ⟨hx.2.1 j, fun h i htop => ?_⟩,
      fun i => ?_, fun i hi => ?_⟩
    · rw [heff]; exact (hx.2.2.1 i j hpos).2
    · rw [heff]; exact ⟨(hx.2.2.2 j h).1, (hx.2.2.2 j h).2 i⟩
    · have := (hs i).1; unfold P24R.surplus at this; linarith
    · have := (hs i).2 hi; unfold P24R.surplus at this; linarith
