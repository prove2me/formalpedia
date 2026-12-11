-- Prove2me | solution 1 for UnknownBudgetAdwords.eq_13
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-11T14:45:23.438539+00:00
-- url     : https://prove2.me/submissions/e1f17c89-e1b7-49e4-909e-a7968eb30423

import Definitions.hex_c7.hex_64.Def_UnknownBudgetAdwords_Augment
import Definitions.hex_c6.hex_1d.Def_UnknownBudgetAdwords_Generic

open MehtaOnlineAdAllocation.MSVV
open StochasticRewardMatching.Decomposable (Seeds unitSeeds bestOf maxWithZero)
open UnknownBudgetAdwords

noncomputable section

namespace UnknownBudgetAdwords

private theorem bestOf_spec {α : Type} (score : α → ℝ) (l : List α) :
    match bestOf score l with
    | none => l = []
    | some k => k ∈ l ∧ ∀ j ∈ l, score j ≤ score k := by
  induction l with
  | nil => simp [bestOf]
  | cons a l ih =>
    cases h : bestOf score l with
    | none =>
      rw [h] at ih
      simp [bestOf, ih]
    | some b =>
      rw [h] at ih
      change b ∈ l ∧ ∀ j ∈ l, score j ≤ score b at ih
      by_cases hab : score b ≤ score a
      · simp only [bestOf, h, if_pos hab]
        refine ⟨by simp, ?_⟩
        intro j hj
        rcases List.mem_cons.mp hj with rfl | hj
        · exact le_rfl
        · exact (ih.2 j hj).trans hab
      · simp only [bestOf, h, if_neg hab]
        refine ⟨List.mem_cons_of_mem _ ih.1, ?_⟩
        intro j hj
        rcases List.mem_cons.mp hj with rfl | hj
        · exact le_of_lt (lt_of_not_ge hab)
        · exact ih.2 j hj

private theorem fChoice_spec {N : ℕ} (β : ℝ) (b : Fin N → ℝ) (Y : Seeds N)
    (R : Fin N → ℝ) {k : Fin N} (hk : fChoice β b Y R = some k) :
    (0 < R k ∧ 0 < b k) ∧
      ∀ j, 0 < R j → 0 < b j → price β b Y j ≤ price β b Y k := by
  have h := bestOf_spec (price β b Y) ((eligible b R).sort (· ≤ ·))
  rw [← fChoice, hk] at h
  simpa [eligible] using h

private theorem passes_fraction_le {N : ℕ} (β : ℝ) (b : Fin N → ℝ) (Y : Seeds N)
    (n : ℕ) (R : Fin N → ℝ) (a : ℝ) (j : Fin N) :
    fractionTo (passes β b Y n R a) a 1 j ≤ max 0 (1 - a) := by
  induction n generalizing R a with
  | zero => simp [passes, fractionTo]
  | succ n ih =>
    by_cases ha : a < 1
    · cases hk : fChoice β b Y R with
      | none => simp [passes, ha, hk, fractionTo]
      | some k =>
        let d := min (1 - a) (R k / b k)
        have hd : 0 ≤ d := le_min (by linarith)
          (div_nonneg (fChoice_spec β b Y R hk).1.1.le (fChoice_spec β b Y R hk).1.2.le)
        have hd' : d ≤ 1 - a := min_le_left _ _
        simp only [passes, ha, if_true, hk, fractionTo]
        change (if k = j then max 0 (min d (1 - a)) else 0) +
            fractionTo (passes β b Y n (Function.update R k (R k - b k * d)) (a + d))
              (a + d) 1 j ≤ max 0 (1 - a)
        have htail := ih (Function.update R k (R k - b k * d)) (a + d)
        rw [max_eq_right (by linarith : 0 ≤ 1 - (a + d))] at htail
        rw [min_eq_left hd', max_eq_right hd, max_eq_right (by linarith : 0 ≤ 1 - a)]
        split <;> linarith
    · simp [passes, ha, fractionTo]

-- A resource below the price of an affordable competitor receives no fraction of this arrival.
private theorem passes_fraction_zero {N : ℕ} (β : ℝ) (b : Fin N → ℝ) (Y : Seeds N)
    (e j : Fin N) (he : 0 < b e) (hprice : price β b Y j < price β b Y e)
    (n : ℕ) (R : Fin N → ℝ) (a : ℝ) (ha₀ : 0 ≤ a) (hR : b e ≤ R e) :
    fractionTo (passes β b Y n R a) a 1 j = 0 := by
  induction n generalizing R a with
  | zero => simp [passes, fractionTo]
  | succ n ih =>
    by_cases ha : a < 1
    · cases hk : fChoice β b Y R with
      | none => simp [passes, ha, hk, fractionTo]
      | some k =>
        have hspec := fChoice_spec β b Y R hk
        have hke := hspec.2 e (he.trans_le hR) he
        have hkj : k ≠ j := by
          rintro rfl
          exact (not_lt_of_ge hke) hprice
        let d := min (1 - a) (R k / b k)
        simp only [passes, ha, if_true, hk, fractionTo, if_neg hkj, zero_add]
        change fractionTo (passes β b Y n (Function.update R k (R k - b k * d))
          (a + d)) (a + d) 1 j = 0
        by_cases heq : k = e
        · subst k
          have hd : d = 1 - a := min_eq_left ((le_div_iff₀ he).2 (calc
            (1 - a) * b e ≤ 1 * b e := mul_le_mul_of_nonneg_right (by linarith) he.le
            _ ≤ R e := by simpa using hR))
          have : a + d = 1 := by rw [hd]; ring
          rw [this]
          cases n <;> simp [passes, fractionTo]
        · apply ih
          · have hd : 0 ≤ d := le_min (by linarith) (div_nonneg hspec.1.1.le hspec.1.2.le)
            exact add_nonneg ha₀ hd
          · simpa [Function.update_of_ne (Ne.symm heq)] using hR
    · simp [passes, ha, fractionTo]

private theorem le_maxWithZero_of_mem {x : ℝ} {l : List ℝ} (hx : x ∈ l) : x ≤ maxWithZero l := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact le_max_left _ _
    · exact le_max_of_le_right (ih hx)

private theorem prefix_succ {M : ℕ} (t : Fin M) :
    Finset.univ.filter (fun v : Fin M => v.val < t.val + 1) =
      insert t (Finset.univ.filter (fun v : Fin M => v.val < t.val)) := by
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  constructor
  · intro h
    by_cases hv : v.val < t.val
    · exact Or.inr hv
    · exact Or.inl (Fin.ext (by omega))
  · rintro (rfl | h) <;> omega

private theorem remBefore_eq {N M : ℕ} (I : Instance N M) (β : ℝ) (Y : Seeds N)
    (t : ℕ) (j : Fin N) : remBefore I β Y t j = I.budget j - fUsedBefore I β Y j t := by
  induction t with
  | zero => simp [remBefore, fUsedBefore]
  | succ t ih =>
    by_cases ht : t < M
    · let v : Fin M := ⟨t, ht⟩
      simp only [remBefore, dif_pos ht, ih]
      change I.budget j - fUsedBefore I β Y j t - I.bid j v * delta I β Y j v = _
      conv_rhs => rw [fUsedBefore, ← show v.val + 1 = t + 1 from rfl, prefix_succ,
        Finset.sum_insert (by simp : v ∉ Finset.univ.filter fun w : Fin M => w.val < v.val)]
      unfold fUsedBefore
      ring
    · have hfilter : Finset.univ.filter (fun v : Fin M => v.val < t + 1) =
          Finset.univ.filter (fun v : Fin M => v.val < t) := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have := v.isLt
        omega
      rw [remBefore, dif_neg ht, ih]
      unfold fUsedBefore
      rw [hfilter]

private theorem zAug_eq {N M : ℕ} (I : Instance N M) (β : ℝ) (Y : Seeds N) (j : Fin N) (t : ℕ) :
    zAug I β Y j t = max 0 (remBefore (augment I) β Y t j -
      maxWithZero (List.ofFn fun v : Fin M => I.bid j v)) := by
  rw [remBefore_eq]
  unfold zAug
  change max 0 (I.budget j - fUsedBefore (augment I) β Y j t) =
    max 0 (I.budget j + _ - fUsedBefore (augment I) β Y j t - _)
  congr 1
  ring

private theorem gpgChoice_spec {N : ℕ} (β : ℝ) (b : Fin N → ℝ) (Y : Seeds N)
    (S : Finset (Fin N)) :
    match gpgChoice β b Y S with
    | none => S = ∅
    | some e => e ∈ S ∧ ∀ j ∈ S, price β b Y j ≤ price β b Y e := by
  have h := bestOf_spec (price β b Y) (S.sort (· ≤ ·))
  rw [← gpgChoice] at h
  cases hk : gpgChoice β b Y S with
  | none =>
    rw [hk] at h
    have hz := congrArg List.length h
    simpa using hz
  | some e => simpa [hk] using h

private theorem assigned_eq_of_prefix {N M : ℕ} (I : Instance N M) {σ τ : Allocation N M}
    (j : Fin N) (t : ℕ) (h : ∀ v : Fin M, v.val < t → σ v = τ v) :
    assignedBefore I σ j t = assignedBefore I τ j t := by
  unfold assignedBefore
  congr 1
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hv : v.val < t <;> simp_all

private theorem assigned_succ {N M : ℕ} (I : Instance N M) (σ : Allocation N M)
    (t : Fin M) (j : Fin N) (o : Option (Fin N)) :
    assignedBefore I (Function.update σ t o) j (t.val + 1) =
      assignedBefore I σ j t.val + (if o = some j then I.bid j t else 0) := by
  have hfilter (f : Allocation N M) (s : ℕ) :
      (Finset.univ.filter fun v : Fin M => v.val < s ∧ f v = some j) =
        (Finset.univ.filter fun v : Fin M => v.val < s).filter (fun v => f v = some j) := by
    rw [Finset.filter_filter]
  unfold assignedBefore
  rw [hfilter, hfilter, prefix_succ, Finset.sum_filter, Finset.sum_insert (by simp),
    Function.update_self]
  rw [← Finset.sum_filter]
  rw [add_comm]
  congr 1
  congr 1
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hv : v.val < t.val
  · rw [Function.update_of_ne (by rintro rfl; exact (lt_irrefl _) hv)]
  · simp [hv]

private theorem gpgState_future_none {N M : ℕ} (I : Instance N M) (β : ℝ) (Y : Seeds N)
    (t : ℕ) (v : Fin M) (hv : t ≤ v.val) : (gpgState I β Y t).2 v = none := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have ht : t < M := by have := v.isLt; omega
    simp only [gpgState, dif_pos ht, gpgStep]
    split
    · exact ih (by omega)
    · change Function.update _ _ _ v = _
      rw [Function.update_of_ne]
      · exact ih (by omega)
      · intro h
        exact (by omega : v.val ≠ t) (congrArg Fin.val h)

private theorem gpgState_prefix {N M : ℕ} (I : Instance N M) (β : ℝ) (Y : Seeds N)
    {t u : ℕ} (htu : t ≤ u) (v : Fin M) (hv : v.val < t) :
    (gpgState I β Y u).2 v = (gpgState I β Y t).2 v := by
  induction u, htu using Nat.le_induction with
  | base => rfl
  | succ u htu ih =>
    by_cases hu : u < M
    · simp only [gpgState, dif_pos hu, gpgStep]
      split
      · exact ih
      · change Function.update _ _ _ v = _
        rw [Function.update_of_ne]
        · exact ih
        · intro h
          exact (by omega : v.val ≠ u) (congrArg Fin.val h)
    · simpa only [gpgState, dif_neg hu] using ih

private def localZ {N M : ℕ} (I : Instance N M) (β : ℝ) (Y : Seeds N) (j : Fin N) (t : ℕ) : ℝ :=
  max 0 (I.budget j - assignedBefore I (gpgState I β Y t).2 j t)

private theorem localZ_eq {N M : ℕ} (I : Instance N M) (β : ℝ) (Y : Seeds N) (j : Fin N)
    (t : ℕ) (ht : t ≤ M) : zGPG I β Y j t = localZ I β Y j t := by
  have h := assigned_eq_of_prefix I j t (fun v hv => gpgState_prefix I β Y ht v hv)
  unfold zGPG spend gpgAlloc localZ
  rw [h]
  rcases le_total (I.budget j) (assignedBefore I (gpgState I β Y t).2 j t) with hle | hle
  · rw [min_eq_left hle, sub_self, max_self, max_eq_left (sub_nonpos.mpr hle)]
  · rw [min_eq_right hle]

private theorem gpg_assigned_step {N M : ℕ} (I : Instance N M) (β : ℝ) (Y : Seeds N)
    (t : Fin M) (j : Fin N) :
    assignedBefore I (gpgState I β Y (t.val + 1)).2 j (t.val + 1) =
      assignedBefore I (gpgState I β Y t.val).2 j t.val +
        (if gpgChoice β (fun k => I.bid k t) Y (gpgState I β Y t.val).1 = some j
          then I.bid j t else 0) := by
  let st := gpgState I β Y t.val
  have hstate : gpgState I β Y (t.val + 1) = gpgStep I β Y st t := by
    simp [gpgState, t.isLt, st]
  rw [hstate]
  change assignedBefore I (gpgStep I β Y st t).2 j _ = _
  cases hc : gpgChoice β (fun k => I.bid k t) Y st.1 with
  | none =>
    have hnone : st.2 t = none := gpgState_future_none I β Y t.val t le_rfl
    have hupdate : Function.update st.2 t none = st.2 := by rw [← hnone, Function.update_eq_self]
    have h := assigned_succ I st.2 t j none
    rw [hupdate] at h
    simpa [gpgStep, hc] using h
  | some e =>
    simpa only [st, gpgStep, hc] using assigned_succ I st.2 t j (some e)

private theorem gpg_available_iff {N M : ℕ} (I : Instance N M) (β : ℝ) (Y : Seeds N)
    (t : ℕ) (ht : t ≤ M) (j : Fin N) :
    j ∈ (gpgState I β Y t).1 ↔ 0 < localZ I β Y j t := by
  induction t with
  | zero => simpa [gpgState, localZ, assignedBefore, lt_max_iff] using I.budget_pos j
  | succ t ih =>
    let v : Fin M := ⟨t, by omega⟩
    let st := gpgState I β Y t
    have hstate : gpgState I β Y (t + 1) = gpgStep I β Y st v := by
      simp [gpgState, show t < M from v.isLt, st, v]
    have hcurrent := ih (by omega : t ≤ M)
    have hstep := gpg_assigned_step I β Y v j
    change assignedBefore I (gpgState I β Y (t + 1)).2 j (t + 1) =
      assignedBefore I st.2 j t +
        (if gpgChoice β (fun k => I.bid k v) Y st.1 = some j then I.bid j v else 0) at hstep
    simp only [localZ, lt_max_iff, lt_irrefl, false_or, sub_pos] at hcurrent ⊢
    change j ∈ st.1 ↔ _ at hcurrent
    rw [hstate] at hstep ⊢
    cases hc : gpgChoice β (fun k => I.bid k v) Y st.1 with
    | none =>
      rw [hstep]
      simpa [gpgStep, hc] using hcurrent
    | some e =>
      have he := gpgChoice_spec β (fun k => I.bid k v) Y st.1
      rw [hc] at he
      by_cases hje : j = e
      · subst e
        simp only [gpgStep, hc]
        split
        · rename_i hexhausted
          simp [show I.budget j ≤ assignedBefore I (Function.update st.2 v (some j)) j
            (t + 1) from hexhausted]
        · rename_i hexhausted
          simp [he.1, show assignedBefore I (Function.update st.2 v (some j)) j
            (t + 1) < I.budget j from lt_of_not_ge hexhausted]
      · have hej : e ≠ j := Ne.symm hje
        simp only [hc, Option.some.injEq, if_neg hej, add_zero] at hstep
        rw [hstep, ← hcurrent]
        simp only [gpgStep, hc]
        split <;> simp [hje]

private theorem price_factor_pos {N : ℕ} (β : ℝ) (hβ : 0 < β) (Y : Seeds N)
    (j : Fin N) (hy : Y j < 1) : 0 < 1 - g β (Y j) := by
  apply sub_pos.mpr
  unfold g
  exact Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg hβ (sub_neg.mpr hy))

private theorem coupling_step {N M : ℕ} (I : Instance N M) (β : ℝ) (hβ : 0 < β)
    (Y : Seeds N) (hT : TieFree I β Y) (t : Fin M)
    (ih : ∀ j, localZ I β Y j t.val ≤ zAug I β Y j t.val) (j : Fin N) :
    localZ I β Y j (t.val + 1) ≤ zAug I β Y j (t.val + 1) := by
  let b := fun k => I.bid k t
  let R := remBefore (augment I) β Y t.val
  let S := (gpgState I β Y t.val).1
  let B := fun k => maxWithZero (List.ofFn fun v : Fin M => I.bid k v)
  let x := I.budget j - assignedBefore I (gpgState I β Y t.val).2 j t.val
  let f := fractionTo (passes β b Y N R 0) 0 1 j
  have hmax k : b k ≤ B k := le_maxWithZero_of_mem (List.mem_ofFn.mpr ⟨t, rfl⟩)
  have hRbound k (hk : k ∈ S) : b k ≤ R k := by
    have hpos := (gpg_available_iff I β Y t.val t.isLt.le k).mp hk
    have haug := hpos.trans_le (ih k)
    rw [zAug_eq, lt_max_iff] at haug
    have h := sub_pos.mp (haug.resolve_left (lt_irrefl 0))
    exact (hmax k).trans h.le
  have hRstep : zAug I β Y j (t.val + 1) = max 0 (R j - B j - b j * f) := by
    rw [zAug_eq, remBefore, dif_pos t.isLt]
    change max 0 (R j - b j * f - B j) = _
    congr 1
    ring
  rw [localZ, gpg_assigned_step, hRstep, ← sub_sub]
  change max 0 (x - (if gpgChoice β b Y S = some j then b j else 0)) ≤
    max 0 (R j - B j - b j * f)
  have hb : 0 ≤ b j := I.bid_nonneg j t
  by_cases hx : x ≤ 0
  · apply max_le (le_max_left _ _)
    apply le_max_of_le_left
    split <;> linarith
  have hxpos : 0 < x := lt_of_not_ge hx
  have hj : j ∈ S := (gpg_available_iff I β Y t.val t.isLt.le j).mpr
    (hxpos.trans_le (le_max_right _ _))
  have hxR : x ≤ R j - B j := by
    have h := ih j
    rw [localZ, zAug_eq] at h
    change max 0 x ≤ max 0 (R j - B j) at h
    have hpos : 0 < max 0 (R j - B j) := hxpos.trans_le ((le_max_right _ _).trans h)
    have hr := (lt_max_iff.mp hpos).resolve_left (lt_irrefl 0)
    rwa [max_eq_right hxpos.le, max_eq_right hr.le] at h
  by_cases hwin : gpgChoice β b Y S = some j
  · rw [if_pos hwin]
    have hf : f ≤ 1 := by simpa [f] using passes_fraction_le β b Y N R 0 j
    apply max_le_max_left
    have hmul : b j * f ≤ b j := by simpa using mul_le_mul_of_nonneg_left hf hb
    linarith
  · rw [if_neg hwin, sub_zero]
    have hmul : b j * f = 0 := by
      rcases hb.eq_or_lt with hzero | hbpos
      · rw [← hzero, zero_mul]
      have hs := gpgChoice_spec β b Y S
      cases hc : gpgChoice β b Y S with
      | none =>
        rw [hc] at hs
        simp [hs] at hj
      | some e =>
        rw [hc] at hs
        have hp : 0 < price β b Y j := mul_pos hbpos (price_factor_pos β hβ Y j (hT.1 j))
        have hpe := hp.trans_le (hs.2 j hj)
        have hbe : 0 < b e := by
          rcases (I.bid_nonneg e t).eq_or_lt with hzero | hpos
          · change 0 < b e * (1 - g β (Y e)) at hpe
            rw [← show 0 = b e from hzero, zero_mul] at hpe
            exact ((lt_irrefl 0) hpe).elim
          · exact hpos
        have hne : j ≠ e := by
          rintro rfl
          exact hwin hc
        have hlt := lt_of_le_of_ne (hs.2 j hj) (hT.2 t j e hne hbpos hbe)
        have hf : f = 0 := passes_fraction_zero β b Y e j hbe hlt N R 0 le_rfl (hRbound e hs.1)
        rw [hf, mul_zero]
    rw [hmul, sub_zero]
    exact max_le_max_left _ hxR

private theorem coupling {N M : ℕ} (I : Instance N M) (β : ℝ) (hβ : 0 < β)
    (Y : Seeds N) (hT : TieFree I β Y) (t : ℕ) (ht : t ≤ M) :
    ∀ j, localZ I β Y j t ≤ zAug I β Y j t := by
  induction t with
  | zero =>
    intro j
    simp [localZ, zAug, assignedBefore, fUsedBefore]
  | succ t ih =>
    intro j
    exact coupling_step I β hβ Y hT ⟨t, by omega⟩ (ih (by omega)) j

end UnknownBudgetAdwords

theorem solution {N M : ℕ} (I : Instance N M) (β : ℝ) (hβ : 0 < β) (Y : Seeds N)
    (_hY : unitSeeds Y) (hT : TieFree I β Y) (j : Fin N) (t : ℕ) (ht : t ≤ M) :
    zGPG I β Y j t ≤ zAug I β Y j t := by
  rw [localZ_eq I β Y j t ht]
  exact coupling I β hβ Y hT t ht j
