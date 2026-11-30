-- Prove2me | solution 1 for SPGT.S10.lemma_7_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:42:44.683886+00:00
-- url     : https://prove2.me/submissions/212d96c0-b171-44cc-8245-94ccb396ddae

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_28.hex_d7.Def_SPGT_S10
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_33.hex_51.Def_StrongPerfectGraph_Main_IsInducedPath
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_91.hex_d8.Def_SPGT_RRLib
import Theorems.hex_03.hex_f2.Thm_SPGT_Tools_lemma_3_3

set_option autoImplicit false

open StrongPerfectGraph.Main SPGT SPGT.S10 SPGT.RR

namespace SPGT.S10c
variable {V : Type*}

theorem fin3_third : ∀ (i j : Fin 3), i ≠ j → ∃ k, k ≠ i ∧ k ≠ j ∧ ∀ m, m = i ∨ m = j ∨ m = k := by
  decide

theorem fin3_meet : ∀ (i j i' j' : Fin 3), i ≠ j → i' ≠ j' → i' = i ∨ i' = j ∨ j' = i ∨ j' = j := by
  decide

theorem getD_mem {l : List V} {t : ℕ} (d : V) (h : t < l.length) : l.getD t d ∈ l := by
  rw [getD_eq_getElem' d h]; exact List.getElem_mem h

theorem getD_inj {l : List V} (hnd : l.Nodup) {s t : ℕ} (d : V) (hs : s < l.length)
    (ht : t < l.length) (h : l.getD s d = l.getD t d) : s = t := by
  rw [getD_eq_getElem' d hs, getD_eq_getElem' d ht] at h
  exact hnd.getElem_inj_iff.mp h

theorem getD_zero_of_head {l : List V} {x : V} (h : l.head? = some x) (d : V) : l.getD 0 d = x := by
  cases l with
  | nil => simp at h
  | cons y l => simpa using h

theorem getD_last_of_getLast {l : List V} {x : V} (h : l.getLast? = some x) (d : V) :
    l.getD (l.length - 1) d = x := by
  have hne : l ≠ [] := by rintro rfl; simp at h
  have hp : 0 < l.length := List.length_pos_iff.mpr hne
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at h
  rw [getD_eq_getElem' d (by omega)]
  exact Option.some_inj.mp h

theorem mem_iff_getD {l : List V} {x : V} (d : V) : x ∈ l ↔ ∃ t, t < l.length ∧ l.getD t d = x := by
  constructor
  · intro hx
    obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hx
    exact ⟨t, ht, getD_eq_getElem' d ht⟩
  · rintro ⟨t, ht, rfl⟩; exact getD_mem d ht

theorem pr_adj {G : SimpleGraph V} {R : Fin 3 → List V} {a b : Fin 3 → V} (hR : IsPrism G R)
    (ha : ∀ i, (R i).head? = some (a i)) (hb : ∀ i, (R i).getLast? = some (b i)) {i j : Fin 3}
    (hij : i ≠ j) {x y : V} (hx : x ∈ R i) (hy : y ∈ R j) :
    G.Adj x y ↔ (x = a i ∧ y = a j) ∨ (x = b i ∧ y = b j) := by
  rw [hR.2.2 i j hij x hx y hy, ha i, ha j, hb i, hb j]
  simp only [Option.some.injEq]
  constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> simp_all

theorem isInducedPath_rev {G : SimpleGraph V} {P : List V} (h : IsInducedPath G P) :
    IsInducedPath G P.reverse := by
  obtain ⟨hne, hnd, hadj⟩ := h
  refine ⟨by simpa using hne, List.nodup_reverse.mpr hnd, ?_⟩
  intro i j
  have hi := i.2; have hj := j.2
  simp only [List.length_reverse] at hi hj
  simp only [List.get_eq_getElem, List.getElem_reverse]
  have := hadj ⟨P.length - 1 - i, by omega⟩ ⟨P.length - 1 - j, by omega⟩
  simp only [List.get_eq_getElem] at this
  rw [this]; omega

theorem prism_rev {G : SimpleGraph V} {R : Fin 3 → List V} (hR : IsPrism G R) :
    IsPrism G (revP R) := by
  refine ⟨fun i => ⟨isInducedPath_rev (hR.1 i).1, by simpa [revP] using (hR.1 i).2⟩,
    fun i j hij x hx => ?_, fun i j hij x hx y hy => ?_⟩
  · simp only [revP, List.mem_reverse] at hx ⊢
    exact hR.2.1 i j hij x hx
  · simp only [revP, List.mem_reverse, List.head?_reverse, List.getLast?_reverse] at hx hy ⊢
    rw [hR.2.2 i j hij x hx y hy]; tauto

theorem pverts_rev {R : Fin 3 → List V} {v : V} : v ∈ pverts (revP R) ↔ v ∈ pverts R := by
  simp [pverts, revP]

theorem major_swap {G : SimpleGraph V} {a b : Fin 3 → V} {y : V} :
    IsMajor G b a y ↔ IsMajor G a b y := by
  unfold IsMajor Saturates; exact And.comm

theorem ihole_rot1 {H : SimpleGraph V} {c : ℕ → V} {m : ℕ} (h : IHole H c m) :
    IHole H (fun t => c (if t = 0 then m - 1 else t - 1)) m := by
  have h4 := h.four
  refine ⟨h4, fun i j hi hj hij => ?_, fun i j hi hj => ?_⟩
  · have := h.inj _ _ (by split_ifs <;> omega) (by split_ifs <;> omega) hij
    split_ifs at this <;> omega
  · rw [h.adj _ _ (by split_ifs <;> omega) (by split_ifs <;> omega)]
    split_ifs <;> omega

theorem isHole_of_IHole {H : SimpleGraph V} {c : ℕ → V} {m : ℕ} (h : IHole H c m) :
    IsHole H ((List.range m).map c) := by
  unfold StrongPerfectGraph.Main.IsHole
  refine ⟨by simpa using h.four, ?_, ?_⟩
  · refine List.Nodup.map_on ?_ (List.nodup_range)
    intro x hx y hy hxy
    exact h.inj x y (List.mem_range.mp hx) (List.mem_range.mp hy) hxy
  · intro i j
    have hi := i.2
    have hj := j.2
    simp only [List.length_map, List.length_range] at hi hj
    simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range, List.length_map,
      List.length_range]
    rw [h.adj i j hi hj, succ_mod_eq' hi, succ_mod_eq' hj]
    split_ifs <;> omega

theorem rm_get (f : ℕ → V) {m t : ℕ} (ht : t < m) : ((List.range m).map f)[t]? = some (f t) := by
  simp [ht]

theorem range_map_split (w : ℕ → V) (ℓ : ℕ) (h : 1 ≤ ℓ) :
    (List.range (ℓ + 1)).map w = w 0 :: ((List.range (ℓ - 1)).map (fun t => w (t + 1)) ++ [w ℓ]) := by
  obtain ⟨n, rfl⟩ : ∃ n, ℓ = n + 1 := ⟨ℓ - 1, by omega⟩
  rw [List.range_succ, List.range_succ_eq_map]
  simp [List.map_map, Function.comp_def]

theorem mem_dropLast_map (w : ℕ → V) (n : ℕ) {x : V}
    (hx : x ∈ ((List.range n).map (fun t => w (t + 1))).dropLast) :
    ∃ t, 1 ≤ t ∧ t + 1 ≤ n ∧ x = w t := by
  rcases n with _ | n
  · simp at hx
  · rw [List.range_succ, List.map_append, List.map_singleton, List.dropLast_concat] at hx
    simp only [List.mem_map, List.mem_range] at hx
    obtain ⟨t, ht, rfl⟩ := hx
    exact ⟨t + 1, by omega, by omega, rfl⟩

theorem mem_tail_map (w : ℕ → V) (n : ℕ) {x : V}
    (hx : x ∈ ((List.range n).map (fun t => w (t + 1))).tail) :
    ∃ t, 2 ≤ t ∧ t ≤ n ∧ x = w t := by
  rcases n with _ | n
  · simp at hx
  · rw [List.range_succ_eq_map] at hx
    simp only [List.map_cons, List.tail_cons, List.map_map, List.mem_map, List.mem_range,
      Function.comp_apply] at hx
    obtain ⟨t, ht, rfl⟩ := hx
    exact ⟨t + 2, by omega, by omega, rfl⟩

def CT (G : SimpleGraph V) (w : ℕ → V) (ℓ : ℕ) (v : V) : Prop :=
  (∀ t, 1 ≤ t → t ≤ ℓ - 2 → G.Adj v (w t)) ∨ (∀ t, 2 ≤ t → t ≤ ℓ - 1 → G.Adj v (w t))


theorem h33 [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G) (R : Fin 3 → List V)
    (a b : Fin 3 → V) (hR : IsPrism G R)
    (ha : ∀ i, (R i).head? = some (a i)) (hb : ∀ i, (R i).getLast? = some (b i))
    (hlong : ∀ i, 3 ≤ (R i).length) (i j k : Fin 3) (hij : i ≠ j) (hik : k ≠ i) (hjk : k ≠ j)
    (w : ℕ → V) (ℓ : ℕ) (hw : IP Gᶜ w ℓ) (hw0 : w 0 = a i) (hwl : w ℓ = a j) (h4 : 4 ≤ ℓ)
    (hev : Even ℓ) (hk : ∀ t, 0 < t → t < ℓ → G.Adj (a k) (w t)) :
    (∀ v ∈ R i ++ R j, v ≠ a i → v ≠ a j → CT G w ℓ v →
        v = (R j).getD 1 (a j) ∨ v = (R i).getD 1 (a i)) ∧
    (∀ v ∈ R i ++ R j, ∀ v' ∈ R i ++ R j, v ≠ a i → v ≠ a j → v' ≠ a i → v' ≠ a j →
        CT G w ℓ v → CT G w ℓ v' → v = v') := by
  have hIP : ∀ m, IP G (fun t => (R m).getD t (a m)) ((R m).length - 1) :=
    fun m => IP_of_isInducedPath (hR.1 m).1 (a m)
  have hr0 : ∀ m, (R m).getD 0 (a m) = a m := fun m => getD_zero_of_head (ha m) _
  have hrl : ∀ m, (R m).getD ((R m).length - 1) (a m) = b m := fun m => getD_last_of_getLast (hb m) _
  have hmem : ∀ m t, t < (R m).length → (R m).getD t (a m) ∈ R m := fun m t ht => getD_mem _ ht
  have hinj : ∀ m s t, s < (R m).length → t < (R m).length →
      (R m).getD s (a m) = (R m).getD t (a m) → s = t :=
    fun m s t hs ht h => getD_inj (hR.1 m).1.2.1 _ hs ht h
  have li := hlong i
  have lj := hlong j
  obtain ⟨p, hp⟩ : ∃ p : ℕ → V, p = fun t => (R j).getD t (a j) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℕ → V, q = fun t => (R i).getD ((R i).length - 1 - t) (a i) := ⟨_, rfl⟩
  have hpt : ∀ t, p t = (R j).getD t (a j) := fun t => by rw [hp]
  have hqt : ∀ t, q t = (R i).getD ((R i).length - 1 - t) (a i) := fun t => by rw [hq]
  obtain ⟨k1, hk1⟩ : ∃ k1, k1 = (R j).length - 1 := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l, l = (R i).length - 1 := ⟨_, rfl⟩
  have hpIP : IP G p k1 := by rw [hp, hk1]; exact hIP j
  have hqIP : IP G q l := by rw [hq, hl]; exact (hIP i).rev
  have hd : ∀ s t, s ≤ k1 → t ≤ l → p s ≠ q t := by
    intro s t hs ht h
    rw [hpt, hqt] at h
    exact hR.2.1 j i (Ne.symm hij) _ (hmem j s (by omega)) (by rw [h]; exact hmem i _ (by omega))
  have hc : ∀ s t, s ≤ k1 → t ≤ l → (G.Adj (p s) (q t) ↔ ((s = k1 ∧ t = 0) ∨ (s = 0 ∧ t = l))) := by
    intro s t hs ht
    rw [hpt, hqt, pr_adj hR ha hb (Ne.symm hij) (hmem j s (by omega)) (hmem i _ (by omega))]
    have e1 : (R j).getD s (a j) = a j ↔ s = 0 :=
      ⟨fun h => hinj j s 0 (by omega) (by omega) (h.trans (hr0 j).symm),
       fun h => by rw [h]; exact hr0 j⟩
    have e2 : (R j).getD s (a j) = b j ↔ s = k1 :=
      ⟨fun h => by have := hinj j s _ (by omega) (by omega) (h.trans (hrl j).symm); omega,
       fun h => by rw [h, hk1]; exact hrl j⟩
    have e3 : (R i).getD ((R i).length - 1 - t) (a i) = a i ↔ t = l :=
      ⟨fun h => by have := hinj i _ 0 (by omega) (by omega) (h.trans (hr0 i).symm); omega,
       fun h => by rw [show (R i).length - 1 - t = 0 by omega]; exact hr0 i⟩
    have e4 : (R i).getD ((R i).length - 1 - t) (a i) = b i ↔ t = 0 :=
      ⟨fun h => by have := hinj i _ _ (by omega) (by omega) (h.trans (hrl i).symm); omega,
       fun h => by rw [show (R i).length - 1 - t = (R i).length - 1 by omega]; exact hrl i⟩
    rw [e1, e2, e3, e4]; tauto
  have hH := hole_of_append hpIP hqIP hd hc (by omega)
  obtain ⟨m, hm⟩ : ∃ m, m = k1 + l + 2 := ⟨_, rfl⟩
  rw [← hm] at hH
  have hrot := ihole_rot1 hH
  have hC := isHole_of_IHole hrot
  set C := (List.range m).map (fun t => app p k1 q (if t = 0 then m - 1 else t - 1)) with hCdef
  have hCget : ∀ t, 0 < t → t < m → C[t]? = some (app p k1 q (t - 1)) := by
    intro t h1 h2
    rw [hCdef, rm_get _ h2]; simp [show t ≠ 0 by omega]
  have hClen : C.length = m := by simp [hCdef]
  have hp1 : C[0]? = some (a i) := by
    rw [hCdef, rm_get _ (by omega)]
    simp only [if_true]
    rw [app_gt (by omega), hqt, show (R i).length - 1 - (m - 1 - k1 - 1) = 0 by omega, hr0]
  have hp2 : C[1]? = some (a j) := by
    rw [hCget 1 (by omega) (by omega), app_le (by omega), hpt, hr0]
  set Q := (List.range (ℓ - 1)).map (fun t => w (t + 1)) with hQdef
  have hQ : IsInducedPath Gᶜ (a i :: (Q ++ [a j])) := by
    have := isInducedPath_of_IP hw
    rwa [range_map_split w ℓ (by omega), hw0, hwl] at this
  have hQe : Odd Q.length := by
    rw [hQdef, List.length_map, List.length_range]
    obtain ⟨r, hr⟩ := hev; exact ⟨r - 1, by omega⟩
  have hQ3 : 3 ≤ Q.length := by rw [hQdef, List.length_map, List.length_range]; omega
  have hak_mem : a k ∈ R k := getD_zero_of_head (ha k) (a k) ▸ hmem k 0 (by have := hlong k; omega)
  have hai_mem : a i ∈ R i := hr0 i ▸ hmem i 0 (by omega)
  have haj_mem : a j ∈ R j := hr0 j ▸ hmem j 0 (by omega)
  have hakbk : a k ≠ b k := by
    intro h
    have := hinj k 0 ((R k).length - 1) (by have := hlong k; omega) (by have := hlong k; omega)
      ((hr0 k).trans (h.trans (hrl k).symm))
    have := hlong k; omega
  have hz : ∀ v ∈ a i :: (Q ++ [a j]), G.Adj (a k) v := by
    intro v hv
    simp only [List.mem_cons, List.mem_append, hQdef, List.mem_map,
      List.mem_range, List.not_mem_nil, or_false] at hv
    rcases hv with h | ⟨t, ht, h⟩ | h
    · rw [h]; exact (pr_adj hR ha hb hik hak_mem hai_mem).mpr (Or.inl ⟨rfl, rfl⟩)
    · rw [← h]; exact hk (t + 1) (by omega) (by omega)
    · rw [h]; exact (pr_adj hR ha hb hjk hak_mem haj_mem).mpr (Or.inl ⟨rfl, rfl⟩)
  have hzC : ∀ idx v, 2 ≤ idx → C[idx]? = some v → ¬ G.Adj (a k) v := by
    intro idx v h2 hv
    have hidx : idx < m := by
      by_contra hh
      rw [List.getElem?_eq_none (by rw [hClen]; omega)] at hv
      simp at hv
    rw [hCget idx (by omega) hidx] at hv
    have hv := (Option.some_inj.mp hv).symm
    by_cases hle : idx - 1 ≤ k1
    · rw [app_le hle, hpt] at hv
      rw [hv, pr_adj hR ha hb hjk hak_mem (hmem j _ (by omega))]
      rintro (⟨_, h⟩ | ⟨h, _⟩)
      · have := hinj j _ 0 (by omega) (by omega) (h.trans (hr0 j).symm); omega
      · exact hakbk h
    · rw [app_gt (by omega), hqt] at hv
      rw [hv, pr_adj hR ha hb hik hak_mem (hmem i _ (by omega))]
      rintro (⟨_, h⟩ | ⟨h, _⟩)
      · have := hinj i _ 0 (by omega) (by omega) (h.trans (hr0 i).symm); omega
      · exact hakbk h
  have T := SPGT.Tools.lemma_3_3 G hG C Q hC (by omega) (a i) (a j) hp1 hp2 hQ hQe hQ3 (a k) hz hzC
  obtain ⟨hsub, hend⟩ := T
  -- membership in S
  have hinS : ∀ v ∈ R i ++ R j, v ≠ a i → v ≠ a j → CT G w ℓ v →
      (∃ idx, 2 ≤ idx ∧ C[idx]? = some v) ∧
      ((∀ x ∈ Q.dropLast, G.Adj v x) ∨ (∀ x ∈ Q.tail, G.Adj v x)) := by
    intro v hv hvi hvj hct
    refine ⟨?_, ?_⟩
    · rw [List.mem_append] at hv
      rcases hv with hv | hv
      · obtain ⟨s, hs, rfl⟩ := (mem_iff_getD (a i)).mp hv
        have hs0 : s ≠ 0 := by rintro rfl; exact hvi (hr0 i)
        refine ⟨k1 + 2 + (l - s), by omega, ?_⟩
        rw [hCget _ (by omega) (by omega), app_gt (by omega), hqt]
        congr 2; omega
      · obtain ⟨s, hs, rfl⟩ := (mem_iff_getD (a j)).mp hv
        have hs0 : s ≠ 0 := by rintro rfl; exact hvj (hr0 j)
        refine ⟨s + 1, by omega, ?_⟩
        rw [hCget _ (by omega) (by omega), app_le (by omega), hpt]
        rfl
    · rcases hct with h | h
      · left
        intro x hx
        obtain ⟨t, h1, h2, rfl⟩ := mem_dropLast_map w (ℓ - 1) hx
        exact h t h1 (by omega)
      · right
        intro x hx
        obtain ⟨t, h1, h2, rfl⟩ := mem_tail_map w (ℓ - 1) hx
        exact h t h1 (by omega)
  refine ⟨fun v hv hvi hvj hct => ?_, fun v hv v' hv' hvi hvj hvi' hvj' hct hct' => ?_⟩
  · have := hend v (hinS v hv hvi hvj hct)
    rcases this with h | h
    · left
      rw [hCget 2 (by omega) (by omega), app_le (by omega), hpt] at h
      exact (Option.some_inj.mp h).symm
    · right
      rw [List.getLast?_eq_getElem?, hClen, hCget _ (by omega) (by omega), app_gt (by omega),
        hqt] at h
      rw [← (Option.some_inj.mp h)]
      congr 1; omega
  · exact hsub (hinS v hv hvi hvj hct) (hinS v' hv' hvi' hvj' hct')

theorem same_int [DecidableEq V] {H : SimpleGraph V} {w u : ℕ → V} {ℓ L : ℕ} (hw : IP H w ℓ)
    (hu : IP H u L) (h1 : 1 ≤ ℓ) (hle : ℓ ≤ L)
    (hint : ∀ t, 0 < t → t < L → ∃ s, 0 < s ∧ s < ℓ ∧ u t = w s) :
    L = ℓ ∧ ∀ s, 0 < s → s < ℓ → ∃ t, 0 < t ∧ t < ℓ ∧ u t = w s := by
  have hsub : (Finset.Ioo 0 L).image u ⊆ (Finset.Ioo 0 ℓ).image w := by
    intro v hv
    simp only [Finset.mem_image, Finset.mem_Ioo] at hv ⊢
    obtain ⟨t, ⟨ht1, ht2⟩, rfl⟩ := hv
    obtain ⟨s, hs1, hs2, he⟩ := hint t ht1 ht2
    exact ⟨s, ⟨hs1, hs2⟩, he.symm⟩
  have cu : ((Finset.Ioo 0 L).image u).card = L - 1 := by
    rw [Finset.card_image_of_injOn]
    · simp
    · intro x hx y hy hxy
      simp only [Finset.coe_Ioo, Set.mem_Ioo] at hx hy
      exact hu.inj x y (by omega) (by omega) hxy
  have cw : ((Finset.Ioo 0 ℓ).image w).card = ℓ - 1 := by
    rw [Finset.card_image_of_injOn]
    · simp
    · intro x hx y hy hxy
      simp only [Finset.coe_Ioo, Set.mem_Ioo] at hx hy
      exact hw.inj x y (by omega) (by omega) hxy
  have hc := Finset.card_le_card hsub
  have hL : L = ℓ := by omega
  subst hL
  have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
  refine ⟨rfl, fun s hs1 hs2 => ?_⟩
  have : w s ∈ (Finset.Ioo 0 L).image u := by
    rw [heq]; exact Finset.mem_image_of_mem w (Finset.mem_Ioo.mpr ⟨hs1, hs2⟩)
  simp only [Finset.mem_image, Finset.mem_Ioo] at this
  obtain ⟨t, ⟨h3, h4⟩, he⟩ := this
  exact ⟨t, h3, h4, he⟩

theorem end_lemma {H : SimpleGraph V} {w u : ℕ → V} {ℓ : ℕ} (hw : IP H w ℓ) (hu : IP H u ℓ)
    (h3 : 3 ≤ ℓ)
    (h1 : ∀ t, 0 < t → t < ℓ → ∃ s, 0 < s ∧ s < ℓ ∧ u t = w s)
    (h2 : ∀ s, 0 < s → s < ℓ → ∃ t, 0 < t ∧ t < ℓ ∧ u t = w s) :
    w 1 = u 1 ∨ w 1 = u (ℓ - 1) := by
  obtain ⟨s, hs1, hs2, hs⟩ := h2 1 (by omega) (by omega)
  by_contra hne
  have hs1' : 1 < s := by
    by_contra h
    have : s = 1 := by omega
    subst this; exact hne (Or.inl hs.symm)
  have hs2' : s < ℓ - 1 := by
    by_contra h
    have : s = ℓ - 1 := by omega
    subst this; exact hne (Or.inr hs.symm)
  obtain ⟨t1, a1, a2, e1⟩ := h1 (s - 1) (by omega) (by omega)
  obtain ⟨t2, b1, b2, e2⟩ := h1 (s + 1) (by omega) (by omega)
  have adj1 : H.Adj (w 1) (w t1) := by
    rw [← hs, ← e1]; exact (hu.adj s (s - 1) (by omega) (by omega)).mpr (by omega)
  have adj2 : H.Adj (w 1) (w t2) := by
    rw [← hs, ← e2]; exact (hu.adj s (s + 1) (by omega) (by omega)).mpr (by omega)
  have c1 := (hw.adj 1 t1 (by omega) (by omega)).mp adj1
  have c2 := (hw.adj 1 t2 (by omega) (by omega)).mp adj2
  have ht : t1 = t2 := by omega
  have := hu.inj (s - 1) (s + 1) (by omega) (by omega) (by rw [e1, e2, ht])
  omega

theorem g1 [Fintype V] [DecidableEq V] {H : SimpleGraph V} {w : ℕ → V} {ℓ : ℕ} (hw : IP H w ℓ)
    (h3 : 3 ≤ ℓ) {x y : V} (hxy : x ≠ y) (hnxy : ¬ H.Adj x y)
    (hx : ∀ t, 0 < t → t < ℓ → w t ≠ x) (hy : ∀ t, 0 < t → t < ℓ → w t ≠ y)
    (hxn : ∃ s, 0 < s ∧ s < ℓ ∧ H.Adj x (w s)) (hyn : ∃ s, 0 < s ∧ s < ℓ ∧ H.Adj y (w s))
    (hmin : ∀ L u, IP H u L → u 0 = x → u L = y →
      (∀ t, 0 < t → t < L → ∃ s, 0 < s ∧ s < ℓ ∧ u t = w s) → ℓ ≤ L) :
    ∃ ex ey, ((ex = 1 ∧ ey = ℓ - 1) ∨ (ex = ℓ - 1 ∧ ey = 1)) ∧
      ∀ t, 0 < t → t < ℓ → (H.Adj x (w t) ↔ t = ex) ∧ (H.Adj y (w t) ↔ t = ey) := by
  set T : Finset V := insert x (insert y ((Finset.Ioo 0 ℓ).image w)) with hT
  have hwT : ∀ t, 0 < t → t < ℓ → w t ∈ T := by
    intro t h1 h2
    simp only [hT, Finset.mem_insert, Finset.mem_image, Finset.mem_Ioo]
    exact Or.inr (Or.inr ⟨t, ⟨h1, h2⟩, rfl⟩)
  have hxT : x ∈ T := by simp [hT]
  have hyT : y ∈ T := by simp [hT]
  have seg : ∀ s s', 0 < s → s ≤ s' → s' < ℓ → (Hgraph H T).Reachable (w s) (w s') := by
    intro s s' hs hss' hs'
    induction s', hss' using Nat.le_induction with
    | base => exact SimpleGraph.Reachable.refl _
    | succ n hn ih =>
      refine (ih (by omega)).trans (SimpleGraph.Adj.reachable ?_)
      exact ⟨(hw.adj n (n + 1) (by omega) (by omega)).mpr (Or.inl rfl), hwT n (by omega) (by omega),
        hwT (n + 1) (by omega) hs'⟩
  have seg' : ∀ s s', 0 < s → s < ℓ → 0 < s' → s' < ℓ → (Hgraph H T).Reachable (w s) (w s') := by
    intro s s' h1 h2 h3 h4
    rcases le_total s s' with h | h
    · exact seg s s' h1 h h4
    · exact (seg s' s h3 h h2).symm
  obtain ⟨s, hs1, hs2, hsx⟩ := hxn
  obtain ⟨s', hs1', hs2', hsy⟩ := hyn
  have reach : (Hgraph H T).Reachable x y := by
    have e1 : (Hgraph H T).Adj x (w s) := ⟨hsx, hxT, hwT s hs1 hs2⟩
    have e2 : (Hgraph H T).Adj (w s') y := ⟨hsy.symm, hwT s' hs1' hs2', hyT⟩
    exact (e1.reachable.trans (seg' s s' hs1 hs2 hs1' hs2')).trans e2.reachable
  obtain ⟨L, u, hu, hu0, huL, huT⟩ := exists_induced_path H T hxT hyT reach
  have hint : ∀ t, 0 < t → t < L → ∃ s, 0 < s ∧ s < ℓ ∧ u t = w s := by
    intro t h1 h2
    have hm := huT t h2.le
    simp only [hT, Finset.mem_insert, Finset.mem_image, Finset.mem_Ioo] at hm
    rcases hm with h | h | ⟨s, ⟨hs1, hs2⟩, he⟩
    · rw [← hu0] at h; have := hu.inj t 0 h2.le (by omega) h; omega
    · rw [← huL] at h; have := hu.inj t L h2.le le_rfl h; omega
    · exact ⟨s, hs1, hs2, he.symm⟩
  have hle := hmin L u hu hu0 huL hint
  obtain ⟨hL, hsurj⟩ := same_int hw hu (by omega) hle hint
  subst hL
  have hint' : ∀ t, 0 < t → t < L → ∃ s, 0 < s ∧ s < L ∧ u t = w s := hint
  have e_lo := end_lemma hw hu h3 hint' hsurj
  have e_hi : w (L - 1) = u 1 ∨ w (L - 1) = u (L - 1) := by
    have := end_lemma (w := fun t => w (L - t)) hw.rev hu h3
      (fun t h1 h2 => by
        obtain ⟨s, hs1, hs2, he⟩ := hint' t h1 h2
        exact ⟨L - s, by omega, by omega, by rw [he]; congr 1; omega⟩)
      (fun s h1 h2 => by
        obtain ⟨t, ht1, ht2, he⟩ := hsurj (L - s) (by omega) (by omega)
        exact ⟨t, ht1, ht2, he⟩)
    simpa using this
  have hw1 : w 1 ≠ w (L - 1) := fun h => by have := hw.inj 1 (L - 1) (by omega) (by omega) h; omega
  have hu1 : u 1 ≠ u (L - 1) := fun h => by have := hu.inj 1 (L - 1) (by omega) (by omega) h; omega
  have adjx : ∀ t, 0 < t → t < L → (H.Adj x (w t) ↔ w t = u 1) := by
    intro t h1 h2
    obtain ⟨t', h1', h2', he⟩ := hsurj t h1 h2
    rw [← he, ← hu0, hu.adj 0 t' (by omega) (by omega)]
    constructor
    · intro h; have : t' = 1 := by omega
      rw [this]
    · intro h; have := hu.inj t' 1 (by omega) (by omega) h; omega
  have adjy : ∀ t, 0 < t → t < L → (H.Adj y (w t) ↔ w t = u (L - 1)) := by
    intro t h1 h2
    obtain ⟨t', h1', h2', he⟩ := hsurj t h1 h2
    rw [← he, ← huL, hu.adj L t' (by omega) (by omega)]
    constructor
    · intro h; have : t' = L - 1 := by omega
      rw [this]
    · intro h; have := hu.inj t' (L - 1) (by omega) (by omega) h; omega
  have winj : ∀ t s, 0 < t → t < L → 0 < s → s < L → (w t = w s ↔ t = s) :=
    fun t s h1 h2 h3 h4 => ⟨fun h => hw.inj t s (by omega) (by omega) h, fun h => by rw [h]⟩
  rcases e_lo with h | h
  · have h' : w (L - 1) = u (L - 1) := by
      rcases e_hi with h'' | h''
      · exact absurd (h''.trans h.symm) (Ne.symm hw1)
      · exact h''
    refine ⟨1, L - 1, Or.inl ⟨rfl, rfl⟩, fun t h1 h2 => ⟨?_, ?_⟩⟩
    · rw [adjx t h1 h2, ← h, winj t 1 h1 h2 (by omega) (by omega)]
    · rw [adjy t h1 h2, ← h', winj t (L - 1) h1 h2 (by omega) (by omega)]
  · have h' : w (L - 1) = u 1 := by
      rcases e_hi with h'' | h''
      · exact h''
      · exact absurd (h.trans h''.symm) hw1
    refine ⟨L - 1, 1, Or.inr ⟨rfl, rfl⟩, fun t h1 h2 => ⟨?_, ?_⟩⟩
    · rw [adjx t h1 h2, ← h', winj t (L - 1) h1 h2 (by omega) (by omega)]
    · rw [adjy t h1 h2, ← h, winj t 1 h1 h2 (by omega) (by omega)]

theorem replace_ends {H : SimpleGraph V} {w : ℕ → V} {ℓ : ℕ} (hw : IP H w ℓ) (h2 : 2 ≤ ℓ)
    {x y : V} (hxy : x ≠ y) (hnxy : ¬ H.Adj x y) (hx : ∀ t, 0 < t → t < ℓ → w t ≠ x)
    (hy : ∀ t, 0 < t → t < ℓ → w t ≠ y)
    (hxa : ∀ t, 0 < t → t < ℓ → (H.Adj x (w t) ↔ t = 1))
    (hya : ∀ t, 0 < t → t < ℓ → (H.Adj y (w t) ↔ t = ℓ - 1)) :
    IP H (fun t => if t = 0 then x else if t = ℓ then y else w t) ℓ := by
  have cls : ∀ s, s ≤ ℓ → s = 0 ∨ s = ℓ ∨ (0 < s ∧ s < ℓ) := fun s hs => by omega
  obtain ⟨u, hu⟩ : ∃ u : ℕ → V, u = fun t => if t = 0 then x else if t = ℓ then y else w t :=
    ⟨_, rfl⟩
  rw [← hu]
  have u0 : u 0 = x := by simp [hu]
  have ul : u ℓ = y := by simp [hu, show ℓ ≠ 0 by omega]
  have um : ∀ t, 0 < t → t < ℓ → u t = w t :=
    fun t h1 h2 => by simp [hu, show t ≠ 0 by omega, show t ≠ ℓ by omega]
  refine ⟨fun s t hs ht hst => ?_, fun s t hs ht => ?_⟩
  · rcases cls s hs with e1 | e1 | ⟨s1, s2⟩ <;> rcases cls t ht with e2 | e2 | ⟨t1, t2⟩
    · omega
    · rw [e1, e2, u0, ul] at hst; exact absurd hst hxy
    · rw [e1, u0, um t t1 t2] at hst; exact absurd hst.symm (hx t t1 t2)
    · rw [e1, e2, u0, ul] at hst; exact absurd hst.symm hxy
    · omega
    · rw [e1, ul, um t t1 t2] at hst; exact absurd hst.symm (hy t t1 t2)
    · rw [e2, u0, um s s1 s2] at hst; exact absurd hst (hx s s1 s2)
    · rw [e2, ul, um s s1 s2] at hst; exact absurd hst (hy s s1 s2)
    · rw [um s s1 s2, um t t1 t2] at hst; exact hw.inj s t hs ht hst
  · rcases cls s hs with e1 | e1 | ⟨s1, s2⟩ <;> rcases cls t ht with e2 | e2 | ⟨t1, t2⟩
    · rw [e1, e2, u0]; simp
    · rw [e1, e2, u0, ul]; simp only [hnxy, false_iff]; omega
    · rw [e1, u0, um t t1 t2, hxa t t1 t2]; omega
    · rw [e1, e2, u0, ul, H.adj_comm]; simp only [hnxy, false_iff]; omega
    · rw [e1, e2, ul]; simp
    · rw [e1, ul, um t t1 t2, hya t t1 t2]; omega
    · rw [e2, u0, um s s1 s2, H.adj_comm, hxa s s1 s2]; omega
    · rw [e2, ul, um s s1 s2, H.adj_comm, hya s s1 s2]; omega
    · rw [um s s1 s2, um t t1 t2]; exact hw.adj s t hs ht


def Good (G : SimpleGraph V) (Y : Set V) (a b : Fin 3 → V) (L : ℕ) : Prop :=
  ∃ u : ℕ → V, IP Gᶜ u L ∧ (∀ t, 0 < t → t < L → u t ∈ Y) ∧
    ∃ i j, i ≠ j ∧ ((u 0 = a i ∧ u L = a j) ∨ (u 0 = b i ∧ u L = b j))

theorem good_swap {G : SimpleGraph V} {Y : Set V} {a b : Fin 3 → V} {L : ℕ} :
    Good G Y b a L → Good G Y a b L := by
  rintro ⟨u, h1, h2, i, j, hij, h⟩; exact ⟨u, h1, h2, i, j, hij, h.symm⟩

theorem uniq_idx {P : ℕ → Prop} {ℓ e f : ℕ} (he1 : 0 < e) (he2 : e < ℓ)
    (h1 : ∀ t, 0 < t → t < ℓ → (P t ↔ t = e)) (h2 : ∀ t, 0 < t → t < ℓ → (P t ↔ t = f)) :
    e = f := (h2 e he1 he2).mp ((h1 e he1 he2).mpr rfl)

theorem exists_good_gen [Fintype V] [DecidableEq V] (G : SimpleGraph V) (Y : Set V)
    (hY : IsConnectedSet Gᶜ Y) (s : Fin 3 → V) (hsY : ∀ m, s m ∉ Y)
    (h : ¬ ∃ i j, i ≠ j ∧ s i ∈ {x | IsCompleteTo G x Y} ∧ s j ∈ {x | IsCompleteTo G x Y}) :
    ∃ L u i j, i ≠ j ∧ IP Gᶜ u L ∧ (∀ t, 0 < t → t < L → u t ∈ Y) ∧ u 0 = s i ∧ u L = s j := by
  classical
  obtain ⟨i, j, hij, hi, hj⟩ : ∃ i j : Fin 3, i ≠ j ∧ ¬ IsCompleteTo G (s i) Y ∧
      ¬ IsCompleteTo G (s j) Y := by
    by_contra hc
    push Not at hc
    apply h
    by_cases c0 : IsCompleteTo G (s 0) Y
    · by_cases c1 : IsCompleteTo G (s 1) Y
      · exact ⟨0, 1, by decide, c0, c1⟩
      · exact ⟨0, 2, by decide, c0, hc 1 2 (by decide) c1⟩
    · exact ⟨1, 2, by decide, hc 0 1 (by decide) c0, hc 0 2 (by decide) c0⟩
  unfold IsCompleteTo at hi hj
  push Not at hi hj
  obtain ⟨y1, hy1, hn1⟩ := hi
  obtain ⟨y2, hy2, hn2⟩ := hj
  set T : Finset V := insert (s i) (insert (s j) (Finset.univ.filter (fun v => v ∈ Y))) with hT
  have hYT : ∀ v ∈ Y, v ∈ T := fun v hv => by simp [hT, hv]
  have hreach : (Hgraph Gᶜ T).Reachable (s i) (s j) := by
    have e1 : (Hgraph Gᶜ T).Adj (s i) y1 :=
      ⟨(SimpleGraph.compl_adj _ _ _).mpr ⟨fun h => hsY i (by rw [h]; exact hy1), hn1⟩,
        by simp [hT], hYT y1 hy1⟩
    have e2 : (Hgraph Gᶜ T).Adj y2 (s j) :=
      ⟨((SimpleGraph.compl_adj _ _ _).mpr ⟨fun h => hsY j (by rw [h]; exact hy2), hn2⟩).symm,
        hYT y2 hy2, by simp [hT]⟩
    let f : Gᶜ.induce Y →g Hgraph Gᶜ T :=
      ⟨fun x => x.1, fun {x y} hxy => ⟨hxy, hYT _ x.2, hYT _ y.2⟩⟩
    exact (e1.reachable.trans ((hY y1 hy1 y2 hy2).map f)).trans e2.reachable
  obtain ⟨L, u, hu, hu0, huL, huT⟩ :=
    exists_induced_path Gᶜ T (by simp [hT]) (by simp [hT]) hreach
  refine ⟨L, u, i, j, hij, hu, fun t h1 h2 => ?_, hu0, huL⟩
  have hm := huT t h2.le
  simp only [hT, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hm
  rcases hm with h | h | h
  · rw [← hu0] at h; have := hu.inj t 0 h2.le (by omega) h; omega
  · rw [← huL] at h; have := hu.inj t L h2.le le_rfl h; omega
  · exact h

theorem key [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G) (R : Fin 3 → List V)
    (a b : Fin 3 → V) (hR : IsPrism G R)
    (ha : ∀ i, (R i).head? = some (a i)) (hb : ∀ i, (R i).getLast? = some (b i))
    (Y : Set V) (hYK : ∀ v ∈ pverts R, v ∉ Y) (hlong : ∀ i, 3 ≤ (R i).length)
    (hsat : ∀ y ∈ Y, IsMajor G a b y) (ℓ : ℕ) (w : ℕ → V) (hw : IP Gᶜ w ℓ)
    (hwY : ∀ t, 0 < t → t < ℓ → w t ∈ Y) (i j : Fin 3) (hij : i ≠ j) (hw0 : w 0 = a i)
    (hwl : w ℓ = a j) (hmin : ∀ L < ℓ, ¬ Good G Y a b L) : False := by
  have hIP : ∀ m, IP G (fun t => (R m).getD t (a m)) ((R m).length - 1) :=
    fun m => IP_of_isInducedPath (hR.1 m).1 (a m)
  have hr0 : ∀ m, (R m).getD 0 (a m) = a m := fun m => getD_zero_of_head (ha m) _
  have hrl : ∀ m, (R m).getD ((R m).length - 1) (a m) = b m :=
    fun m => getD_last_of_getLast (hb m) _
  have hinj : ∀ m s t, s < (R m).length → t < (R m).length →
      (R m).getD s (a m) = (R m).getD t (a m) → s = t :=
    fun m s t hs ht h => getD_inj (hR.1 m).1.2.1 _ hs ht h
  have haR : ∀ m, a m ∈ R m := fun m => List.mem_of_mem_head? (ha m)
  have hbR : ∀ m, b m ∈ R m := fun m => List.mem_of_getLast? (hb m)
  have haY : ∀ m, a m ∉ Y := fun m => hYK _ ⟨m, haR m⟩
  have hbY : ∀ m, b m ∉ Y := fun m => hYK _ ⟨m, hbR m⟩
  have hab : ∀ m, a m ≠ b m := by
    intro m h
    have := hinj m 0 ((R m).length - 1) (by have := hlong m; omega) (by have := hlong m; omega)
      ((hr0 m).trans (h.trans (hrl m).symm))
    have := hlong m; omega
  have hAA : ∀ m m', m ≠ m' → G.Adj (a m) (a m') := fun m m' h =>
    (pr_adj hR ha hb h (haR m) (haR m')).mpr (Or.inl ⟨rfl, rfl⟩)
  have hBB : ∀ m m', m ≠ m' → G.Adj (b m) (b m') := fun m m' h =>
    (pr_adj hR ha hb h (hbR m) (hbR m')).mpr (Or.inr ⟨rfl, rfl⟩)
  have hAB : ∀ m m', ¬ G.Adj (a m) (b m') := by
    intro m m' h
    by_cases hm : m = m'
    · subst hm
      have e := (hIP m).adj 0 ((R m).length - 1) (by omega) le_rfl
      rw [hr0, hrl] at e
      have := hlong m
      have := e.mp h
      omega
    · rcases (pr_adj hR ha hb hm (haR m) (hbR m')).mp h with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hab m' h2.symm
      · exact hab m h1
  have cadj : ∀ u v : V, u ≠ v → (Gᶜ.Adj u v ↔ ¬ G.Adj u v) := fun u v h => by
    rw [SimpleGraph.compl_adj]; tauto
  have nadjc : ∀ u v : V, G.Adj u v → ¬ Gᶜ.Adj u v := fun u v h hc =>
    ((SimpleGraph.compl_adj _ _ _).mp hc).2 h
  have hane : ∀ m m', m ≠ m' → a m ≠ a m' := fun m m' h => G.ne_of_adj (hAA m m' h)
  have hbne : ∀ m m', m ≠ m' → b m ≠ b m' := fun m m' h => G.ne_of_adj (hBB m m' h)
  have habne : ∀ m m', a m ≠ b m' := by
    intro m m' h
    by_cases hm : m = m'
    · subst hm; exact hab m h
    · exact hR.2.1 m m' hm (a m) (haR m) (by rw [h]; exact hbR m')
  obtain ⟨k, hki, hkj, hall⟩ := fin3_third i j hij
  have hwa : ∀ t, 0 < t → t < ℓ → ∀ m, w t ≠ a m :=
    fun t h1 h2 m h => haY m (h ▸ hwY t h1 h2)
  have hwb : ∀ t, 0 < t → t < ℓ → ∀ m, w t ≠ b m :=
    fun t h1 h2 m h => hbY m (h ▸ hwY t h1 h2)
  have hl0 : ℓ ≠ 0 := by
    intro h; subst h; rw [hw0] at hwl; exact hane i j hij hwl
  have hl1 : ℓ ≠ 1 := by
    intro h; subst h
    have := (hw.adj 0 1 (by omega) le_rfl).mpr (Or.inl rfl)
    rw [hw0, hwl] at this
    exact nadjc _ _ (hAA i j hij) this
  have hl2 : ℓ ≠ 2 := by
    intro h; subst h
    have e1 := (hw.adj 0 1 (by omega) (by omega)).mpr (Or.inl rfl)
    have e2 := (hw.adj 1 2 (by omega) le_rfl).mpr (Or.inl rfl)
    rw [hw0, SimpleGraph.compl_adj] at e1
    rw [hwl, SimpleGraph.compl_adj] at e2
    obtain ⟨⟨i', j', hne, hi', hj'⟩, _⟩ := hsat (w 1) (hwY 1 (by omega) (by omega))
    simp only [Set.mem_ofPred_eq] at hi' hj'
    rcases fin3_meet i j i' j' hij hne with h | h | h | h
    · rw [h] at hi'; exact e1.2 hi'.symm
    · rw [h] at hi'; exact e2.2 hi'
    · rw [h] at hj'; exact e1.2 hj'.symm
    · rw [h] at hj'; exact e2.2 hj'
  have h3 : 3 ≤ ℓ := by omega
  have hminP : ∀ (P : Fin 3 → V), (P = a ∨ P = b) → ∀ m m', m ≠ m' → ∀ L u, IP Gᶜ u L →
      u 0 = P m → u L = P m' → (∀ t, 0 < t → t < L → ∃ s, 0 < s ∧ s < ℓ ∧ u t = w s) →
      ℓ ≤ L := by
    intro P hP m m' hmm' L u hu hu0 huL hint
    by_contra hlt
    push Not at hlt
    refine hmin L hlt ⟨u, hu, fun t h1 h2 => ?_, m, m', hmm', ?_⟩
    · obtain ⟨s, hs1, hs2, he⟩ := hint t h1 h2; rw [he]; exact hwY s hs1 hs2
    · rcases hP with hP | hP <;> rw [hP] at hu0 huL
      · exact Or.inl ⟨hu0, huL⟩
      · exact Or.inr ⟨hu0, huL⟩
  have hai : ∀ t, 0 < t → t < ℓ → (Gᶜ.Adj (a i) (w t) ↔ t = 1) := by
    intro t h1 h2; rw [← hw0, hw.adj 0 t (by omega) (by omega)]; omega
  have haj : ∀ t, 0 < t → t < ℓ → (Gᶜ.Adj (a j) (w t) ↔ t = ℓ - 1) := by
    intro t h1 h2; rw [← hwl, hw.adj ℓ t le_rfl (by omega)]; omega
  -- a k is complete to the interior
  have hk : ∀ t, 0 < t → t < ℓ → G.Adj (a k) (w t) := by
    by_contra hcon
    push Not at hcon
    obtain ⟨t0, h1, h2, hna⟩ := hcon
    have hyn : ∃ s, 0 < s ∧ s < ℓ ∧ Gᶜ.Adj (a k) (w s) :=
      ⟨t0, h1, h2, (cadj _ _ (Ne.symm (hwa t0 h1 h2 k))).mpr hna⟩
    obtain ⟨ex, ey, hexy, hadj⟩ := g1 hw h3 (x := a i) (y := a k) (hane i k (Ne.symm hki))
      (nadjc _ _ (hAA i k (Ne.symm hki))) (fun t h1 h2 => hwa t h1 h2 i)
      (fun t h1 h2 => hwa t h1 h2 k) ⟨1, by omega, by omega, (hai 1 (by omega) (by omega)).mpr rfl⟩
      hyn (hminP a (Or.inl rfl) i k (Ne.symm hki))
    have hex : ex = 1 :=
      ((hadj 1 (by omega) (by omega)).1.mp ((hai 1 (by omega) (by omega)).mpr rfl)).symm
    have hey : ey = ℓ - 1 := by omega
    obtain ⟨ex', ey', hexy', hadj'⟩ := g1 hw h3 (x := a j) (y := a k) (hane j k (Ne.symm hkj))
      (nadjc _ _ (hAA j k (Ne.symm hkj))) (fun t h1 h2 => hwa t h1 h2 j)
      (fun t h1 h2 => hwa t h1 h2 k)
      ⟨ℓ - 1, by omega, by omega, (haj (ℓ - 1) (by omega) (by omega)).mpr rfl⟩
      hyn (hminP a (Or.inl rfl) j k (Ne.symm hkj))
    have hex' : ex' = ℓ - 1 :=
      ((hadj' (ℓ - 1) (by omega) (by omega)).1.mp ((haj (ℓ - 1) (by omega) (by omega)).mpr rfl)).symm
    have hey' : ey' = 1 := by omega
    have := (hadj 1 (by omega) (by omega)).2.mp ((hadj' 1 (by omega) (by omega)).2.mpr (by omega))
    omega
  -- some b is complete to the interior
  have hbcomp : ∃ m0, ∀ t, 0 < t → t < ℓ → G.Adj (b m0) (w t) := by
    by_contra hcon
    push Not at hcon
    have hyn : ∀ m, ∃ s, 0 < s ∧ s < ℓ ∧ Gᶜ.Adj (b m) (w s) := fun m => by
      obtain ⟨t, h1, h2, h⟩ := hcon m
      exact ⟨t, h1, h2, (cadj _ _ (Ne.symm (hwb t h1 h2 m))).mpr h⟩
    have gb : ∀ m m', m ≠ m' → ∃ ex ey, ((ex = 1 ∧ ey = ℓ - 1) ∨ (ex = ℓ - 1 ∧ ey = 1)) ∧
        ∀ t, 0 < t → t < ℓ → (Gᶜ.Adj (b m) (w t) ↔ t = ex) ∧ (Gᶜ.Adj (b m') (w t) ↔ t = ey) :=
      fun m m' h => g1 hw h3 (hbne m m' h) (nadjc _ _ (hBB m m' h))
        (fun t h1 h2 => hwb t h1 h2 m) (fun t h1 h2 => hwb t h1 h2 m') (hyn m) (hyn m')
        (hminP b (Or.inr rfl) m m' h)
    obtain ⟨e0, e1, he01, h01⟩ := gb 0 1 (by decide)
    obtain ⟨f0, e2, he02, h02⟩ := gb 0 2 (by decide)
    obtain ⟨f1, f2, he12, h12⟩ := gb 1 2 (by decide)
    have u0 : e0 = f0 := uniq_idx (P := fun t => Gᶜ.Adj (b 0) (w t)) (by omega) (by omega)
      (fun t h1 h2 => (h01 t h1 h2).1) (fun t h1 h2 => (h02 t h1 h2).1)
    have u1 : e1 = f1 := uniq_idx (P := fun t => Gᶜ.Adj (b 1) (w t)) (by omega) (by omega)
      (fun t h1 h2 => (h01 t h1 h2).2) (fun t h1 h2 => (h12 t h1 h2).1)
    have u2 : e2 = f2 := uniq_idx (P := fun t => Gᶜ.Adj (b 2) (w t)) (by omega) (by omega)
      (fun t h1 h2 => (h02 t h1 h2).2) (fun t h1 h2 => (h12 t h1 h2).2)
    omega
  obtain ⟨m0, hm0⟩ := hbcomp
  have hev : Even ℓ := by
    refine apex_even hG.2 hw (by omega) (b m0) (fun t ht h => ?_) ?_ ?_
      (fun t h1 h2 h => nadjc _ _ (hm0 t h1 h2) h)
    · by_cases t0 : t = 0
      · rw [t0, hw0] at h; exact habne i m0 h.symm
      · by_cases tl : t = ℓ
        · rw [tl, hwl] at h; exact habne j m0 h.symm
        · exact hwb t (by omega) (by omega) m0 h.symm
    · rw [hw0]; exact (cadj _ _ (habne i m0).symm).mpr (fun h => hAB i m0 h.symm)
    · rw [hwl]; exact (cadj _ _ (habne j m0).symm).mpr (fun h => hAB j m0 h.symm)
  have h4 : 4 ≤ ℓ := by obtain ⟨r, hr⟩ := hev; omega
  obtain ⟨hA, -⟩ := h33 G hG R a b hR ha hb hlong i j k hij hki hkj w ℓ hw hw0 hwl h4 hev hk
  have hlen1 : ∀ m, 1 < (R m).length := fun m => by have := hlong m; omega
  have hbnc : ∀ m, (m = i ∨ m = j) → ∃ s, 0 < s ∧ s < ℓ ∧ Gᶜ.Adj (b m) (w s) := by
    intro m hm
    by_contra hcon
    push Not at hcon
    have hcomp : ∀ t, 0 < t → t < ℓ → G.Adj (b m) (w t) := fun t h1 h2 => by
      by_contra hh; exact hcon t h1 h2 ((cadj _ _ (Ne.symm (hwb t h1 h2 m))).mpr hh)
    have hct : CT G w ℓ (b m) := Or.inl (fun t h1 h2 => hcomp t (by omega) (by omega))
    have hmem : b m ∈ R i ++ R j := by
      rcases hm with hm | hm <;> rw [hm] <;> simp [hbR]
    rcases hA (b m) hmem (habne i m).symm (habne j m).symm hct with h | h
    · rcases hm with hm | hm
      · rw [hm] at h
        exact hR.2.1 i j hij (b i) (hbR i) (by rw [h]; exact getD_mem _ (hlen1 j))
      · rw [hm] at h
        have := hinj j _ 1 (by have := hlong j; omega) (hlen1 j) ((hrl j).trans h)
        have := hlong j; omega
    · rcases hm with hm | hm
      · rw [hm] at h
        have := hinj i _ 1 (by have := hlong i; omega) (hlen1 i) ((hrl i).trans h)
        have := hlong i; omega
      · rw [hm] at h
        exact hR.2.1 j i (Ne.symm hij) (b j) (hbR j) (by rw [h]; exact getD_mem _ (hlen1 i))
  have hm0k : m0 = k := by
    rcases hall m0 with h | h | h
    · obtain ⟨s, h1, h2, hs⟩ := hbnc m0 (Or.inl h); exact absurd hs (nadjc _ _ (hm0 s h1 h2))
    · obtain ⟨s, h1, h2, hs⟩ := hbnc m0 (Or.inr h); exact absurd hs (nadjc _ _ (hm0 s h1 h2))
    · exact h
  rw [hm0k] at hm0
  obtain ⟨ex, ey, hexy, hadj⟩ := g1 hw h3 (x := b i) (y := b j) (hbne i j hij)
    (nadjc _ _ (hBB i j hij)) (fun t h1 h2 => hwb t h1 h2 i) (fun t h1 h2 => hwb t h1 h2 j)
    (hbnc i (Or.inl rfl)) (hbnc j (Or.inr rfl)) (hminP b (Or.inr rfl) i j hij)
  have hb' : ∀ m, (revP R m).head? = some (b m) := fun m => by simp [revP, hb]
  have ha' : ∀ m, (revP R m).getLast? = some (a m) := fun m => by simp [revP, ha]
  have hlong' : ∀ m, 3 ≤ (revP R m).length := fun m => by simp [revP, hlong]
  have final : ∀ (W : ℕ → V), IP Gᶜ W ℓ →
      (∀ t, 0 < t → t < ℓ → ∃ s, 0 < s ∧ s < ℓ ∧ W t = w s) →
      (∀ t, 0 < t → t < ℓ → (Gᶜ.Adj (b i) (W t) ↔ t = 1)) →
      (∀ t, 0 < t → t < ℓ → (Gᶜ.Adj (b j) (W t) ↔ t = ℓ - 1)) →
      CT G (fun t => if t = 0 then b i else if t = ℓ then b j else W t) ℓ (a i) →
      CT G (fun t => if t = 0 then b i else if t = ℓ then b j else W t) ℓ (a j) → False := by
    intro W hW hWint hbi hbj hcti hctj
    have hu := replace_ends hW (by omega) (hbne i j hij) (nadjc _ _ (hBB i j hij))
      (fun t h1 h2 => by obtain ⟨s, s1, s2, he⟩ := hWint t h1 h2; rw [he]; exact hwb s s1 s2 i)
      (fun t h1 h2 => by obtain ⟨s, s1, s2, he⟩ := hWint t h1 h2; rw [he]; exact hwb s s1 s2 j)
      hbi hbj
    have hk' : ∀ t, 0 < t → t < ℓ →
        G.Adj (b k) ((fun t => if t = 0 then b i else if t = ℓ then b j else W t) t) := by
      intro t h1 h2
      show G.Adj (b k) (if t = 0 then b i else if t = ℓ then b j else W t)
      rw [if_neg (by omega), if_neg (by omega)]
      obtain ⟨s, s1, s2, he⟩ := hWint t h1 h2
      rw [he]; exact hm0 s s1 s2
    obtain ⟨-, hB⟩ := h33 G hG (revP R) b a (prism_rev hR) hb' ha' hlong' i j k hij hki hkj _ ℓ
      hu (by simp) (by simp [show ℓ ≠ 0 by omega]) h4 hev hk'
    exact hane i j hij (hB (a i) (by simp [revP, haR]) (a j) (by simp [revP, haR])
      (habne i i) (habne i j) (habne j i) (habne j j) hcti hctj)
  have adjw : ∀ (x : V) (t : ℕ), 0 < t → t < ℓ → ¬ Gᶜ.Adj x (w t) → x ∉ Y → G.Adj x (w t) :=
    fun x t h1 h2 h hx => by
      by_contra hh
      exact h ((cadj _ _ (fun e => hx (by rw [e]; exact hwY t h1 h2))).mpr hh)
  rcases hexy with ⟨hex, hey⟩ | ⟨hex, hey⟩
  · refine final w hw (fun t h1 h2 => ⟨t, h1, h2, rfl⟩)
      (fun t h1 h2 => by rw [(hadj t h1 h2).1, hex]) (fun t h1 h2 => by rw [(hadj t h1 h2).2, hey])
      (Or.inr fun t h1 h2 => ?_) (Or.inl fun t h1 h2 => ?_)
    · show G.Adj (a i) (if t = 0 then b i else if t = ℓ then b j else w t)
      rw [if_neg (by omega), if_neg (by omega)]
      exact adjw _ t (by omega) (by omega)
        (fun h => by have := (hai t (by omega) (by omega)).mp h; omega) (haY i)
    · show G.Adj (a j) (if t = 0 then b i else if t = ℓ then b j else w t)
      rw [if_neg (by omega), if_neg (by omega)]
      exact adjw _ t (by omega) (by omega)
        (fun h => by have := (haj t (by omega) (by omega)).mp h; omega) (haY j)
  · refine final (fun t => w (ℓ - t)) hw.rev
      (fun t h1 h2 => ⟨ℓ - t, by omega, by omega, rfl⟩)
      (fun t h1 h2 => by
        show Gᶜ.Adj (b i) (w (ℓ - t)) ↔ t = 1
        rw [(hadj (ℓ - t) (by omega) (by omega)).1, hex]; omega)
      (fun t h1 h2 => by
        show Gᶜ.Adj (b j) (w (ℓ - t)) ↔ t = ℓ - 1
        rw [(hadj (ℓ - t) (by omega) (by omega)).2, hey]; omega)
      (Or.inl fun t h1 h2 => ?_) (Or.inr fun t h1 h2 => ?_)
    · show G.Adj (a i) (if t = 0 then b i else if t = ℓ then b j else w (ℓ - t))
      rw [if_neg (by omega), if_neg (by omega)]
      exact adjw _ (ℓ - t) (by omega) (by omega)
        (fun h => by have := (hai (ℓ - t) (by omega) (by omega)).mp h; omega) (haY i)
    · show G.Adj (a j) (if t = 0 then b i else if t = ℓ then b j else w (ℓ - t))
      rw [if_neg (by omega), if_neg (by omega)]
      exact adjw _ (ℓ - t) (by omega) (by omega)
        (fun h => by have := (haj (ℓ - t) (by omega) (by omega)).mp h; omega) (haY j)

theorem main73 [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : IsBerge G) (R : Fin 3 → List V) (a b : Fin 3 → V) (hR : IsPrism G R)
    (ha : ∀ i, (R i).head? = some (a i)) (hb : ∀ i, (R i).getLast? = some (b i))
    (Y : Set V) (hY : IsConnectedSet Gᶜ Y) (hYK : ∀ v ∈ pverts R, v ∉ Y)
    (hlong : ∀ i, 3 ≤ (R i).length) (hsat : ∀ y ∈ Y, IsMajor G a b y) :
    Saturates a b {x | IsCompleteTo G x Y} := by
  classical
  have haY : ∀ m, a m ∉ Y := fun m => hYK _ ⟨m, List.mem_of_mem_head? (ha m)⟩
  have hbY : ∀ m, b m ∉ Y := fun m => hYK _ ⟨m, List.mem_of_getLast? (hb m)⟩
  by_contra hnot
  have hex : ∃ L, Good G Y a b L := by
    unfold Saturates at hnot
    rcases not_and_or.mp hnot with h | h
    · obtain ⟨L, u, i, j, hij, hu, hY', h0, hL⟩ := exists_good_gen G Y hY a haY h
      exact ⟨L, u, hu, hY', i, j, hij, Or.inl ⟨h0, hL⟩⟩
    · obtain ⟨L, u, i, j, hij, hu, hY', h0, hL⟩ := exists_good_gen G Y hY b hbY h
      exact ⟨L, u, hu, hY', i, j, hij, Or.inr ⟨h0, hL⟩⟩
  obtain ⟨w, hw, hwY, i, j, hij, hends⟩ := Nat.find_spec hex
  have hmin : ∀ L < Nat.find hex, ¬ Good G Y a b L := fun L h => Nat.find_min hex h
  rcases hends with ⟨h0, hl⟩ | ⟨h0, hl⟩
  · exact key G hG R a b hR ha hb Y hYK hlong hsat _ w hw hwY i j hij h0 hl hmin
  · exact key G hG (revP R) b a (prism_rev hR) (fun m => by simp [revP, hb])
      (fun m => by simp [revP, ha]) Y (fun v hv => hYK v (pverts_rev.mp hv))
      (fun m => by simp [revP, hlong]) (fun y hy => major_swap.mpr (hsat y hy)) _ w hw hwY i j hij
      h0 hl (fun L h hg => hmin L h (good_swap hg))

end SPGT.S10c

theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : IsBerge G) (R : Fin 3 → List V) (a b : Fin 3 → V) (hR : IsPrism G R)
    (ha : ∀ i, (R i).head? = some (a i)) (hb : ∀ i, (R i).getLast? = some (b i))
    (Y : Set V) (hY : IsConnectedSet Gᶜ Y) (hYK : ∀ v ∈ pverts R, v ∉ Y)
    (hlong : ∀ i, 3 ≤ (R i).length) (hsat : ∀ y ∈ Y, IsMajor G a b y) :
    Saturates a b {x | IsCompleteTo G x Y} :=
  SPGT.S10c.main73 G hG R a b hR ha hb Y hY hYK hlong hsat
