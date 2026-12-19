-- Prove2me | solution 1 for CPT2.core_correct
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T16:09:33.919678+00:00
-- url     : https://prove2.me/submissions/49530eb7-7a6b-459c-9a94-9122f2fd8b81

import Definitions.hex_83.hex_3c.Def_CPT2_Core
import Theorems.hex_bb.hex_25.Thm_CarbonPricingTraffic_theorem_5_3_below_budget
import Theorems.hex_41.hex_91.Thm_CarbonPricingTraffic_lemma_5_2_qp_solvable
import Theorems.hex_11.hex_4a.Thm_CarbonPricingTraffic_equilibrium_edge_loads_unique
import Theorems.hex_1f.hex_5f.Thm_CarbonPricingTraffic_theorem_5_1_lambda_max
import Definitions.hex_6e.hex_ae.Def_EllipsoidGLS_Rounded_Basic
import Theorems.hex_c0.hex_96.Thm_EllipsoidGLS_Rounded_theorem_2_4
import Theorems.hex_27.hex_cc.Thm_EllipsoidGLS_Rounded_lemma_2_1
import Theorems.hex_0c.hex_72.Thm_EllipsoidGLS_Rounded_eq_32
import Theorems.hex_d4.hex_f2.Thm_EllipsoidGLS_Rounded_volume_ellipsoidBall
import Theorems.hex_42.hex_3a.Thm_PLCMarkets_Rationality_LP_exists_rat_point_bitSize
import Theorems.hex_6c.hex_ee.Thm_IntConeFPT_lp_oracle_toolkit
import Theorems.hex_3d.hex_15.Thm_CarbonPricingTraffic_minimal_price_rational
import Theorems.hex_d8.hex_9d.Thm_ProperEqExtensive_PPADRed_ratRound_spec

section
namespace CPT2
open CarbonPricingTraffic Set Filter Topology
def EdgeOK (bp sl of : List ℝ) (m : ℝ) : Prop :=
  sl.length = bp.length + 1 ∧ of.length = bp.length + 1 ∧ (∀ s ∈ bp, 0 < s) ∧
    bp.Pairwise (· < ·) ∧ 0 < m ∧ (∀ s ∈ sl, m ≤ s) ∧
    ContinuousOn (ecostG bp sl of) (Set.Ici 0) ∧ StrictMonoOn (ecostG bp sl of) (Set.Ici 0) ∧
    ∀ z, 0 ≤ z → 0 ≤ ecostG bp sl of z
namespace EDGE
theorem lsum_range (n : ℕ) (g : ℕ → ℝ) : ((List.range n).map g).sum = ∑ k ∈ Finset.range n, g k := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp
theorem piece_char : ∀ (l : List ℝ), l.Pairwise (· < ·) → ∀ x : ℝ,
    (∀ i < (l.filter (fun s => decide (s ≤ x))).length, l.getD i 0 ≤ x) ∧
    ∀ i, (l.filter (fun s => decide (s ≤ x))).length ≤ i → i < l.length → x < l.getD i 0
  | [], _, x => by simp
  | a :: t, hl, x => by
    rw [List.pairwise_cons] at hl
    obtain ⟨ih1, ih2⟩ := piece_char t hl.2 x
    by_cases ha : a ≤ x
    · rw [List.filter_cons_of_pos (by simpa using ha), List.length_cons]
      refine ⟨fun i hi => ?_, fun i hi hi' => ?_⟩
      · cases i with
        | zero => simpa using ha
        | succ j => simpa using ih1 j (by omega)
      · cases i with
        | zero => omega
        | succ j => simpa using ih2 j (by omega) (by simpa using hi')
    · have hnil : t.filter (fun s => decide (s ≤ x)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro b hb
        have := hl.1 b hb
        simp only [decide_eq_true_eq]; intro hbx; exact ha (by linarith)
      rw [List.filter_cons_of_neg (by simpa using ha), hnil]
      refine ⟨fun i hi => by simp at hi, fun i _ hi' => ?_⟩
      cases i with
      | zero => simpa using lt_of_not_ge ha
      | succ j =>
        have hj : j < t.length := by simpa using hi'
        have hmem := List.getElem_mem hj
        have := hl.1 _ hmem
        simp only [List.getD_cons_succ, List.getD_eq_getElem _ _ hj]
        linarith [lt_of_not_ge ha]
theorem pieceIdx_le (bp : List ℝ) (x : ℝ) : pieceIdx bp x ≤ bp.length :=
  List.length_filter_le _ _
section
variable {bp sl of : List ℝ} {m : ℝ} (h : EdgeOK bp sl of m)
include h
theorem lo_nonneg (k : ℕ) : 0 ≤ (0 :: bp).getD k 0 := by
  cases k with
  | zero => simp
  | succ j =>
    simp only [List.getD_cons_succ]
    by_cases hj : j < bp.length
    · rw [List.getD_eq_getElem _ _ hj]; exact (h.2.2.1 _ (List.getElem_mem hj)).le
    · rw [List.getD_eq_default _ _ (by omega)]
theorem lo_lt_bp (k : ℕ) (hk : k < bp.length) : (0 :: bp).getD k 0 < bp.getD k 0 := by
  rw [List.getD_eq_getElem _ _ hk]
  cases k with
  | zero => simpa using h.2.2.1 _ (List.getElem_mem hk)
  | succ j =>
    simp only [List.getD_cons_succ]
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact List.pairwise_iff_getElem.mp h.2.2.2.1 j (j+1) (by omega) hk (by omega)
theorem active_iff (x : ℝ) (hx : 0 ≤ x) (k : ℕ) (hk : k ≤ bp.length) :
    ((0 :: bp).getD k 0 ≤ x ∧ (k < bp.length → x < bp.getD k 0)) ↔ k = pieceIdx bp x := by
  have hx0 := piece_char bp h.2.2.2.1 x
  have hle := pieceIdx_le bp x
  unfold pieceIdx at hle ⊢
  set k0 := (bp.filter (fun s => decide (s ≤ x))).length with hk0
  obtain ⟨c1, c2⟩ := hx0
  constructor
  · rintro ⟨h1, h2⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact absurd (c1 k hlt) (not_le.mpr (h2 (by omega)))
    · cases k with
      | zero => omega
      | succ j =>
        simp only [List.getD_cons_succ] at h1
        exact absurd h1 (not_le.mpr (c2 j (by omega) (by omega)))
  · rintro rfl
    refine ⟨?_, fun hk' => c2 _ le_rfl hk'⟩
    cases hk0' : k0 with
    | zero => simpa using hx
    | succ j =>
      simp only [List.getD_cons_succ]
      exact c1 j (by omega)
theorem slope_ge (x : ℝ) : m ≤ sl.getD (pieceIdx bp x) 0 := by
  have hl : pieceIdx bp x < sl.length := by have := pieceIdx_le bp x; rw [h.1]; omega
  rw [List.getD_eq_getElem _ _ hl]
  exact h.2.2.2.2.2.1 _ (List.getElem_mem hl)
end
theorem ev_right (x : ℝ) : ∀ l : List ℝ, ∀ᶠ z in 𝓝[≥] x, ∀ s ∈ l, s ≤ z → s ≤ x
  | [] => Eventually.of_forall (by simp)
  | a :: t => by
    have ha : ∀ᶠ z in 𝓝[≥] x, a ≤ z → a ≤ x := by
      by_cases hax : a ≤ x
      · exact Eventually.of_forall fun _ _ => hax
      · have : Iio a ∈ 𝓝[≥] x := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_of_not_ge hax))
        filter_upwards [this] with z hz hz'
        exact absurd hz' (not_le.mpr hz)
    filter_upwards [ha, ev_right x t] with z h1 h2
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hs
    · exact h1
    · exact h2 s hs
theorem pieceIdx_ev (bp : List ℝ) (x : ℝ) : ∀ᶠ z in 𝓝[≥] x, pieceIdx bp z = pieceIdx bp x := by
  filter_upwards [ev_right x bp, self_mem_nhdsWithin] with z h1 h2
  unfold pieceIdx
  congr 1
  apply List.filter_congr
  intro s hs
  simp only [decide_eq_decide]
  exact ⟨h1 s hs, fun h3 => h3.trans h2⟩
theorem cost_rderiv (bp sl of : List ℝ) (x : ℝ) :
    HasDerivWithinAt (ecostG bp sl of) (sl.getD (pieceIdx bp x) 0) (Ici x) x := by
  have hlin : HasDerivWithinAt (fun z => sl.getD (pieceIdx bp x) 0 * z + of.getD (pieceIdx bp x) 0)
      (sl.getD (pieceIdx bp x) 0) (Ici x) x := by
    have := ((hasDerivAt_id x).const_mul (sl.getD (pieceIdx bp x) 0)).add_const
      (of.getD (pieceIdx bp x) 0)
    simpa using this.hasDerivWithinAt
  refine hlin.congr_of_eventuallyEq ?_ rfl
  filter_upwards [pieceIdx_ev bp x] with z hz
  simp only [ecostG, hz]
section
variable {bp sl of : List ℝ} {m : ℝ} (h : EdgeOK bp sl of m)
include h
theorem cost_growth (u s : ℝ) (hu : 0 ≤ u) (hus : u ≤ s) :
    ecostG bp sl of u + m * (s - u) ≤ ecostG bp sl of s := by
  have key := image_le_of_deriv_right_le_deriv_boundary (a := u) (b := s)
    (f := fun x => ecostG bp sl of u + m * (x - u)) (f' := fun _ => m)
    (by fun_prop)
    (fun x _ => by
      have := ((hasDerivAt_id x).sub_const u).const_mul m |>.const_add (ecostG bp sl of u)
      simpa using this.hasDerivWithinAt)
    (B := ecostG bp sl of) (B' := fun x => sl.getD (pieceIdx bp x) 0)
    (by simp)
    (h.2.2.2.2.2.2.1.mono (fun z hz => le_trans hu hz.1))
    (fun x _ => cost_rderiv bp sl of x)
    (fun x _ => slope_ge h x)
  exact key ⟨hus, le_rfl⟩
end
theorem pieceInt_eq (bp sl of : List ℝ) (z : ℝ) (k : ℕ) :
    pieceIntG bp sl of z k =
      sl.getD k 0 * ((max ((0 :: bp).getD k 0) (if k < bp.length then min (bp.getD k 0) z else z)) ^ 2
          - ((0 :: bp).getD k 0) ^ 2) / 2 +
        of.getD k 0 * (max ((0 :: bp).getD k 0) (if k < bp.length then min (bp.getD k 0) z else z)
          - (0 :: bp).getD k 0) := by
  unfold pieceIntG
  generalize (if k < bp.length then min (bp.getD k 0) z else z) = H
  split_ifs with hc
  · rw [max_eq_right hc.le]
  · rw [max_eq_left (not_lt.mp hc)]; ring
theorem pieceInt_cont (bp sl of : List ℝ) (k : ℕ) : Continuous (fun z => pieceIntG bp sl of z k) := by
  have : (fun z => pieceIntG bp sl of z k) = fun z => sl.getD k 0 * ((max ((0 :: bp).getD k 0)
      (if k < bp.length then min (bp.getD k 0) z else z)) ^ 2 - ((0 :: bp).getD k 0) ^ 2) / 2 +
        of.getD k 0 * (max ((0 :: bp).getD k 0) (if k < bp.length then min (bp.getD k 0) z else z)
          - (0 :: bp).getD k 0) := funext fun z => pieceInt_eq bp sl of z k
  rw [this]
  by_cases hk : k < bp.length
  · simp only [hk, if_true]; fun_prop
  · simp only [hk, if_false]; fun_prop
theorem pot_cont (bp sl of : List ℝ) : Continuous (epotG bp sl of) := by
  have : epotG bp sl of = fun z => ∑ k ∈ Finset.range (bp.length + 1), pieceIntG bp sl of z k :=
    funext fun z => lsum_range _ _
  rw [this]
  exact continuous_finsetSum _ fun k _ => pieceInt_cont bp sl of k
theorem poly_deriv (A M ζ x : ℝ) :
    HasDerivAt (fun x => A * (x - ζ) + M / 2 * (x - ζ) ^ 2) (A + M * (x - ζ)) x := by
  have h1 := (hasDerivAt_id' x).sub_const ζ
  have := (h1.const_mul A).add ((h1.pow 2).const_mul (M / 2))
  exact this.congr_deriv (by norm_num; ring)
section
variable {bp sl of : List ℝ} {m : ℝ} (h : EdgeOK bp sl of m)
include h
theorem pieceInt_rderiv (x : ℝ) (hx : 0 ≤ x) (k : ℕ) (hk : k ≤ bp.length) :
    HasDerivWithinAt (fun z => pieceIntG bp sl of z k)
      (if k = pieceIdx bp x then sl.getD k 0 * x + of.getD k 0 else 0) (Ici x) x := by
  set lo := (0 :: bp).getD k 0 with hlo
  set a := sl.getD k 0
  set b := of.getD k 0
  by_cases hk0 : k = pieceIdx bp x
  · rw [if_pos hk0]
    have hact := (active_iff h x hx k hk).mpr hk0
    have hG : HasDerivWithinAt (fun z => a * (z ^ 2 - lo ^ 2) / 2 + b * (z - lo)) (a * x + b) (Ici x) x := by
      have h1 := (hasDerivAt_id' x).sub_const lo
      have h2 := (((hasDerivAt_id' x).pow 2).sub_const (lo ^ 2)).const_mul a |>.div_const 2
      have := h2.add (h1.const_mul b)
      exact (this.congr_deriv (by norm_num; ring)).hasDerivWithinAt
    have hpt : ∀ z, x ≤ z → (k < bp.length → z ≤ bp.getD k 0) →
        pieceIntG bp sl of z k = a * (z ^ 2 - lo ^ 2) / 2 + b * (z - lo) := by
      intro z hz hzk
      rw [pieceInt_eq]
      have hH : (if k < bp.length then min (bp.getD k 0) z else z) = z := by
        split_ifs with hk'
        · exact min_eq_right (hzk hk')
        · rfl
      rw [hH, max_eq_right (hact.1.trans hz)]
    refine hG.congr_of_eventuallyEq ?_ (hpt x le_rfl fun hk' => (hact.2 hk').le)
    by_cases hk' : k < bp.length
    · have : Iio (bp.getD k 0) ∈ 𝓝[≥] x := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (hact.2 hk'))
      filter_upwards [this, self_mem_nhdsWithin] with z hz1 hz2
      exact hpt z hz2 fun _ => le_of_lt hz1
    · filter_upwards [self_mem_nhdsWithin] with z hz2
      exact hpt z hz2 fun h' => absurd h' hk'
  · rw [if_neg hk0]
    have hact : ¬ ((0 :: bp).getD k 0 ≤ x ∧ (k < bp.length → x < bp.getD k 0)) :=
      fun h' => hk0 ((active_iff h x hx k hk).mp h')
    rw [not_and_or] at hact
    rcases hact with hlx | hbk
    · have hlx := lt_of_not_ge hlx
      have hpt : ∀ z, z < lo → pieceIntG bp sl of z k = 0 := by
        intro z hz
        rw [pieceInt_eq]
        have : (if k < bp.length then min (bp.getD k 0) z else z) ≤ z := by
          split_ifs
          · exact min_le_right _ _
          · exact le_rfl
        rw [max_eq_left (by linarith)]; ring
      refine (hasDerivWithinAt_const x (Ici x) (0 : ℝ)).congr_of_eventuallyEq ?_ (hpt x hlx)
      have : Iio lo ∈ 𝓝[≥] x := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hlx)
      filter_upwards [this] with z hz
      exact hpt z hz
    · rw [Classical.not_imp] at hbk
      obtain ⟨hk', hbx⟩ := hbk
      have hbx := not_lt.mp hbx
      set C := a * ((max lo (bp.getD k 0)) ^ 2 - lo ^ 2) / 2 + b * (max lo (bp.getD k 0) - lo)
      have hpt : ∀ z, x ≤ z → pieceIntG bp sl of z k = C := by
        intro z hz
        rw [pieceInt_eq, if_pos hk', min_eq_left (hbx.trans hz)]
      refine (hasDerivWithinAt_const x (Ici x) C).congr_of_eventuallyEq ?_ (hpt x le_rfl)
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact hpt z hz
theorem pot_rderiv (x : ℝ) (hx : 0 ≤ x) :
    HasDerivWithinAt (epotG bp sl of) (ecostG bp sl of x) (Ici x) x := by
  have hf : epotG bp sl of = fun z => ∑ k ∈ Finset.range (bp.length + 1), pieceIntG bp sl of z k :=
    funext fun z => lsum_range _ _
  rw [hf]
  have := HasDerivWithinAt.fun_sum (u := Finset.range (bp.length + 1))
    (A := fun k z => pieceIntG bp sl of z k) (s := Ici x) (x := x)
    (fun k hk => pieceInt_rderiv h x hx k (by have := Finset.mem_range.mp hk; omega))
  have hval : (∑ i ∈ Finset.range (bp.length + 1),
      if i = pieceIdx bp x then sl.getD i 0 * x + of.getD i 0 else 0) = ecostG bp sl of x := by
    rw [Finset.sum_ite_eq', if_pos (Finset.mem_range.mpr (by have := pieceIdx_le bp x; omega))]
    rfl
  rw [hval] at this
  exact this
theorem gap (ℓ ζ : ℝ) (hℓ : 0 ≤ ℓ) (hζ : 0 ≤ ζ) :
    epotG bp sl of ζ + ecostG bp sl of ζ * (ℓ - ζ) + m / 2 * (ℓ - ζ) ^ 2 ≤ epotG bp sl of ℓ := by
  rcases le_total ζ ℓ with hzl | hlz
  · have key := image_le_of_deriv_right_le_deriv_boundary (a := ζ) (b := ℓ)
      (f := fun x => epotG bp sl of ζ + (ecostG bp sl of ζ * (x - ζ) + m / 2 * (x - ζ) ^ 2))
      (f' := fun x => ecostG bp sl of ζ + m * (x - ζ))
      (by fun_prop)
      (fun x _ => ((poly_deriv _ m ζ x).const_add _).hasDerivWithinAt)
      (B := epotG bp sl of) (B' := ecostG bp sl of)
      (by simp)
      (pot_cont bp sl of).continuousOn
      (fun x hx => pot_rderiv h x (hζ.trans hx.1))
      (fun x hx => by have := cost_growth h ζ x hζ hx.1; linarith)
    have := key ⟨hzl, le_rfl⟩
    linarith
  · have key := image_le_of_deriv_right_le_deriv_boundary (a := ℓ) (b := ζ)
      (f := fun x => epotG bp sl of x - (ecostG bp sl of ζ * (x - ζ) + m / 2 * (x - ζ) ^ 2))
      (f' := fun x => ecostG bp sl of x - (ecostG bp sl of ζ + m * (x - ζ)))
      (by have := pot_cont bp sl of; fun_prop)
      (fun x hx => (pot_rderiv h x (hℓ.trans hx.1)).sub (poly_deriv _ m ζ x).hasDerivWithinAt)
      (B := fun _ => epotG bp sl of ℓ - (ecostG bp sl of ζ * (ℓ - ζ) + m / 2 * (ℓ - ζ) ^ 2))
      (B' := fun _ => 0)
      le_rfl
      continuousOn_const
      (fun x _ => hasDerivWithinAt_const _ _ _)
      (fun x hx => by have := cost_growth h x ζ (hℓ.trans hx.1) hx.2.le; linarith)
    have := key ⟨hlz, le_rfl⟩
    nlinarith
end
end EDGE
namespace EDGE
theorem pieceIdx_cast (bp : List ℚ) (z : ℚ) :
    pieceIdx (bp.map (fun q : ℚ => (q : ℝ))) (z : ℝ) = pieceIdx bp z := by
  unfold pieceIdx
  rw [List.filter_map, List.length_map]
  congr 2
  funext s
  simp [Function.comp, Rat.cast_le]
theorem getD_cast (l : List ℚ) (n : ℕ) (d : ℚ) :
    (l.map (fun q : ℚ => (q : ℝ))).getD n (d : ℝ) = ((l.getD n d : ℚ) : ℝ) :=
  List.getD_map l d (fun q : ℚ => (q : ℝ))
theorem getD_cast0 (l : List ℚ) (n : ℕ) :
    (l.map (fun q : ℚ => (q : ℝ))).getD n 0 = ((l.getD n 0 : ℚ) : ℝ) := by
  rw [← getD_cast]; simp
theorem getD_cast1 (l : List ℚ) (n : ℕ) :
    (l.map (fun q : ℚ => (q : ℝ))).getD n 1 = ((l.getD n 1 : ℚ) : ℝ) := by
  rw [← getD_cast]; simp
end EDGE
theorem ecostG_cast (bp sl of : List ℚ) (z : ℚ) :
    ((ecostG bp sl of z : ℚ) : ℝ) =
      ecostG (bp.map (fun q : ℚ => (q : ℝ))) (sl.map (fun q : ℚ => (q : ℝ)))
        (of.map (fun q : ℚ => (q : ℝ))) (z : ℝ) := by
  unfold ecostG
  rw [EDGE.pieceIdx_cast, EDGE.getD_cast0, EDGE.getD_cast0]
  push_cast; ring
theorem einvG_cast (bp sl of : List ℚ) (y : ℚ) :
    ((einvG bp sl of y : ℚ) : ℝ) =
      einvG (bp.map (fun q : ℚ => (q : ℝ))) (sl.map (fun q : ℚ => (q : ℝ)))
        (of.map (fun q : ℚ => (q : ℝ))) (y : ℝ) := by
  have hk : ((bp.map (fun q : ℚ => (q : ℝ))).filter (fun s => decide
      (ecostG (bp.map (fun q : ℚ => (q : ℝ))) (sl.map (fun q : ℚ => (q : ℝ)))
        (of.map (fun q : ℚ => (q : ℝ))) s ≤ (y : ℝ)))).length =
      (bp.filter (fun s => decide (ecostG bp sl of s ≤ y))).length := by
    rw [List.filter_map, List.length_map]
    congr 2
    funext s
    simp only [Function.comp, ← ecostG_cast, Rat.cast_le]
  have h0 : ecostG (bp.map (fun q : ℚ => (q : ℝ))) (sl.map (fun q : ℚ => (q : ℝ)))
        (of.map (fun q : ℚ => (q : ℝ))) 0 = ((ecostG bp sl of 0 : ℚ) : ℝ) := by
    rw [ecostG_cast]; simp
  unfold einvG
  rw [h0, hk, EDGE.getD_cast0, EDGE.getD_cast1]
  by_cases h : y ≤ ecostG bp sl of 0
  · rw [if_pos h, if_pos (by exact_mod_cast h)]; simp
  · rw [if_neg h, if_neg (by exact_mod_cast h)]; push_cast; ring
theorem epotG_cast (bp sl of : List ℚ) (z : ℚ) :
    ((epotG bp sl of z : ℚ) : ℝ) =
      epotG (bp.map (fun q : ℚ => (q : ℝ))) (sl.map (fun q : ℚ => (q : ℝ)))
        (of.map (fun q : ℚ => (q : ℝ))) (z : ℝ) := by
  unfold epotG
  rw [List.length_map]
  have : ∀ l : List ℕ, (((l.map (pieceIntG bp sl of z)).sum : ℚ) : ℝ) =
      (l.map (pieceIntG (bp.map (fun q : ℚ => (q : ℝ))) (sl.map (fun q : ℚ => (q : ℝ)))
        (of.map (fun q : ℚ => (q : ℝ))) (z : ℝ))).sum := by
    intro l
    induction l with
    | nil => simp
    | cons k t ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [Rat.cast_add, ih]
      congr 1
      have hlo : ((0 :: bp.map (fun q : ℚ => (q : ℝ)))).getD k 0 = (((0 :: bp).getD k 0 : ℚ) : ℝ) := by
        rw [show (0 : ℝ) :: bp.map (fun q : ℚ => (q : ℝ)) = (0 :: bp).map (fun q : ℚ => (q : ℝ)) by simp,
          EDGE.getD_cast0]
      have hH : (if k < (bp.map (fun q : ℚ => (q : ℝ))).length then
            min ((bp.map (fun q : ℚ => (q : ℝ))).getD k 0) (z : ℝ) else (z : ℝ)) =
          (((if k < bp.length then min (bp.getD k 0) z else z) : ℚ) : ℝ) := by
        rw [List.length_map, EDGE.getD_cast0]
        split_ifs <;> push_cast <;> rfl
      unfold pieceIntG
      rw [hlo, hH, EDGE.getD_cast0, EDGE.getD_cast0]
      generalize (if k < bp.length then min (bp.getD k 0) z else z) = Hq
      split_ifs with h1 h2 h2
      · push_cast; ring
      · exact absurd (by exact_mod_cast h1) h2
      · exact absurd (by exact_mod_cast h2) h1
      · simp
  exact this _
theorem econjG_cast (bp sl of : List ℚ) (y : ℚ) :
    ((econjG bp sl of y : ℚ) : ℝ) =
      econjG (bp.map (fun q : ℚ => (q : ℝ))) (sl.map (fun q : ℚ => (q : ℝ)))
        (of.map (fun q : ℚ => (q : ℝ))) (y : ℝ) := by
  unfold econjG
  push_cast
  rw [epotG_cast, einvG_cast]
namespace EDGE
theorem filter_ofFn_length {n : ℕ} (f : Fin n → ℝ) (p : ℝ → Prop) [DecidablePred p] :
    ((List.ofFn f).filter (fun s => decide (p s))).length =
      (Finset.univ.filter (fun k : Fin n => p (f k))).card := by
  rw [List.ofFn_eq_map, List.filter_map, List.length_map, Fin.univ_def]
  simp only [Finset.filter, Finset.card_mk, Multiset.filter_coe, Multiset.coe_card]
  rfl
end EDGE
theorem travelCost_eq (N : PANetwork) (e : Fin N.nE) (z : ℝ) :
    N.travelCost e z = ecostG (bpL N e) (slL N e) (ofL N e) z := by
  have hk : pieceIdx (bpL N e) z = (N.piece e z : ℕ) := by
    unfold pieceIdx bpL PANetwork.piece
    rw [EDGE.filter_ofFn_length]
  have hlt : pieceIdx (bpL N e) z < N.K + 1 := hk ▸ (N.piece e z).2
  unfold PANetwork.travelCost ecostG
  rw [List.getD_eq_getElem _ _ (by simp [slL]; omega),
    List.getD_eq_getElem _ _ (by simp [ofL]; omega)]
  simp only [slL, ofL, List.getElem_ofFn]
  congr 3 <;> exact Fin.ext hk.symm
theorem toInp_edge (D : RatNetwork) (B : ℚ) (e : Fin D.nE) :
    ((toInp D B).edge e).bp.map (fun q : ℚ => (q : ℝ)) = bpL D.toPANetwork e ∧
    ((toInp D B).edge e).sl.map (fun q : ℚ => (q : ℝ)) = slL D.toPANetwork e ∧
    ((toInp D B).edge e).of.map (fun q : ℚ => (q : ℝ)) = ofL D.toPANetwork e ∧
    (((toInp D B).edge e).g : ℝ) = D.toPANetwork.ext e ∧
    ((toInp D B).edge e).tl = (D.tail e : ℕ) ∧ ((toInp D B).edge e).hd = (D.head e : ℕ) := by
  have h : (toInp D B).edge e = (((D.tail e : ℕ), (D.head e : ℕ), List.ofFn (D.bp e),
      List.ofFn (D.slope e), List.ofFn (D.offset e), D.ext e) : Edge) := by
    unfold Inp.edge Inp.E toInp
    rw [List.getD_eq_getElem _ _ (by simp)]
    simp
  rw [h]
  simp [Edge.bp, Edge.sl, Edge.of, Edge.g, Edge.tl, Edge.hd, bpL, slL, ofL, List.map_ofFn,
    RatNetwork.toPANetwork, Function.comp_def]
namespace EDGE
theorem foldl_min_le (l : List ℚ) : ∀ a : ℚ, l.foldl min a ≤ a ∧ ∀ x ∈ l, l.foldl min a ≤ x := by
  induction l with
  | nil => intro a; simp
  | cons b t ih =>
    intro a
    simp only [List.foldl_cons, List.mem_cons]
    obtain ⟨h1, h2⟩ := ih (min a b)
    refine ⟨h1.trans (min_le_left _ _), ?_⟩
    rintro x (rfl | hx)
    · exact h1.trans (min_le_right _ _)
    · exact h2 x hx
theorem foldl_min_pos (l : List ℚ) (hl : ∀ x ∈ l, 0 < x) : ∀ a : ℚ, 0 < a → 0 < l.foldl min a := by
  induction l with
  | nil => intro a ha; simpa
  | cons b t ih =>
    intro a ha
    simp only [List.foldl_cons]
    exact ih (fun x hx => hl x (by simp [hx])) _ (lt_min ha (hl b (by simp)))
end EDGE
theorem cm0_spec (D : RatNetwork) (B : ℚ) (hD : D.toPANetwork.WellFormed) :
    0 < cm0 (toInp D B) ∧ cm0 (toInp D B) ≤ 1 ∧ ∀ e k, (cm0 (toInp D B) : ℝ) ≤ D.toPANetwork.slope e k := by
  have hmem : ∀ x ∈ (toInp D B).E.flatMap Edge.sl, ∃ e k, x = D.slope e k := by
    intro x hx
    simp only [Inp.E, toInp, List.mem_flatMap, List.mem_ofFn] at hx
    obtain ⟨a, ⟨e, rfl⟩, hx⟩ := hx
    simp only [Edge.sl, List.mem_ofFn] at hx
    obtain ⟨k, rfl⟩ := hx
    exact ⟨e, k, rfl⟩
  have hpos : ∀ x ∈ (toInp D B).E.flatMap Edge.sl, 0 < x := by
    intro x hx
    obtain ⟨e, k, rfl⟩ := hmem x hx
    have := hD.2.2.2.2.1 e k
    simp only [RatNetwork.toPANetwork] at this
    exact_mod_cast this
  refine ⟨EDGE.foldl_min_pos _ hpos 1 one_pos, (EDGE.foldl_min_le _ 1).1, fun e k => ?_⟩
  have hin : D.slope e k ∈ (toInp D B).E.flatMap Edge.sl := by
    simp only [Inp.E, toInp, List.mem_flatMap, List.mem_ofFn]
    exact ⟨_, ⟨e, rfl⟩, show D.slope e k ∈ List.ofFn (D.slope e) from List.mem_ofFn.mpr ⟨k, rfl⟩⟩
  have := (EDGE.foldl_min_le _ 1).2 _ hin
  simp only [RatNetwork.toPANetwork]
  exact_mod_cast this
namespace EDGE
section
variable {bp sl of : List ℝ} {m : ℝ} (h : EdgeOK bp sl of m)
include h
theorem inv_of_cost (ℓ : ℝ) (hℓ : 0 ≤ ℓ) : einvG bp sl of (ecostG bp sl of ℓ) = ℓ := by
  rcases hℓ.eq_or_lt with rfl | hpos
  · simp [einvG]
  · have hmono := h.2.2.2.2.2.2.2.1
    have hgt : ecostG bp sl of 0 < ecostG bp sl of ℓ :=
      hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hℓ) hpos
    have hfilt : bp.filter (fun s => decide (ecostG bp sl of s ≤ ecostG bp sl of ℓ)) =
        bp.filter (fun s => decide (s ≤ ℓ)) := by
      apply List.filter_congr
      intro s hs
      simp only [decide_eq_decide]
      exact hmono.le_iff_le (mem_Ici.mpr (h.2.2.1 s hs).le) (mem_Ici.mpr hℓ)
    unfold einvG
    rw [if_neg (not_le.mpr hgt), hfilt]
    have hk : (bp.filter (fun s => decide (s ≤ ℓ))).length < sl.length := by
      have := List.length_filter_le (fun s => decide (s ≤ ℓ)) bp; rw [h.1]; omega
    have hsl := slope_ge h ℓ
    unfold pieceIdx at hsl
    rw [List.getD_eq_getElem _ _ hk] at hsl ⊢
    have hm := h.2.2.2.2.1
    have hne : sl[(bp.filter (fun s => decide (s ≤ ℓ))).length] ≠ 0 := by linarith
    show (ecostG bp sl of ℓ - _) / _ = ℓ
    unfold ecostG pieceIdx
    rw [List.getD_eq_getElem _ _ hk]
    field_simp
    ring
theorem surj (y : ℝ) (hy : ecostG bp sl of 0 < y) : ∃ z, 0 ≤ z ∧ ecostG bp sl of z = y := by
  have hm := h.2.2.2.2.1
  set T := (y - ecostG bp sl of 0) / m
  have hT : 0 ≤ T := div_nonneg (by linarith) hm.le
  have hg := cost_growth h 0 T le_rfl hT
  have hmT : m * (T - 0) = y - ecostG bp sl of 0 := by
    simp only [sub_zero, T]; field_simp
  obtain ⟨z, hz, hzy⟩ := intermediate_value_Icc hT
    (h.2.2.2.2.2.2.1.mono (fun w hw => hw.1)) ⟨hy.le, by linarith⟩
  exact ⟨z, hz.1, hzy⟩
theorem inv_spec (y : ℝ) (hy : ecostG bp sl of 0 < y) :
    ecostG bp sl of (einvG bp sl of y) = y ∧ 0 ≤ einvG bp sl of y := by
  obtain ⟨z, hz, rfl⟩ := surj h y hy
  rw [inv_of_cost h z hz]
  exact ⟨rfl, hz⟩
theorem inv_nonneg' (y : ℝ) : 0 ≤ einvG bp sl of y := by
  by_cases hy : y ≤ ecostG bp sl of 0
  · simp [einvG, hy]
  · exact (inv_spec h y (lt_of_not_ge hy)).2
theorem pot_zero : epotG bp sl of 0 = 0 := by
  unfold epotG
  apply List.sum_eq_zero
  intro v hv
  obtain ⟨k, -, rfl⟩ := List.mem_map.mp hv
  unfold pieceIntG
  rw [if_neg]
  have h1 := lo_nonneg h k
  have h2 : (if k < bp.length then min (bp.getD k 0) 0 else (0:ℝ)) ≤ 0 := by
    split_ifs
    · exact min_le_right _ _
    · exact le_rfl
  intro h3
  linarith
theorem fy (ℓ y : ℝ) (hℓ : 0 ≤ ℓ) :
    m / 2 * (ℓ - einvG bp sl of y) ^ 2 ≤ epotG bp sl of ℓ + econjG bp sl of y - y * ℓ := by
  by_cases hy : y ≤ ecostG bp sl of 0
  · have he : einvG bp sl of y = 0 := by simp [einvG, hy]
    have hc : econjG bp sl of y = 0 := by simp [econjG, he, pot_zero h]
    rw [he, hc]
    have := gap h ℓ 0 hℓ le_rfl
    rw [pot_zero h] at this
    have := mul_le_mul_of_nonneg_right hy hℓ
    simp only [sub_zero] at *
    linarith
  · obtain ⟨hcz, hz⟩ := inv_spec h y (lt_of_not_ge hy)
    have hc : econjG bp sl of y = y * einvG bp sl of y - epotG bp sl of (einvG bp sl of y) := rfl
    have := gap h ℓ (einvG bp sl of y) hℓ hz
    rw [hcz] at this
    rw [hc]
    linarith [show y * (ℓ - einvG bp sl of y) = y * ℓ - y * einvG bp sl of y by ring]
theorem inv_le (y : ℝ) : einvG bp sl of y ≤ (|y| + |ecostG bp sl of 0|) / m := by
  have hm := h.2.2.2.2.1
  by_cases hy : y ≤ ecostG bp sl of 0
  · rw [show einvG bp sl of y = 0 by simp [einvG, hy]]
    positivity
  · obtain ⟨hcz, hz⟩ := inv_spec h y (lt_of_not_ge hy)
    have hg := cost_growth h 0 (einvG bp sl of y) le_rfl hz
    rw [hcz] at hg
    rw [le_div_iff₀ hm]
    have := le_abs_self y
    have := neg_abs_le (ecostG bp sl of 0)
    nlinarith
theorem conj_sup (y ℓ : ℝ) (hℓ : 0 ≤ ℓ) : y * ℓ - epotG bp sl of ℓ ≤ econjG bp sl of y := by
  have := fy h ℓ y hℓ
  have : 0 ≤ m / 2 * (ℓ - einvG bp sl of y) ^ 2 := mul_nonneg (by linarith [h.2.2.2.2.1]) (sq_nonneg _)
  linarith
theorem conj_cont : Continuous (econjG bp sl of) := by
  have hm := h.2.2.2.2.1
  rw [continuous_iff_continuousAt]
  intro y
  set K := (|y| + 1 + |ecostG bp sl of 0|) / m
  refine continuousAt_of_locally_lipschitz one_pos K (fun y' hy' => ?_)
  rw [Real.dist_eq] at hy' ⊢
  rw [Real.dist_eq]
  have hyy : |y'| ≤ |y| + 1 := by
    have := abs_sub_abs_le_abs_sub y' y; linarith
  have hz1 := inv_nonneg' h y
  have hz2 := inv_nonneg' h y'
  have hK1 : einvG bp sl of y ≤ K := (inv_le h y).trans
    (div_le_div_of_nonneg_right (by linarith) hm.le)
  have hK2 : einvG bp sl of y' ≤ K := (inv_le h y').trans
    (div_le_div_of_nonneg_right (by linarith) hm.le)
  have hA1 := conj_sup h y' (einvG bp sl of y) hz1
  have hA2 := conj_sup h y (einvG bp sl of y') hz2
  have hc1 : econjG bp sl of y = y * einvG bp sl of y - epotG bp sl of (einvG bp sl of y) := rfl
  have hc2 : econjG bp sl of y' = y' * einvG bp sl of y' - epotG bp sl of (einvG bp sl of y') := rfl
  set ζ := einvG bp sl of y
  set ζ' := einvG bp sl of y'
  set A := econjG bp sl of y' - econjG bp sl of y
  have l1 : ζ * (y' - y) ≤ A := by simp only [A]; linarith
  have l2 : A ≤ ζ' * (y' - y) := by simp only [A]; linarith
  rw [abs_le]
  rcases le_total 0 (y' - y) with hd | hd
  · rw [abs_of_nonneg hd]
    constructor <;> nlinarith
  · rw [abs_of_nonpos hd]
    constructor <;> nlinarith
end
end EDGE
theorem edge_fy {bp sl of : List ℝ} {m : ℝ} (h : EdgeOK bp sl of m) (ℓ y : ℝ) (hℓ : 0 ≤ ℓ) :
    m / 2 * (ℓ - einvG bp sl of y) ^ 2 ≤ epotG bp sl of ℓ + econjG bp sl of y - y * ℓ :=
  EDGE.fy h ℓ y hℓ
theorem edge_inv {bp sl of : List ℝ} {m : ℝ} (h : EdgeOK bp sl of m) (ℓ : ℝ) (hℓ : 0 ≤ ℓ) :
    einvG bp sl of (ecostG bp sl of ℓ) = ℓ :=
  EDGE.inv_of_cost h ℓ hℓ
theorem edge_inv_nonneg {bp sl of : List ℝ} {m : ℝ} (h : EdgeOK bp sl of m) (y : ℝ) :
    0 ≤ einvG bp sl of y :=
  EDGE.inv_nonneg' h y
theorem edge_pot_zero {bp sl of : List ℝ} {m : ℝ} (h : EdgeOK bp sl of m) :
    epotG bp sl of 0 = 0 :=
  EDGE.pot_zero h
theorem edge_conj_cont {bp sl of : List ℝ} {m : ℝ} (h : EdgeOK bp sl of m) :
    Continuous (econjG bp sl of) :=
  EDGE.conj_cont h
theorem edgeOK_of_wf (N : PANetwork) (hN : N.WellFormed) (e : Fin N.nE) (m : ℝ) (hm : 0 < m)
    (hms : ∀ k, m ≤ N.slope e k) : EdgeOK (bpL N e) (slL N e) (ofL N e) m := by
  have hc : ecostG (bpL N e) (slL N e) (ofL N e) = N.travelCost e :=
    funext fun z => (travelCost_eq N e z).symm
  refine ⟨by simp [slL, bpL], by simp [ofL, bpL], ?_, ?_, hm, ?_, ?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hs
    exact hN.2.2.1 e k
  · exact List.pairwise_ofFn.mpr fun i j hij => hN.2.2.2.1 e hij
  · intro s hs
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hs
    exact hms k
  · rw [hc]; exact hN.2.2.2.2.2.2.1 e
  · rw [hc]; exact hN.2.2.2.2.2.2.2.1 e
  · rw [hc]; exact hN.2.2.2.2.2.2.2.2 e
end CPT2
end

section
namespace CPT2
open CarbonPricingTraffic
def MinPrice (D : RatNetwork) (B : ℚ) (hD : D.toPANetwork.WellFormed) (q : ℝ) : Prop :=
  IsLeast {s : ℝ | 0 ≤ s ∧ ∃ x ∈ D.toPANetwork.WEq hD s, D.toPANetwork.Gx x ≤ B} q
namespace FACTS
variable (D : RatNetwork) (B : ℚ)
lemma nE_eq : (toInp D B).nE = D.nE := by simp [Inp.nE, Inp.E, toInp]
lemma edge_eq (e : Fin D.nE) : (toInp D B).edge e = (((D.tail e : ℕ), (D.head e : ℕ), List.ofFn (D.bp e),
      List.ofFn (D.slope e), List.ofFn (D.offset e), D.ext e) : Edge) := by
  simp [Inp.edge, Inp.E, toInp]
lemma sumE {M : Type} [AddCommMonoid M] (f : Edge → M) :
    ((toInp D B).E.map f).sum = ∑ e : Fin D.nE, f ((toInp D B).edge e) := by
  have h : ∀ e : Fin D.nE, f ((toInp D B).edge e) = f (((D.tail e : ℕ), (D.head e : ℕ),
      List.ofFn (D.bp e), List.ofFn (D.slope e), List.ofFn (D.offset e), D.ext e) : Edge) :=
    fun e => by rw [edge_eq]
  rw [Finset.sum_congr rfl (fun e _ => h e)]
  simp only [Inp.E, toInp, List.map_ofFn, List.sum_ofFn]
  rfl
lemma dsum_eq : (dsum (toInp D B) : ℝ) = ∑ i, D.toPANetwork.dem i := by
  simp only [dsum, Inp.C, toInp, List.map_ofFn, List.sum_ofFn]
  push_cast
  rfl
lemma ecost_eq (e : Fin D.nE) (z : ℚ) :
    (ecost ((toInp D B).edge e) z : ℝ) = D.toPANetwork.travelCost e z := by
  obtain ⟨h1, h2, h3, -⟩ := toInp_edge D B e
  rw [ecost, ecostG_cast, h1, h2, h3]; exact (travelCost_eq D.toPANetwork e (z:ℝ)).symm
lemma econj_eq (e : Fin D.nE) (y : ℚ) :
    (econj ((toInp D B).edge e) y : ℝ) = conj D.toPANetwork e y := by
  obtain ⟨h1, h2, h3, -⟩ := toInp_edge D B e
  rw [econj, econjG_cast, h1, h2, h3]; rfl
lemma cQ_eq : cQ (toInp D B) = ∏ e : Fin D.nE, (D.ext e).den := by
  simp only [cQ, Inp.E, toInp, List.map_ofFn, List.prod_ofFn]
  rfl
lemma cQ_pos : 0 < cQ (toInp D B) := by
  rw [cQ_eq]; exact Finset.prod_pos fun e _ => (D.ext e).den_pos
lemma cQ_int (e : Fin D.nE) : ∃ n : ℤ, ((cQ (toInp D B) : ℕ) : ℝ) * D.toPANetwork.ext e = n := by
  obtain ⟨k, hk⟩ : (D.ext e).den ∣ cQ (toInp D B) := by
    rw [cQ_eq]; exact Finset.dvd_prod_of_mem _ (Finset.mem_univ e)
  refine ⟨k * (D.ext e).num, ?_⟩
  have h1 : ((cQ (toInp D B) : ℕ) : ℚ) * D.ext e = ((k * (D.ext e).num : ℤ) : ℚ) := by
    rw [hk]; push_cast
    rw [mul_comm ((D.ext e).den : ℚ), mul_assoc, Rat.den_mul_eq_num]
  have h2 := congrArg (fun q : ℚ => (q : ℝ)) h1
  push_cast at h2 ⊢
  simpa [RatNetwork.toPANetwork] using h2
lemma cM_eq : (cM (toInp D B) : ℝ) = (cQ (toInp D B) : ℝ) *
    ∑ e, D.toPANetwork.travelCost e (∑ i, D.toPANetwork.dem i) + 1 := by
  rw [cM, sumE]; push_cast
  congr 2
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [ecost_eq, dsum_eq]
end FACTS
open FACTS in
theorem minprice_compl (D : RatNetwork) (B : ℚ) (hD : D.toPANetwork.WellFormed) (hB : 0 ≤ B)
    (q : ℝ) (hq : MinPrice D B hD q) (hq0 : 0 < q) (x : D.toPANetwork.PFlow)
    (hx : x ∈ D.toPANetwork.WEq hD q) : D.toPANetwork.Gx x = B := by
  obtain ⟨⟨-, x0, hx0, hG0⟩, -⟩ := id hq
  have hu := (equilibrium_edge_loads_unique D.toPANetwork hD q hq0.le x x0 hx hx0).2
  rcases lt_or_eq_of_le (hu ▸ hG0 : D.toPANetwork.Gx x ≤ B) with h | h
  · exact absurd (theorem_5_3_below_budget D.toPANetwork hD B q (by exact_mod_cast hB) hq x hx h).1
      hq0.ne'
  · exact h
open FACTS in
theorem minprice_lt_M (D : RatNetwork) (B : ℚ) (hD : D.toPANetwork.WellFormed) (hB : 0 ≤ B)
    (hfeas : ∃ x ∈ (D.toPANetwork.toInst hD).feasible, D.toPANetwork.Gx x ≤ B)
    (q : ℝ) (hq : MinPrice D B hD q) : q < (cM (toInp D B) : ℝ) := by
  set S := ∑ e, D.toPANetwork.travelCost e (∑ i, D.toPANetwork.dem i) with hSdef
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun e _ =>
    hD.2.2.2.2.2.2.2.2 e _ (Finset.sum_nonneg fun i _ => (hD.1 i).le)
  have hQ0 : (0 : ℝ) ≤ (cQ (toInp D B) : ℝ) := Nat.cast_nonneg _
  set t := (cQ (toInp D B) : ℝ) * S + 1 / 2 with ht
  have ht0 : 0 ≤ t := by positivity
  obtain ⟨z, -, -, hz⟩ := lemma_5_2_qp_solvable D.toPANetwork hD t ht0
  obtain ⟨y, hy, hyB⟩ := hfeas
  have hlm := theorem_5_1_lambda_max D.toPANetwork hD (cQ (toInp D B)) (cQ_pos D B)
    (cQ_int D B) t (by rw [ht]; linarith) z.1 hz y hy
  have := hq.2 ⟨ht0, z.1, hz, hlm.trans hyB⟩
  rw [cM_eq]; linarith
end CPT2
end

section
namespace CPT2.DUAL
open CarbonPricingTraffic Matrix
section Gen
variable (N : PANetwork)
lemma psum {n : ℕ} (l : List (Fin n)) (hl : l.Nodup) (w : Fin n → ℝ) :
    (l.map w).sum = ∑ e, if e ∈ l then w e else 0 := by
  rw [← List.sum_toFinset w hl]
  simp_rw [← List.mem_toFinset]
  rw [Finset.sum_ite_mem, Finset.univ_inter]
lemma exch (x : N.PFlow) (w : Fin N.nE → ℝ) :
    ∑ ip : (Σ i : Fin N.nI, N.SPath i), x ip * (ip.2.1.map w).sum = ∑ e, w e * N.load x e := by
  simp only [PANetwork.load, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ip _ => ?_
  rw [psum _ ip.2.2.1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs <;> ring
lemma Gx_eq (x : N.PFlow) : N.Gx x = ∑ e, N.ext e * N.load x e := by
  rw [← exch]; unfold PANetwork.Gx PANetwork.pathExt
  exact Finset.sum_congr rfl fun ip _ => mul_comm _ _
lemma path_lin {n : ℕ} (l : List (Fin n)) (w : Fin n → ℝ) (a : ℝ) (v : Fin n → ℝ) :
    (l.map (fun e => w e + a * v e)).sum = (l.map w).sum + a * (l.map v).sum := by
  rw [List.sum_map_add, List.sum_map_mul_left]
lemma bdd (w : Fin N.nE → ℝ) (i : Fin N.nI) :
    BddBelow (Set.range fun p : N.SPath i => (p.1.map w).sum) := (Set.finite_range _).bddBelow
lemma Dm_le (w : Fin N.nE → ℝ) (i : Fin N.nI) (p : N.SPath i) : Dm N w i ≤ (p.1.map w).sum :=
  ciInf_le (bdd N w i) p
lemma le_Dm (hN : N.WellFormed) (w : Fin N.nE → ℝ) (i : Fin N.nI) (c : ℝ)
    (h : ∀ p : N.SPath i, c ≤ (p.1.map w).sum) : c ≤ Dm N w i :=
  have := hN.2.1 i; le_ciInf h
lemma Dm_nonneg (hN : N.WellFormed) (w : Fin N.nE → ℝ) (hw : ∀ e, 0 ≤ w e) (i : Fin N.nI) :
    0 ≤ Dm N w i :=
  le_Dm N hN w i 0 fun p => List.sum_nonneg (by
    intro a ha; obtain ⟨e, _, rfl⟩ := List.mem_map.1 ha; exact hw e)
lemma Dm_le_sum (hN : N.WellFormed) (w : Fin N.nE → ℝ) (hw : ∀ e, 0 ≤ w e) (i : Fin N.nI) :
    Dm N w i ≤ ∑ e, w e := by
  obtain ⟨p⟩ := hN.2.1 i
  refine (Dm_le N w i p).trans ?_
  rw [psum _ p.2.1]
  exact Finset.sum_le_sum fun e _ => by split_ifs <;> simp [hw e]
lemma Dm_concave (hN : N.WellFormed) (w₁ w₂ : Fin N.nE → ℝ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (i : Fin N.nI) : a * Dm N w₁ i + b * Dm N w₂ i ≤ Dm N (fun e => a * w₁ e + b * w₂ e) i := by
  refine le_Dm N hN _ i _ fun p => ?_
  rw [List.sum_map_add, List.sum_map_mul_left, List.sum_map_mul_left]
  exact add_le_add (mul_le_mul_of_nonneg_left (Dm_le N _ i p) ha)
    (mul_le_mul_of_nonneg_left (Dm_le N _ i p) hb)
lemma Dm_cont (hN : N.WellFormed) (i : Fin N.nI) : Continuous fun w : Fin N.nE → ℝ => Dm N w i := by
  have := hN.2.1 i
  have h : (fun w : Fin N.nE → ℝ => Dm N w i) =
      fun w => Finset.univ.inf' Finset.univ_nonempty (fun p : N.SPath i => (p.1.map w).sum) := by
    funext w; rw [Finset.inf'_univ_eq_ciInf]; rfl
  rw [h]
  refine Continuous.finset_inf'_apply _ fun p _ => ?_
  rw [show (fun w : Fin N.nE → ℝ => (p.1.map w).sum) = fun w => ∑ e, if e ∈ p.1 then w e else 0
    from funext fun w => psum _ p.2.1 w]
  refine continuous_finsetSum _ fun e _ => ?_
  by_cases he : e ∈ p.1
  · simp only [he, if_true]; exact continuous_apply e
  · simp only [he, if_false]; exact continuous_const
lemma lin_sum (x : N.PFlow) (w : Fin N.nE → ℝ) (a : ℝ) :
    ∑ e, (w e + a * N.ext e) * N.load x e = ∑ e, w e * N.load x e + a * N.Gx x := by
  rw [Gx_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun e _ => by ring
section Flow
variable {N} (x : N.PFlow) (hx0 : ∀ ip, 0 ≤ x ip)
include hx0
lemma load_nonneg (e : Fin N.nE) : 0 ≤ N.load x e :=
  Finset.sum_nonneg fun ip _ => by split_ifs; exacts [hx0 ip, le_rfl]
variable (hd : ∀ i, ∑ p : N.SPath i, x ⟨i, p⟩ = N.dem i)
include hd
lemma load_le (e : Fin N.nE) : N.load x e ≤ ∑ i, N.dem i := by
  calc N.load x e ≤ ∑ ip, x ip :=
        Finset.sum_le_sum fun ip _ => by split_ifs; exacts [le_rfl, hx0 ip]
    _ = ∑ i, N.dem i := by rw [Fintype.sum_sigma]; exact Finset.sum_congr rfl fun i _ => hd i
lemma dual_upper (w : Fin N.nE → ℝ) : ∑ i, N.dem i * Dm N w i ≤ ∑ e, w e * N.load x e := by
  rw [← exch N x w, Fintype.sum_sigma]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← hd i, Finset.sum_mul]
  exact Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (Dm_le N w i p) (hx0 _)
lemma dual_lower (hN : N.WellFormed) (w : Fin N.nE → ℝ)
    (hW : ∀ i (p p' : N.SPath i), 0 < x ⟨i, p⟩ → (p.1.map w).sum ≤ (p'.1.map w).sum) :
    ∑ e, w e * N.load x e ≤ ∑ i, N.dem i * Dm N w i := by
  rw [← exch N x w, Fintype.sum_sigma]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← hd i, Finset.sum_mul]
  refine Finset.sum_le_sum fun p _ => ?_
  rcases (hx0 ⟨i, p⟩).lt_or_eq with h | h
  · exact mul_le_mul_of_nonneg_left (le_Dm N hN w i _ fun p' => hW i p p' h) h.le
  · rw [← h]; simp
end Flow
end Gen
section EdgeConj
variable {bp sl of : List ℝ} {m : ℝ} (h : EdgeOK bp sl of m)
include h
lemma conj_ge (y ℓ : ℝ) (hℓ : 0 ≤ ℓ) : y * ℓ - epotG bp sl of ℓ ≤ econjG bp sl of y := by
  have := edge_fy h ℓ y hℓ
  have hm : 0 ≤ m / 2 * (ℓ - einvG bp sl of y) ^ 2 := mul_nonneg (by linarith [h.2.2.2.2.1]) (sq_nonneg _)
  linarith
lemma conj_nonneg (y : ℝ) : 0 ≤ econjG bp sl of y := by
  have := conj_ge h y 0 le_rfl; rw [edge_pot_zero h] at this; linarith
lemma conj_mono {y y' : ℝ} (hy : y ≤ y') : econjG bp sl of y ≤ econjG bp sl of y' := by
  have h1 := conj_ge h y' (einvG bp sl of y) (edge_inv_nonneg h y)
  have h2 := edge_inv_nonneg h y
  have : econjG bp sl of y = y * einvG bp sl of y - epotG bp sl of (einvG bp sl of y) := rfl
  nlinarith
lemma conj_convex (a b : ℝ) (y₁ y₂ : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    econjG bp sl of (a * y₁ + b * y₂) ≤ a * econjG bp sl of y₁ + b * econjG bp sl of y₂ := by
  set ζ := einvG bp sl of (a * y₁ + b * y₂)
  have hζ := edge_inv_nonneg h (a * y₁ + b * y₂)
  have h1 := conj_ge h y₁ ζ hζ
  have h2 := conj_ge h y₂ ζ hζ
  have : econjG bp sl of (a * y₁ + b * y₂) = (a * y₁ + b * y₂) * ζ - epotG bp sl of ζ := rfl
  rw [this]
  have e : (a * y₁ + b * y₂) * ζ - epotG bp sl of ζ =
      a * (y₁ * ζ - epotG bp sl of ζ) + b * (y₂ * ζ - epotG bp sl of ζ) := by
    linear_combination (epotG bp sl of ζ) * hab
  rw [e]
  exact add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
lemma conj_at (ℓ : ℝ) (hℓ : 0 ≤ ℓ) :
    econjG bp sl of (ecostG bp sl of ℓ) = ecostG bp sl of ℓ * ℓ - epotG bp sl of ℓ := by
  simp only [econjG, edge_inv h ℓ hℓ]
end EdgeConj
lemma mem_ball {n : ℕ} (z x : Fin n → ℝ) (r : ℝ) (hr : 0 < r) :
    x ∈ LinearOptimization.ellipsoidBall z r ↔ ∑ i, (x i - z i) ^ 2 ≤ r ^ 2 := by
  have hinv : (r ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ = (r ^ 2)⁻¹ • 1 := by
    apply Matrix.inv_eq_left_inv
    rw [smul_mul_smul_comm, one_mul, inv_mul_cancel₀ (by positivity), one_smul]
  show (x - z) ⬝ᵥ (r ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹.mulVec (x - z) ≤ 1 ↔ _
  rw [hinv, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
    inv_mul_le_iff₀ (by positivity), mul_one]
  simp only [dotProduct, Pi.sub_apply, sq]
lemma foldl_max (l : List ℚ) : ∀ a : ℚ, a ≤ l.foldl max a ∧ ∀ x ∈ l, x ≤ l.foldl max a := by
  induction l with
  | nil => intro a; simp
  | cons y l ih =>
    intro a
    simp only [List.foldl_cons, List.mem_cons]
    obtain ⟨h1, h2⟩ := ih (max a y)
    refine ⟨(le_max_left a y).trans h1, ?_⟩
    rintro x (rfl | hx)
    · exact (le_max_right a x).trans h1
    · exact h2 x hx
lemma sum_split {n : ℕ} (f : Fin (n + 2) → ℝ) :
    ∑ i, f i = ∑ e : Fin n, f (Fin.castAdd 2 e) + f ⟨n, by omega⟩ + f ⟨n + 1, by omega⟩ := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  rfl
section Const
variable (D : RatNetwork) (B : ℚ)
lemma nE_eq : (toInp D B).nE = D.nE := by simp [Inp.nE, Inp.E, toInp]
lemma edge_eq (e : Fin D.nE) : (toInp D B).edge e = (((D.tail e : ℕ), (D.head e : ℕ), List.ofFn (D.bp e),
      List.ofFn (D.slope e), List.ofFn (D.offset e), D.ext e) : Edge) := by
  simp [Inp.edge, Inp.E, toInp]
lemma sumE {M : Type} [AddCommMonoid M] (f : Edge → M) :
    ((toInp D B).E.map f).sum = ∑ e : Fin D.nE, f ((toInp D B).edge e) := by
  have h : ∀ e : Fin D.nE, f ((toInp D B).edge e) = f (((D.tail e : ℕ), (D.head e : ℕ),
      List.ofFn (D.bp e), List.ofFn (D.slope e), List.ofFn (D.offset e), D.ext e) : Edge) :=
    fun e => by rw [edge_eq]
  rw [Finset.sum_congr rfl (fun e _ => h e)]
  simp only [Inp.E, toInp, List.map_ofFn, List.sum_ofFn]
  rfl
lemma dsum_eq : (dsum (toInp D B) : ℝ) = ∑ i, D.toPANetwork.dem i := by
  simp only [dsum, Inp.C, toInp, List.map_ofFn, List.sum_ofFn]
  push_cast
  rfl
lemma ecost_eq (e : Fin D.nE) (z : ℚ) :
    (ecost ((toInp D B).edge e) z : ℝ) = D.toPANetwork.travelCost e z := by
  obtain ⟨h1, h2, h3, -⟩ := toInp_edge D B e
  rw [ecost, ecostG_cast, h1, h2, h3]; exact (travelCost_eq D.toPANetwork e (z:ℝ)).symm
lemma econj_eq (e : Fin D.nE) (y : ℚ) :
    (econj ((toInp D B).edge e) y : ℝ) = conj D.toPANetwork e y := by
  obtain ⟨h1, h2, h3, -⟩ := toInp_edge D B e
  rw [econj, econjG_cast, h1, h2, h3]; rfl
variable {D B}
variable (hD : D.toPANetwork.WellFormed)
include hD
lemma hOK (e : Fin D.nE) :
    EdgeOK (bpL D.toPANetwork e) (slL D.toPANetwork e) (ofL D.toPANetwork e) (cm0 (toInp D B) : ℝ) :=
  edgeOK_of_wf D.toPANetwork hD e _ (by exact_mod_cast (cm0_spec D B hD).1) ((cm0_spec D B hD).2.2 e)
omit hD in
lemma edge_mem (e : Fin D.nE) : (toInp D B).edge e ∈ (toInp D B).E := by
  have hl : (e : ℕ) < (toInp D B).E.length := by simp [Inp.E, toInp]
  rw [Inp.edge, List.getD_eq_getElem _ _ hl]; exact List.getElem_mem hl
omit hD in
lemma cY_ge (e : Fin D.nE) :
    D.toPANetwork.travelCost e (∑ i, D.toPANetwork.dem i) + 1 ≤ (cY (toInp D B) : ℝ) := by
  have := (foldl_max ((toInp D B).E.map (fun e => ecost e (dsum (toInp D B)))) 0).2 _
    (List.mem_map.2 ⟨_, edge_mem e, rfl⟩)
  have h1 : (ecost ((toInp D B).edge e) (dsum (toInp D B)) : ℝ) ≤ (cY (toInp D B) : ℝ) - 1 := by
    have h2 : ecost ((toInp D B).edge e) (dsum (toInp D B)) ≤ (cY (toInp D B)) - 1 := by
      rw [cY]; linarith
    exact_mod_cast h2
  rw [← dsum_eq, ← ecost_eq]; linarith
omit hD in
lemma cY_one : 1 ≤ (cY (toInp D B) : ℝ) := by
  have := (foldl_max ((toInp D B).E.map (fun e => ecost e (dsum (toInp D B)))) 0).1
  rw [cY]; push_cast; exact_mod_cast (by linarith : (1:ℚ) ≤ _ + 1)
omit hD in
lemma cM_eq' : (cM (toInp D B) : ℝ) = (cQ (toInp D B) : ℝ) *
    ∑ e, D.toPANetwork.travelCost e (∑ i, D.toPANetwork.dem i) + 1 := by
  rw [cM, sumE]; push_cast
  congr 2
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [ecost_eq, dsum_eq]
lemma cM_one : 1 ≤ (cM (toInp D B) : ℝ) := by
  rw [cM_eq']
  have : 0 ≤ ∑ e, D.toPANetwork.travelCost e (∑ i, D.toPANetwork.dem i) :=
    Finset.sum_nonneg fun e _ => hD.2.2.2.2.2.2.2.2 e _ (Finset.sum_nonneg fun i _ => (hD.1 i).le)
  have := mul_nonneg (Nat.cast_nonneg (α := ℝ) (cQ (toInp D B))) this
  linarith
omit hD in
lemma crad_eq : (crad (toInp D B) : ℝ) = min (cY (toInp D B) : ℝ) (cM (toInp D B)) / 2 := by
  simp [crad]
omit hD in
lemma chmin_eq : (chmin (toInp D B) : ℝ) =
    -(∑ e, conj D.toPANetwork e (cY (toInp D B)) + (cM (toInp D B) : ℝ) * |(B : ℝ)|) := by
  rw [chmin, sumE]; push_cast
  congr 2
  exact Finset.sum_congr rfl fun e _ => econj_eq D B e _
omit hD in
lemma chmax_eq : (chmax (toInp D B) : ℝ) = (∑ i, D.toPANetwork.dem i) *
    ((D.nE : ℝ) * cY (toInp D B) + cM (toInp D B) * ∑ e, |D.toPANetwork.ext e|) + 1 := by
  rw [chmax, sumE, nE_eq]; push_cast
  rw [dsum_eq]
  congr 4
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [edge_eq]; rfl
end Const
section Body
variable {D : RatNetwork} {B : ℚ} (hD : D.toPANetwork.WellFormed)
lemma ca0_eq : ca0 (toInp D B) = List.replicate D.nE (cY (toInp D B) / 2) ++
    [cM (toInp D B) / 2, chmin (toInp D B) - crad (toInp D B)] := by
  rw [ca0, nE_eq]
lemma a0_y (e : Fin D.nE) : toVec (D.nE + 2) (ca0 (toInp D B)) (yI D.toPANetwork e) =
    (cY (toInp D B) : ℝ) / 2 := by
  show ((getV (ca0 (toInp D B)) (e : ℕ) : ℚ) : ℝ) = _
  rw [getV, ca0_eq, List.getD_append _ _ _ _ (by simp), List.getD_eq_getElem _ _ (by simp)]
  simp
lemma a0_mu : toVec (D.nE + 2) (ca0 (toInp D B)) (muI D.toPANetwork) = (cM (toInp D B) : ℝ) / 2 := by
  show ((getV (ca0 (toInp D B)) D.nE : ℚ) : ℝ) = _
  rw [getV, ca0_eq, List.getD_append_right _ _ _ _ (by simp)]
  simp
lemma a0_t : toVec (D.nE + 2) (ca0 (toInp D B)) (tI D.toPANetwork) =
    (chmin (toInp D B) : ℝ) - crad (toInp D B) := by
  show ((getV (ca0 (toInp D B)) (D.nE + 1) : ℚ) : ℝ) = _
  rw [getV, ca0_eq, List.getD_append_right _ _ _ _ (by simp)]
  simp
include hD in
lemma hR_ge (hB : 0 ≤ B) (y : Fin D.nE → ℝ) (μ : ℝ)
    (hy : ∀ e, 0 ≤ y e ∧ y e ≤ cY (toInp D B)) (hμ : 0 ≤ μ ∧ μ ≤ cM (toInp D B)) :
    (chmin (toInp D B) : ℝ) ≤ hR D.toPANetwork B y μ := by
  rw [chmin_eq]; unfold hR
  have h1 : 0 ≤ ∑ i, D.toPANetwork.dem i * Dm D.toPANetwork (fun e => y e + μ * D.toPANetwork.ext e) i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hD.1 i).le (Dm_nonneg _ hD _
      (fun e => add_nonneg (hy e).1 (mul_nonneg hμ.1 (hD.2.2.2.2.2.1 e))) i)
  have hB' : (0 : ℝ) ≤ B := by exact_mod_cast hB
  have h2 : μ * (B : ℝ) ≤ cM (toInp D B) * |(B : ℝ)| := by
    rw [abs_of_nonneg hB']; exact mul_le_mul_of_nonneg_right hμ.2 hB'
  have h3 : ∑ e, conj D.toPANetwork e (y e) ≤ ∑ e, conj D.toPANetwork e (cY (toInp D B)) :=
    Finset.sum_le_sum fun e _ => conj_mono (hOK (B := B) hD e) (hy e).2
  linarith
include hD in
lemma hR_le (hB : 0 ≤ B) (y : Fin D.nE → ℝ) (μ : ℝ)
    (hy : ∀ e, 0 ≤ y e ∧ y e ≤ cY (toInp D B)) (hμ : 0 ≤ μ ∧ μ ≤ cM (toInp D B)) :
    hR D.toPANetwork B y μ ≤ (chmax (toInp D B) : ℝ) - 1 := by
  rw [chmax_eq]; unfold hR
  set c := (D.nE : ℝ) * cY (toInp D B) + cM (toInp D B) * ∑ e, |D.toPANetwork.ext e|
  have hw : ∀ i, Dm D.toPANetwork (fun e => y e + μ * D.toPANetwork.ext e) i ≤ c := by
    intro i
    refine (Dm_le_sum _ hD _ (fun e => add_nonneg (hy e).1 (mul_nonneg hμ.1 (hD.2.2.2.2.2.1 e))) i).trans ?_
    have : ∑ e, (y e + μ * D.toPANetwork.ext e) ≤
        ∑ e : Fin D.nE, ((cY (toInp D B) : ℝ) + cM (toInp D B) * |D.toPANetwork.ext e|) :=
      Finset.sum_le_sum fun e _ => by
        rw [abs_of_nonneg (hD.2.2.2.2.2.1 e)]
        exact add_le_add (hy e).2 (mul_le_mul_of_nonneg_right hμ.2 (hD.2.2.2.2.2.1 e))
    refine this.trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp only [c, Finset.mul_sum]; rfl
  have h1 : ∑ i, D.toPANetwork.dem i * Dm D.toPANetwork (fun e => y e + μ * D.toPANetwork.ext e) i ≤
      (∑ i, D.toPANetwork.dem i) * c := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hw i) (hD.1 i).le
  have hB' : (0 : ℝ) ≤ B := by exact_mod_cast hB
  have h2 : 0 ≤ μ * (B : ℝ) := mul_nonneg hμ.1 hB'
  have h3 : 0 ≤ ∑ e, conj D.toPANetwork e (y e) :=
    Finset.sum_nonneg fun e _ => conj_nonneg (hOK (B := B) hD e) _
  linarith
include hD in
lemma hR_concave (y₁ y₂ : Fin D.nE → ℝ) (μ₁ μ₂ a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * hR D.toPANetwork B y₁ μ₁ + b * hR D.toPANetwork B y₂ μ₂ ≤
      hR D.toPANetwork B (fun e => a * y₁ e + b * y₂ e) (a * μ₁ + b * μ₂) := by
  set N := D.toPANetwork
  have hDm : ∀ i, N.dem i * (a * Dm N (fun e => y₁ e + μ₁ * N.ext e) i +
      b * Dm N (fun e => y₂ e + μ₂ * N.ext e) i) ≤
      N.dem i * Dm N (fun e => (a * y₁ e + b * y₂ e) + (a * μ₁ + b * μ₂) * N.ext e) i := by
    intro i
    refine mul_le_mul_of_nonneg_left ?_ (hD.1 i).le
    have := Dm_concave N hD (fun e => y₁ e + μ₁ * N.ext e) (fun e => y₂ e + μ₂ * N.ext e) a b ha hb i
    refine this.trans (le_of_eq ?_)
    congr 1; funext e; ring
  have hcj : ∀ e, conj N e (a * y₁ e + b * y₂ e) ≤ a * conj N e (y₁ e) + b * conj N e (y₂ e) :=
    fun e => conj_convex (hOK (B := B) hD e) a b _ _ ha hb hab
  have e1 : a * hR N B y₁ μ₁ + b * hR N B y₂ μ₂ =
      ∑ i, N.dem i * (a * Dm N (fun e => y₁ e + μ₁ * N.ext e) i +
        b * Dm N (fun e => y₂ e + μ₂ * N.ext e) i) - (a * μ₁ + b * μ₂) * B -
      ∑ e, (a * conj N e (y₁ e) + b * conj N e (y₂ e)) := by
    unfold hR
    simp only [mul_add, Finset.sum_add_distrib, mul_sub, Finset.mul_sum]
    have : ∀ i, N.dem i * (a * Dm N (fun e => y₁ e + μ₁ * N.ext e) i) =
        a * (N.dem i * Dm N (fun e => y₁ e + μ₁ * N.ext e) i) := fun i => by ring
    have h' : ∀ i, N.dem i * (b * Dm N (fun e => y₂ e + μ₂ * N.ext e) i) =
        b * (N.dem i * Dm N (fun e => y₂ e + μ₂ * N.ext e) i) := fun i => by ring
    simp only [this, h']
    ring
  rw [e1]; unfold hR
  have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hDm i
  have := Finset.sum_le_sum fun e (_ : e ∈ Finset.univ) => hcj e
  linarith
include hD in
lemma hRz_cont : Continuous fun z : Fin (D.nE + 2) → ℝ =>
    hR D.toPANetwork B (fun e => z (yI D.toPANetwork e)) (z (muI D.toPANetwork)) := by
  unfold hR
  refine ((continuous_finsetSum _ fun i _ => continuous_const.mul ?_).sub ?_).sub
    (continuous_finsetSum _ fun e _ => ?_)
  · exact (Dm_cont _ hD i).comp (continuous_pi fun e =>
      (continuous_apply _).add ((continuous_apply _).mul continuous_const))
  · exact (continuous_apply _).mul continuous_const
  · exact (edge_conj_cont (hOK (B := B) hD e)).comp (continuous_apply _)
lemma sum_split' (N : PANetwork) (f : Fin (N.nE + 2) → ℝ) : ∑ i, f i = ∑ e : Fin N.nE, f (yI N e) +
    f (muI N) + f (tI N) := sum_split f
lemma comb_le {a b u v c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (hu : u ≤ c) (hv : v ≤ c) :
    a * u + b * v ≤ c :=
  calc a * u + b * v ≤ a * c + b * c :=
        add_le_add (mul_le_mul_of_nonneg_left hu ha) (mul_le_mul_of_nonneg_left hv hb)
    _ = c := by rw [← add_mul, hab, one_mul]
lemma comb_ge {a b u v c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (hu : c ≤ u) (hv : c ≤ v) :
    c ≤ a * u + b * v :=
  calc c = a * c + b * c := by rw [← add_mul, hab, one_mul]
    _ ≤ a * u + b * v :=
        add_le_add (mul_le_mul_of_nonneg_left hu ha) (mul_le_mul_of_nonneg_left hv hb)
lemma sq_bound {u r : ℝ} (h : u ^ 2 ≤ r ^ 2) (hr : 0 ≤ r) : -r ≤ u ∧ u ≤ r :=
  ⟨by nlinarith, by nlinarith⟩
end Body
end CPT2.DUAL
namespace CPT2
open CarbonPricingTraffic DUAL
theorem KD_body (D : RatNetwork) (B : ℚ) (hD : D.toPANetwork.WellFormed) (hB : 0 ≤ B) :
    EllipsoidGLS.Rounded.IsConvexBody (KD D B) (toVec (D.nE + 2) (ca0 (toInp D B)))
      (crad (toInp D B) : ℝ) (cR (toInp D B) : ℝ) := by
  set N := D.toPANetwork with hNdef
  have hY1 : (1 : ℝ) ≤ cY (toInp D B) := cY_one
  have hM1 : (1 : ℝ) ≤ cM (toInp D B) := cM_one hD
  have hr := crad_eq (D := D) (B := B)
  have hrY : (crad (toInp D B) : ℝ) ≤ cY (toInp D B) / 2 := by rw [hr]; linarith [min_le_left (cY (toInp D B) : ℝ) (cM (toInp D B))]
  have hrM : (crad (toInp D B) : ℝ) ≤ cM (toInp D B) / 2 := by rw [hr]; linarith [min_le_right (cY (toInp D B) : ℝ) (cM (toInp D B))]
  have hr0 : (1 / 2 : ℝ) ≤ crad (toInp D B) := by rw [hr]; have := le_min hY1 hM1; linarith
  have hTl : (cTlow (toInp D B) : ℝ) = chmin (toInp D B) - 2 * crad (toInp D B) := by
    simp [cTlow]
  have hmin0 : (chmin (toInp D B) : ℝ) ≤ 0 := by
    rw [chmin_eq, neg_nonpos]
    exact add_nonneg (Finset.sum_nonneg fun e _ => conj_nonneg (hOK (B := B) hD e) _)
      (mul_nonneg (by linarith) (abs_nonneg _))
  have hmax1 : (1 : ℝ) ≤ chmax (toInp D B) := by
    rw [chmax_eq]
    have h1 : 0 ≤ ∑ i, N.dem i := Finset.sum_nonneg fun i _ => (hD.1 i).le
    have h2 : 0 ≤ (D.nE : ℝ) * cY (toInp D B) + cM (toInp D B) * ∑ e, |N.ext e| :=
      add_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith))
        (mul_nonneg (by linarith) (Finset.sum_nonneg fun e _ => abs_nonneg _))
    have := mul_nonneg h1 h2
    linarith
  have hRR : (D.nE : ℝ) * cY (toInp D B) + cM (toInp D B) +
      (chmax (toInp D B) - cTlow (toInp D B)) + 1 ≤ (cR (toInp D B) : ℝ) := by
    have h1 := Int.le_ceil ((↑(toInp D B).nE : ℚ) * cY (toInp D B) + cM (toInp D B) +
      (chmax (toInp D B) - cTlow (toInp D B)) + 1)
    have h2 := Int.self_le_toNat ⌈(↑(toInp D B).nE : ℚ) * cY (toInp D B) + cM (toInp D B) +
      (chmax (toInp D B) - cTlow (toInp D B)) + 1⌉
    have h3 : ((↑(toInp D B).nE : ℚ) * cY (toInp D B) + cM (toInp D B) +
        (chmax (toInp D B) - cTlow (toInp D B)) + 1) ≤ (cR (toInp D B) : ℚ) := by
      unfold cR
      have : ((⌈(↑(toInp D B).nE : ℚ) * cY (toInp D B) + cM (toInp D B) +
        (chmax (toInp D B) - cTlow (toInp D B)) + 1⌉ : ℤ) : ℚ) ≤
          (((⌈(↑(toInp D B).nE : ℚ) * cY (toInp D B) + cM (toInp D B) +
            (chmax (toInp D B) - cTlow (toInp D B)) + 1⌉).toNat : ℤ) : ℚ) := by exact_mod_cast h2
      rw [Int.cast_natCast] at this
      linarith
    rw [nE_eq] at h3
    exact_mod_cast h3
  set Y : ℝ := ((cY (toInp D B) : ℚ) : ℝ)
  set M : ℝ := ((cM (toInp D B) : ℚ) : ℝ)
  set r : ℝ := ((crad (toInp D B) : ℚ) : ℝ)
  set hmin : ℝ := ((chmin (toInp D B) : ℚ) : ℝ)
  set hmax : ℝ := ((chmax (toInp D B) : ℚ) : ℝ)
  set Tl : ℝ := ((cTlow (toInp D B) : ℚ) : ℝ)
  set R : ℝ := ((cR (toInp D B) : ℕ) : ℝ)
  replace hRR : (N.nE : ℝ) * Y + M + (hmax - Tl) + 1 ≤ R := hRR
  suffices key : ∀ a0 : Fin (N.nE + 2) → ℝ, (∀ e, a0 (yI N e) = Y / 2) → a0 (muI N) = M / 2 →
      a0 (tI N) = hmin - r → EllipsoidGLS.Rounded.IsConvexBody (KD D B) a0 r R from
    key _ (fun e => a0_y e) a0_mu a0_t
  intro a0 hay ham hat
  have hr0' : 0 < r := by linarith
  have hR0 : 0 < R := by
    have : 0 ≤ (N.nE : ℝ) * Y := mul_nonneg (Nat.cast_nonneg _) (by linarith)
    linarith
  have hKsub : ∀ z ∈ KD D B, ∑ i, (z i - a0 i) ^ 2 ≤ R ^ 2 := by
    intro z hz
    obtain ⟨hy, hm0, hmM, ht0, htH⟩ := hz
    have hboxy : ∀ e, 0 ≤ z (yI N e) ∧ z (yI N e) ≤ Y := hy
    have hle := hR_le (B := B) hD hB (fun e => z (yI N e)) (z (muI N)) hboxy ⟨hm0, hmM⟩
    rw [sum_split' N]
    have h1 : ∑ e : Fin N.nE, (z (yI N e) - a0 (yI N e)) ^ 2 ≤ (N.nE : ℝ) * (Y / 2) ^ 2 := by
      calc ∑ e : Fin N.nE, (z (yI N e) - a0 (yI N e)) ^ 2 ≤ ∑ e : Fin N.nE, (Y / 2) ^ 2 :=
            Finset.sum_le_sum fun e _ => by rw [hay]; nlinarith [hboxy e]
        _ = _ := by simp
    have h2 : (z (muI N) - a0 (muI N)) ^ 2 ≤ (M / 2) ^ 2 := by rw [ham]; nlinarith
    have h3 : (z (tI N) - a0 (tI N)) ^ 2 ≤ (hmax - Tl) ^ 2 := by
      rw [hat]
      have : Tl ≤ z (tI N) := ht0
      have : z (tI N) ≤ hmax - 1 := htH.trans hle
      have : Tl = hmin - 2 * r := hTl
      nlinarith
    have hn : (N.nE : ℝ) ≤ (N.nE : ℝ) ^ 2 := by
      have : N.nE ≤ N.nE ^ 2 := by nlinarith [Nat.zero_le N.nE]
      exact_mod_cast this
    have hH : 0 ≤ hmax - Tl := by rw [show Tl = hmin - 2 * r from hTl]; linarith
    have hA : 0 ≤ (N.nE : ℝ) * Y := mul_nonneg (Nat.cast_nonneg _) (by linarith)
    have hsum : (N.nE : ℝ) * Y + M + (hmax - Tl) ≤ R := by linarith
    have hY2 : (N.nE : ℝ) * (Y / 2) ^ 2 ≤ ((N.nE : ℝ) * Y) ^ 2 := by
      have : (N.nE : ℝ) * Y ^ 2 ≤ (N.nE : ℝ) ^ 2 * Y ^ 2 := mul_le_mul_of_nonneg_right hn (sq_nonneg _)
      nlinarith [sq_nonneg Y]
    nlinarith [mul_nonneg hA (by linarith : (0:ℝ) ≤ M), mul_nonneg hA hH,
      mul_nonneg (by linarith : (0:ℝ) ≤ M) hH]
  refine ⟨?_, ?_, hr0', ?_, ?_, ?_⟩
  ·
    rintro z1 ⟨hy1, hm1, hM1', ht1, hT1⟩ z2 ⟨hy2, hm2, hM2', ht2, hT2⟩ a b ha hb hab
    have hc := hR_concave (B := B) hD (fun e => z1 (yI N e)) (fun e => z2 (yI N e))
      (z1 (muI N)) (z2 (muI N)) a b ha hb hab
    refine ⟨fun e => ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;>
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    · exact comb_ge ha hb hab (hy1 e).1 (hy2 e).1
    · exact comb_le ha hb hab (hy1 e).2 (hy2 e).2
    · exact comb_ge ha hb hab hm1 hm2
    · exact comb_le ha hb hab hM1' hM2'
    · exact comb_ge ha hb hab ht1 ht2
    · refine le_trans ?_ hc
      exact add_le_add (mul_le_mul_of_nonneg_left hT1 ha) (mul_le_mul_of_nonneg_left hT2 hb)
  ·
    have hclosed : IsClosed (KD D B) := by
      have hc := hRz_cont (B := B) hD
      have : KD D B = (⋂ e : Fin N.nE, ({z : Fin (N.nE + 2) → ℝ | 0 ≤ z (yI N e)} ∩
          {z | z (yI N e) ≤ Y})) ∩ ({z | 0 ≤ z (muI N)} ∩ ({z | z (muI N) ≤ M} ∩
          ({z | Tl ≤ z (tI N)} ∩ {z | z (tI N) ≤
            hR N B (fun e => z (yI N e)) (z (muI N))}))) := by
        ext z; simp only [Set.mem_inter_iff, Set.mem_iInter]; rfl
      rw [this]
      refine (isClosed_iInter fun e => (isClosed_le continuous_const (continuous_apply _)).inter
        (isClosed_le (continuous_apply _) continuous_const)).inter
        ((isClosed_le continuous_const (continuous_apply _)).inter
        ((isClosed_le (continuous_apply _) continuous_const).inter
        ((isClosed_le continuous_const (continuous_apply _)).inter
        (isClosed_le (continuous_apply _) hc))))
    refine (isCompact_closedBall a0 R).of_isClosed_subset hclosed fun z hz => ?_
    rw [Metric.mem_closedBall, dist_pi_le_iff hR0.le]
    intro i
    have h := hKsub z hz
    have hi : (z i - a0 i) ^ 2 ≤ R ^ 2 :=
      (Finset.single_le_sum (f := fun i => (z i - a0 i) ^ 2) (fun i _ => sq_nonneg _)
        (Finset.mem_univ i)).trans h
    rw [Real.dist_eq, abs_le]
    exact sq_bound hi hR0.le
  ·
    have : 0 ≤ (N.nE : ℝ) * Y := mul_nonneg (Nat.cast_nonneg _) (by linarith)
    have : Tl ≤ hmax := by rw [show Tl = hmin - 2 * r from hTl]; linarith
    linarith
  ·
    intro x hx
    rw [mem_ball _ _ _ hr0'] at hx
    have hc : ∀ i, -r ≤ x i - a0 i ∧ x i - a0 i ≤ r := fun i =>
      sq_bound ((Finset.single_le_sum (f := fun i => (x i - a0 i) ^ 2) (fun i _ => sq_nonneg _)
        (Finset.mem_univ i)).trans hx) hr0'.le
    have hy : ∀ e, 0 ≤ x (yI N e) ∧ x (yI N e) ≤ Y := fun e => by
      have := hc (yI N e); rw [hay] at this; constructor <;> linarith
    have hm : 0 ≤ x (muI N) ∧ x (muI N) ≤ M := by
      have := hc (muI N); rw [ham] at this; constructor <;> linarith
    have hge := hR_ge (B := B) hD hB (fun e => x (yI N e)) (x (muI N)) hy hm
    have ht := hc (tI N); rw [hat] at ht
    refine ⟨hy, hm.1, hm.2, ?_, ?_⟩
    · show Tl ≤ _; rw [show Tl = hmin - 2 * r from hTl]; linarith
    · exact le_trans (by linarith) hge
  ·
    intro z hz
    rw [mem_ball _ _ _ hR0]
    exact hKsub z hz
theorem KD_opt (D : RatNetwork) (B : ℚ) (hD : D.toPANetwork.WellFormed) (hB : 0 ≤ B)
    (hfeas : ∃ x ∈ (D.toPANetwork.toInst hD).feasible, D.toPANetwork.Gx x ≤ B)
    (q : ℝ) (hq : MinPrice D B hD q) (x : D.toPANetwork.PFlow)
    (hx : x ∈ D.toPANetwork.WEq hD q) (hG : D.toPANetwork.Gx x ≤ B) :
    ∃ zs ∈ KD D B, ∀ (y : Fin D.nE → ℝ) (μ : ℝ), (∀ e, 0 ≤ y e) → 0 ≤ μ →
      ∑ e, (cm0 (toInp D B) : ℝ) / 2 * (D.toPANetwork.load x e - cinv D.toPANetwork e (y e)) ^ 2 ≤
        zs (tI D.toPANetwork) - hR D.toPANetwork B y μ := by
  have hfe : (∀ ip, 0 ≤ x ip) ∧ ∀ i, ∑ p : D.toPANetwork.SPath i, x ⟨i, p⟩ = D.toPANetwork.dem i := hx.1
  obtain ⟨hx0, hd⟩ := hfe
  have hq0 : 0 ≤ q := hq.1.1
  have hqM : q ≤ cM (toInp D B) := (minprice_lt_M D B hD hB hfeas q hq).le
  have hcomp : q * (D.toPANetwork.Gx x - B) = 0 := by
    rcases hq0.lt_or_eq with h | h
    · rw [minprice_compl D B hD hB q hq h x hx, sub_self, mul_zero]
    · rw [← h, zero_mul]
  rw [mul_sub] at hcomp
  obtain ⟨cs, hcs⟩ : ∃ cs : Fin D.toPANetwork.nE → ℝ, ∀ e, cs e = D.toPANetwork.travelCost e (D.toPANetwork.load x e) :=
    ⟨_, fun _ => rfl⟩
  have hcs' : cs = fun e => D.toPANetwork.travelCost e (D.toPANetwork.load x e) := funext hcs
  have hℓ0 : ∀ e, 0 ≤ D.toPANetwork.load x e := load_nonneg x hx0
  have hcsY : ∀ e, 0 ≤ cs e ∧ cs e ≤ cY (toInp D B) := fun e => by
    rw [hcs]
    refine ⟨hD.2.2.2.2.2.2.2.2 e _ (hℓ0 e), ?_⟩
    have hmono := (hD.2.2.2.2.2.2.2.1 e).monotoneOn (Set.mem_Ici.2 (hℓ0 e))
      (Set.mem_Ici.2 (Finset.sum_nonneg fun i _ => (hD.1 i).le)) (load_le x hx0 hd e)
    have := cY_ge (B := B) e
    linarith
  obtain ⟨T, hTdef⟩ : ∃ T : ℝ, T = hR D.toPANetwork B cs q := ⟨_, rfl⟩
  have hW : ∀ i (p p' : D.toPANetwork.SPath i), 0 < x ⟨i, p⟩ →
      (p.1.map (fun e => cs e + q * D.toPANetwork.ext e)).sum ≤ (p'.1.map (fun e => cs e + q * D.toPANetwork.ext e)).sum := by
    intro i p p' hp
    have h : D.toPANetwork.tau x ⟨i, p⟩ + ∑ _j : Unit, q * D.toPANetwork.pathExt ⟨i, p⟩ ≤
        D.toPANetwork.tau x ⟨i, p'⟩ + ∑ _j : Unit, q * D.toPANetwork.pathExt ⟨i, p'⟩ := hx.2 i p p' hp
    simp only [Finset.univ_unique, Finset.sum_singleton] at h
    have e1 : ∀ p : D.toPANetwork.SPath i, (p.1.map (fun e => cs e + q * D.toPANetwork.ext e)).sum =
        D.toPANetwork.tau x ⟨i, p⟩ + q * D.toPANetwork.pathExt ⟨i, p⟩ := fun p => by
      rw [path_lin, hcs']; rfl
    rw [e1, e1]; exact h
  have hlow : ∑ e, (cs e + q * D.toPANetwork.ext e) * D.toPANetwork.load x e ≤
      ∑ i, D.toPANetwork.dem i * Dm D.toPANetwork (fun e => cs e + q * D.toPANetwork.ext e) i := dual_lower x hx0 hd hD _ hW
  have hexp : ∑ e, (cs e + q * D.toPANetwork.ext e) * D.toPANetwork.load x e = ∑ e, cs e * D.toPANetwork.load x e + q * D.toPANetwork.Gx x :=
    lin_sum _ x cs q
  have hconj : ∀ e, conj D.toPANetwork e (cs e) = cs e * D.toPANetwork.load x e - pot D.toPANetwork e (D.toPANetwork.load x e) := fun e => by
    rw [hcs, travelCost_eq]; exact conj_at (hOK (B := B) hD e) _ (hℓ0 e)
  have hT : ∑ e, pot D.toPANetwork e (D.toPANetwork.load x e) ≤ T := by
    have : T = ∑ i, D.toPANetwork.dem i * Dm D.toPANetwork (fun e => cs e + q * D.toPANetwork.ext e) i - q * B -
        ∑ e, conj D.toPANetwork e (cs e) := hTdef
    rw [this, Finset.sum_congr rfl fun e _ => hconj e, Finset.sum_sub_distrib]
    linarith
  let zs : Fin (D.toPANetwork.nE + 2) → ℝ := fun i =>
    if h : (i : ℕ) < D.toPANetwork.nE then cs ⟨i, h⟩ else if (i : ℕ) = D.toPANetwork.nE then q else T
  have hzy : ∀ e, zs (yI D.toPANetwork e) = cs e := fun e => by
    show (if h : (e : ℕ) < D.toPANetwork.nE then cs ⟨e, h⟩ else _) = cs e
    rw [dif_pos e.2]
  have hzm : zs (muI D.toPANetwork) = q := by
    show (if h : D.toPANetwork.nE < D.toPANetwork.nE then _ else if D.toPANetwork.nE = D.toPANetwork.nE then q else T) = q
    rw [dif_neg (lt_irrefl _), if_pos rfl]
  have hzt : zs (tI D.toPANetwork) = T := by
    show (if h : D.toPANetwork.nE + 1 < D.toPANetwork.nE then _ else if D.toPANetwork.nE + 1 = D.toPANetwork.nE then q else T) = T
    rw [dif_neg (by omega), if_neg (by omega)]
  have hzfun : (fun e => zs (yI D.toPANetwork e)) = cs := funext hzy
  refine ⟨zs, ⟨fun e => ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [hzy]; exact hcsY e
  · rw [hzm]; exact hq0
  · rw [hzm]; exact hqM
  · rw [hzt]
    have hge := hR_ge (B := B) hD hB cs q hcsY ⟨hq0, hqM⟩
    have hTl : (cTlow (toInp D B) : ℝ) = chmin (toInp D B) - 2 * crad (toInp D B) := by
      simp [cTlow]
    have hr := crad_eq (D := D) (B := B)
    have hY1 : (1 : ℝ) ≤ cY (toInp D B) := cY_one
    have hM1 : (1 : ℝ) ≤ cM (toInp D B) := cM_one hD
    have : (0 : ℝ) ≤ crad (toInp D B) := by rw [hr]; have := le_min hY1 hM1; linarith
    rw [hTl, hTdef]; linarith
  · rw [hzt, hzm, hzfun, hTdef]
  · intro y μ hy hμ
    rw [hzt]
    have hup : ∑ i, D.toPANetwork.dem i * Dm D.toPANetwork (fun e => y e + μ * D.toPANetwork.ext e) i ≤
        ∑ e, (y e + μ * D.toPANetwork.ext e) * D.toPANetwork.load x e := dual_upper x hx0 hd _
    have hup' : ∑ e, (y e + μ * D.toPANetwork.ext e) * D.toPANetwork.load x e = ∑ e, y e * D.toPANetwork.load x e + μ * D.toPANetwork.Gx x :=
      lin_sum _ x y μ
    have hfy : ∑ e, (cm0 (toInp D B) : ℝ) / 2 * (D.toPANetwork.load x e - cinv D.toPANetwork e (y e)) ^ 2 ≤
        ∑ e, (pot D.toPANetwork e (D.toPANetwork.load x e) + conj D.toPANetwork e (y e) - y e * D.toPANetwork.load x e) :=
      Finset.sum_le_sum fun e _ => edge_fy (hOK (B := B) hD e) _ _ (hℓ0 e)
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hfy
    have hRy : hR D.toPANetwork B y μ = ∑ i, D.toPANetwork.dem i * Dm D.toPANetwork (fun e => y e + μ * D.toPANetwork.ext e) i - μ * B -
        ∑ e, conj D.toPANetwork e (y e) := rfl
    have hμG : μ * (D.toPANetwork.Gx x - B) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hμ (by linarith)
    rw [mul_sub] at hμG
    rw [hRy]
    have h1 : ∑ e, pot D.toPANetwork e (D.toPANetwork.load x e) + ∑ e, conj D.toPANetwork e (y e) -
        ∑ e, y e * D.toPANetwork.load x e ≤ T + ∑ e, conj D.toPANetwork e (y e) -
        ∑ e, y e * D.toPANetwork.load x e := by linarith
    have h2 : T + ∑ e, conj D.toPANetwork e (y e) - ∑ e, y e * D.toPANetwork.load x e ≤
        T - (∑ i, D.toPANetwork.dem i * Dm D.toPANetwork (fun e => y e + μ * D.toPANetwork.ext e) i -
          μ * B - ∑ e, conj D.toPANetwork e (y e)) := by linarith
    exact hfy.trans (h1.trans h2)
end CPT2
end

section
namespace CPT2.ORACLE
open CPT2
variable (E : List Edge) (w : List ℚ)
def IsWalkI : ℕ → List ℕ → ℕ → Prop
  | u, [], v => u = v
  | u, k :: L, v => k < E.length ∧ (E.getD k default).tl = u ∧ IsWalkI (E.getD k default).hd L v
def wsum (L : List ℕ) : ℚ := (L.map (fun k => w.getD k 0)).sum
theorem isWalkI_concat (u v : ℕ) (L : List ℕ) (k : ℕ) :
    IsWalkI E u (L ++ [k]) v ↔ ∃ m, IsWalkI E u L m ∧ k < E.length ∧
      (E.getD k default).tl = m ∧ (E.getD k default).hd = v := by
  induction L generalizing u with
  | nil =>
    simp only [List.nil_append, IsWalkI]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨u, rfl, h1, h2, h3⟩
    · rintro ⟨m, rfl, h1, h2, h3⟩; exact ⟨h1, h2, h3⟩
  | cons j L ih =>
    simp only [List.cons_append, IsWalkI, ih]
    constructor
    · rintro ⟨h1, h2, m, h3, h4⟩; exact ⟨m, ⟨h1, h2, h3⟩, h4⟩
    · rintro ⟨m, ⟨h1, h2, h3⟩, h4⟩; exact ⟨h1, h2, m, h3, h4⟩
theorem wsum_concat (L : List ℕ) (k : ℕ) : wsum w (L ++ [k]) = wsum w L + w.getD k 0 := by
  simp [wsum]
theorem foldl_optMin_spec {α : Type} (l : List α) (f : α → Option ℚ) (b : Option ℚ) :
    (l.foldl (fun best x => optMin best (f x)) b = none ↔ b = none ∧ ∀ x ∈ l, f x = none) ∧
    ∀ d, l.foldl (fun best x => optMin best (f x)) b = some d →
      (b = some d ∨ ∃ x ∈ l, f x = some d) ∧ (∀ a, b = some a → d ≤ a) ∧
        ∀ x ∈ l, ∀ a, f x = some a → d ≤ a := by
  induction l generalizing b with
  | nil =>
    refine ⟨by simp, fun d hd => ?_⟩
    simp only [List.foldl_nil] at hd
    refine ⟨Or.inl hd, fun a ha => ?_, by simp⟩
    rw [hd] at ha; cases ha; exact le_rfl
  | cons x l ih =>
    simp only [List.foldl_cons]
    obtain ⟨ih1, ih2⟩ := ih (optMin b (f x))
    refine ⟨?_, ?_⟩
    · rw [ih1]
      cases b <;> cases hfx : f x <;> simp [optMin, hfx]
    · intro d hd
      obtain ⟨h1, h2, h3⟩ := ih2 d hd
      refine ⟨?_, ?_, ?_⟩
      · rcases h1 with h1 | ⟨y, hy, hfy⟩
        · cases b with
          | none => cases hfx : f x <;> simp_all [optMin]
          | some a =>
            cases hfx : f x with
            | none => simp_all [optMin]
            | some c =>
              simp only [optMin, hfx, Option.some.injEq] at h1
              rcases min_choice a c with h | h
              · left; rw [← h1, h]
              · right; exact ⟨x, by simp, by rw [hfx, ← h1, h]⟩
        · right; exact ⟨y, by simp [hy], hfy⟩
      · intro a ha; subst ha
        cases hfx : f x with
        | none => exact h2 a (by simp [optMin, hfx])
        | some c => exact (h2 (min a c) (by simp [optMin, hfx])).trans (min_le_left _ _)
      · intro y hy a hya
        rcases List.mem_cons.1 hy with rfl | hy
        · cases b with
          | none => exact h2 a (by simp [optMin, hya])
          | some b' => exact (h2 (min b' a) (by simp [optMin, hya])).trans (min_le_right _ _)
        · exact h3 y hy a hya
theorem relax_eq (dist : List (Option ℚ)) (v : ℕ) :
    relax E w dist v = (List.range E.length).foldl (fun best k => optMin best
      (if (E.getD k default).hd = v then
        (dist.getD (E.getD k default).tl none).map (fun a => a + w.getD k 0) else none))
      (dist.getD v none) := by
  unfold relax
  congr 1
  funext best k
  split_ifs
  · rfl
  · cases best <;> rfl
theorem getD_range_map {α : Type} (n v : ℕ) (f : ℕ → α) (x : α) (hv : v < n) :
    ((List.range n).map f).getD v x = f v := by
  simp [List.getD_eq_getElem?_getD, hv]
theorem bfStep_length (dist : List (Option ℚ)) : (bfStep E w dist).length = dist.length := by
  simp [bfStep]
theorem bfStep_getD (dist : List (Option ℚ)) (v : ℕ) (hv : v < dist.length) :
    (bfStep E w dist).getD v none = relax E w dist v := by
  unfold bfStep; exact getD_range_map _ _ _ _ hv
def BFInv (nV s k : ℕ) (dist : List (Option ℚ)) : Prop :=
  dist.length = nV ∧ ∀ v < nV,
    (∀ d, dist.getD v none = some d →
      (∃ L, IsWalkI E s L v ∧ L.length ≤ k ∧ wsum w L = d) ∧
        ∀ L, IsWalkI E s L v → L.length ≤ k → d ≤ wsum w L) ∧
    (dist.getD v none = none → ∀ L, IsWalkI E s L v → L.length ≤ k → False)
theorem BFInv.some_of_walk {nV s k : ℕ} {dist : List (Option ℚ)} (h : BFInv E w nV s k dist)
    {v : ℕ} (hv : v < nV) {L : List ℕ} (hL : IsWalkI E s L v) (hk : L.length ≤ k) :
    ∃ a, dist.getD v none = some a ∧ a ≤ wsum w L := by
  cases hd : dist.getD v none with
  | none => exact ((h.2 v hv).2 hd L hL hk).elim
  | some a => exact ⟨a, rfl, (h.2 v hv).1 a hd |>.2 L hL hk⟩
theorem bf_spec (nV s : ℕ)
    (hE : ∀ k < E.length, (E.getD k default).tl < nV ∧ (E.getD k default).hd < nV) :
    ∀ k, BFInv E w nV s k (bfRound nV E w s k) := by
  intro k
  induction k with
  | zero =>
    refine ⟨by simp [bfRound, bfInit], fun v hv => ⟨fun d hd => ?_, fun hd L hL hk => ?_⟩⟩
    · simp only [bfRound, Function.iterate_zero, id, bfInit] at hd
      rw [getD_range_map _ _ _ _ hv] at hd
      split_ifs at hd with hvs
      · cases hd; subst hvs
        refine ⟨⟨[], rfl, le_rfl, by simp [wsum]⟩, fun L hL hk => ?_⟩
        have : L = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst this; simp [wsum]
    · simp only [bfRound, Function.iterate_zero, id, bfInit] at hd
      rw [getD_range_map _ _ _ _ hv] at hd
      have : L = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst this
      simp only [IsWalkI] at hL
      subst hL; simp at hd
  | succ k ih =>
    have hround : bfRound nV E w s (k + 1) = bfStep E w (bfRound nV E w s k) := by
      simp only [bfRound]; exact Function.iterate_succ_apply' _ _ _
    rw [hround]
    refine ⟨by rw [bfStep_length]; exact ih.1, fun v hv => ?_⟩
    have hvl : v < (bfRound nV E w s k).length := by rw [ih.1]; exact hv
    rw [bfStep_getD _ _ _ _ hvl, relax_eq]
    obtain ⟨hf1, hf2⟩ := foldl_optMin_spec (List.range E.length) (fun j =>
      if (E.getD j default).hd = v then
        ((bfRound nV E w s k).getD (E.getD j default).tl none).map (fun a => a + w.getD j 0)
      else none) ((bfRound nV E w s k).getD v none)
    refine ⟨fun d hd => ?_, fun hd L hL hk => ?_⟩
    · obtain ⟨h1, h2, h3⟩ := hf2 d hd
      refine ⟨?_, fun L hL hk => ?_⟩
      · rcases h1 with h1 | ⟨j, hj, hgj⟩
        · obtain ⟨L, hL, hlen, hs⟩ := ((ih.2 v hv).1 d h1).1
          exact ⟨L, hL, by omega, hs⟩
        · have hjE := List.mem_range.1 hj
          split_ifs at hgj with hhd
          cases ht : (bfRound nV E w s k).getD (E.getD j default).tl none with
          | none => rw [ht] at hgj; simp at hgj
          | some a =>
            rw [ht] at hgj; simp only [Option.map_some, Option.some.injEq] at hgj
            obtain ⟨L, hL, hlen, hs⟩ := ((ih.2 _ (hE j hjE).1).1 a ht).1
            refine ⟨L ++ [j], (isWalkI_concat E s v L j).2 ⟨_, hL, hjE, rfl, hhd⟩, by simp; omega, ?_⟩
            rw [wsum_concat, hs, hgj]
      · rcases List.eq_nil_or_concat L with rfl | ⟨L', j, rfl⟩
        · obtain ⟨a, ha, hle⟩ := ih.some_of_walk E w hv hL (by simp)
          exact (h2 a ha).trans hle
        · rw [List.concat_eq_append] at hL hk ⊢
          obtain ⟨m, hL', hjE, htl, hhd⟩ := (isWalkI_concat E s v L' j).1 hL
          have hmn : m < nV := htl ▸ (hE j hjE).1
          obtain ⟨a, ha, hle⟩ := ih.some_of_walk E w hmn hL' (by simp at hk; omega)
          have := h3 j (List.mem_range.2 hjE) (a + w.getD j 0) (by rw [if_pos hhd, htl, ha]; rfl)
          rw [wsum_concat]; linarith
    · obtain ⟨h1, h2⟩ := hf1.1 hd
      rcases List.eq_nil_or_concat L with rfl | ⟨L', j, rfl⟩
      · obtain ⟨a, ha, -⟩ := ih.some_of_walk E w hv hL (by simp)
        rw [h1] at ha; simp at ha
      · rw [List.concat_eq_append] at hL hk
        obtain ⟨m, hL', hjE, htl, hhd⟩ := (isWalkI_concat E s v L' j).1 hL
        have hmn : m < nV := htl ▸ (hE j hjE).1
        obtain ⟨a, ha, -⟩ := ih.some_of_walk E w hmn hL' (by simp at hk; omega)
        have := h2 j (List.mem_range.2 hjE)
        rw [if_pos hhd, htl, ha] at this; simp at this
def WInv (nV s t : ℕ) (d : ℚ) (st : ℕ × ℕ × List ℕ) : Prop :=
  st.2.1 < nV ∧ ∃ a, (bfRound nV E w s st.1).getD st.2.1 none = some a ∧
    IsWalkI E st.2.1 st.2.2 t ∧ a + wsum w st.2.2 = d
theorem backStep_fst (nV s : ℕ) (st : ℕ × ℕ × List ℕ) :
    (backStep nV E w s st).1 = st.1 - 1 := by
  unfold backStep
  split_ifs with h0 h1
  · rw [h0]
  · rfl
  · split <;> rfl
theorem backStep_inv (nV s t : ℕ) (d : ℚ)
    (hE : ∀ k < E.length, (E.getD k default).tl < nV ∧ (E.getD k default).hd < nV)
    (st : ℕ × ℕ × List ℕ) (h : WInv E w nV s t d st) : WInv E w nV s t d (backStep nV E w s st) := by
  obtain ⟨k, v, acc⟩ := st
  obtain ⟨hv, a, ha, hw, hsum⟩ := h
  simp only at hv ha hw hsum
  unfold backStep
  simp only
  split_ifs with h0 h1
  · exact ⟨hv, a, ha, hw, hsum⟩
  · exact ⟨hv, a, h1 ▸ ha, hw, hsum⟩
  · split
    next j hj =>
      obtain ⟨hjr, hp⟩ := List.find?_eq_some_iff_append.1 hj |>.1 |> fun hp =>
        (⟨List.mem_range.1 (List.mem_of_find?_eq_some hj), hp⟩ : _ ∧ _)
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
      obtain ⟨hhd, hmap⟩ := hp
      rw [ha] at hmap
      cases hb : (bfRound nV E w s (k - 1)).getD (E.getD j default).tl none with
      | none => rw [hb] at hmap; simp at hmap
      | some b =>
        rw [hb] at hmap
        simp only [Option.map_some, Option.some.injEq] at hmap
        refine ⟨(hE j hjr).1, b, hb, ⟨hjr, rfl, hhd ▸ hw⟩, ?_⟩
        simp only [wsum, List.map_cons, List.sum_cons] at hsum ⊢
        linarith
    next hn =>
      exfalso
      have hk : k = (k - 1) + 1 := by omega
      have hround : bfRound nV E w s k = bfStep E w (bfRound nV E w s (k - 1)) := by
        rw [hk]; simp only [bfRound]; rw [Nat.add_sub_cancel]; exact Function.iterate_succ_apply' _ _ _
      have hlen := (bf_spec E w nV s hE (k - 1)).1
      rw [hround, bfStep_getD _ _ _ _ (by rw [hlen]; exact hv), relax_eq] at ha
      obtain ⟨h1', -, -⟩ := (foldl_optMin_spec (List.range E.length) (fun j =>
        if (E.getD j default).hd = v then
          ((bfRound nV E w s (k - 1)).getD (E.getD j default).tl none).map (fun a => a + w.getD j 0)
        else none) ((bfRound nV E w s (k - 1)).getD v none)).2 a ha
      rcases h1' with h1' | ⟨j, hj, hgj⟩
      · apply h1; rw [h1', hround, bfStep_getD _ _ _ _ (by rw [hlen]; exact hv), relax_eq, ha]
      · split_ifs at hgj with hhd
        rw [List.find?_eq_none] at hn
        have := hn j hj
        simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at this
        apply this hhd
        rw [hgj, hround, bfStep_getD _ _ _ _ (by rw [hlen]; exact hv), relax_eq, ha]
theorem walkTo_spec (nV s t : ℕ) (d : ℚ)
    (hE : ∀ k < E.length, (E.getD k default).tl < nV ∧ (E.getD k default).hd < nV)
    (ht : t < nV) (hd : (bfRound nV E w s nV).getD t none = some d) :
    IsWalkI E s (walkTo nV E w s t) t ∧ wsum w (walkTo nV E w s t) = d := by
  have key : ∀ i ≤ nV, ((backStep nV E w s)^[i] (nV, t, [])).1 = nV - i ∧
      WInv E w nV s t d ((backStep nV E w s)^[i] (nV, t, [])) := by
    intro i
    induction i with
    | zero => intro _; exact ⟨rfl, ht, d, hd, rfl, by simp [wsum]⟩
    | succ i ih =>
      intro hi
      obtain ⟨h1, h2⟩ := ih (by omega)
      rw [Function.iterate_succ_apply']
      exact ⟨by rw [backStep_fst, h1]; omega, backStep_inv E w nV s t d hE _ h2⟩
  obtain ⟨h1, hv, a, ha, hw, hsum⟩ := key nV le_rfl
  rw [h1, Nat.sub_self] at ha
  simp only [bfRound, Function.iterate_zero, id, bfInit] at ha
  rw [getD_range_map _ _ _ _ hv] at ha
  split_ifs at ha with hvs
  cases ha
  rw [hvs] at hw
  exact ⟨hw, by simpa [walkTo] using hsum⟩
section Net
open CarbonPricingTraffic
variable (N : PANetwork)
theorem walkNodes_eq (v : Fin N.nV) (l : List (Fin N.nE)) : N.walkNodes v l = v :: l.map N.head := by
  induction l generalizing v with
  | nil => rfl
  | cons e l ih => simp [PANetwork.walkNodes, ih]
theorem tail_mem_walkNodes {u w : Fin N.nV} {l : List (Fin N.nE)} (hw : N.IsWalk u l w)
    {e : Fin N.nE} (he : e ∈ l) : N.tail e ∈ N.walkNodes u l := by
  induction l generalizing u with
  | nil => simp at he
  | cons f l ih =>
    obtain ⟨h1, h2⟩ := hw
    rcases List.mem_cons.1 he with rfl | he
    · simp [PANetwork.walkNodes, h1]
    · simp only [PANetwork.walkNodes, List.mem_cons]; exact Or.inr (ih h2 he)
theorem split_at_node {a b u : Fin N.nV} {l : List (Fin N.nE)} (hw : N.IsWalk a l b)
    (hu : u ∈ N.walkNodes a l) :
    ∃ l1 l2, l = l1 ++ l2 ∧ N.IsWalk u l2 b ∧ ∃ L1, N.walkNodes a l = L1 ++ N.walkNodes u l2 := by
  induction l generalizing a with
  | nil =>
    simp only [PANetwork.walkNodes, List.mem_singleton] at hu
    subst hu; exact ⟨[], [], rfl, hw, [], rfl⟩
  | cons e l ih =>
    by_cases hua : u = a
    · subst hua; exact ⟨[], e :: l, rfl, hw, [], rfl⟩
    · obtain ⟨h1, h2⟩ := hw
      simp only [PANetwork.walkNodes, List.mem_cons, hua, false_or] at hu
      obtain ⟨l1, l2, rfl, hw2, L1, hL⟩ := ih h2 hu
      exact ⟨e :: l1, l2, rfl, hw2, a :: L1, by simp [PANetwork.walkNodes, hL]⟩
theorem shortcut : ∀ (l : List (Fin N.nE)) (v w : Fin N.nV), N.IsWalk v l w →
    ∃ q : N.SPathBetween v w, q.1.Sublist l := by
  intro l
  induction l with
  | nil =>
    intro v w hw
    exact ⟨⟨[], List.nodup_nil, hw, by simp [PANetwork.walkNodes]⟩, List.Sublist.refl _⟩
  | cons e l ih =>
    intro v w hw
    obtain ⟨h1, h2⟩ := hw
    obtain ⟨⟨q, hqn, hqw, hqv⟩, hsub⟩ := ih _ _ h2
    by_cases hv : v ∈ N.walkNodes (N.head e) q
    · obtain ⟨l1, l2, rfl, hw2, L1, hL⟩ := split_at_node N hqw hv
      refine ⟨⟨l2, hqn.sublist (List.sublist_append_right _ _), hw2, ?_⟩, ?_⟩
      · rw [hL] at hqv; exact hqv.of_append_right
      · exact ((List.sublist_append_right _ _).trans hsub).trans (List.sublist_cons_self _ _)
    · refine ⟨⟨e :: q, ?_, ⟨h1, hqw⟩, ?_⟩, hsub.cons_cons e⟩
      · refine List.nodup_cons.2 ⟨fun he => hv ?_, hqn⟩
        rw [← h1]; exact tail_mem_walkNodes N hqw he
      · simp only [PANetwork.walkNodes]; exact List.nodup_cons.2 ⟨hv, hqv⟩
theorem spath_length_lt {u v : Fin N.nV} (p : N.SPathBetween u v) : p.1.length < N.nV := by
  have h := p.2.2.2
  rw [walkNodes_eq] at h
  have := h.length_le_card
  simp at this; omega
theorem Dm_le_walk (wR : Fin N.nE → ℝ) (hw : ∀ e, 0 ≤ wR e) (i : Fin N.nI) (l : List (Fin N.nE))
    (hl : N.IsWalk (N.src i) l (N.snk i)) : Dm N wR i ≤ (l.map wR).sum := by
  obtain ⟨q, hq⟩ := shortcut N l _ _ hl
  have hb : BddBelow (Set.range fun p : N.SPath i => (p.1.map wR).sum) :=
    (Set.finite_range _).bddBelow
  refine (ciInf_le hb q).trans ?_
  exact (hq.map wR).sum_le_sum (fun a ha => by
    obtain ⟨e, -, rfl⟩ := List.mem_map.1 ha; exact hw e)
end Net
section Inp
open CarbonPricingTraffic
variable (D : RatNetwork) (B : ℚ)
theorem toInp_E_length : (toInp D B).E.length = D.nE := by simp [toInp, Inp.E]
theorem toInp_nE : (toInp D B).nE = D.nE := toInp_E_length D B
theorem toInp_tl (e : Fin D.nE) : ((toInp D B).E.getD e default).tl = (D.tail e : ℕ) :=
  (toInp_edge D B e).2.2.2.2.1
theorem toInp_hd (e : Fin D.nE) : ((toInp D B).E.getD e default).hd = (D.head e : ℕ) :=
  (toInp_edge D B e).2.2.2.2.2
theorem toInp_hE : ∀ k < (toInp D B).E.length,
    ((toInp D B).E.getD k default).tl < (toInp D B).nV ∧
      ((toInp D B).E.getD k default).hd < (toInp D B).nV := by
  intro k hk
  rw [toInp_E_length] at hk
  rw [toInp_tl D B ⟨k, hk⟩, toInp_hd D B ⟨k, hk⟩]
  exact ⟨(D.tail _).2, (D.head _).2⟩
theorem walk_iff (u v : Fin D.nV) (L : List ℕ) :
    IsWalkI (toInp D B).E u L v ↔
      ∃ l : List (Fin D.nE), l.map Fin.val = L ∧ D.toPANetwork.IsWalk u l v := by
  induction L generalizing u with
  | nil =>
    simp only [IsWalkI]
    constructor
    · intro h; exact ⟨[], rfl, Fin.ext h⟩
    · rintro ⟨l, hl, hw⟩
      have : l = [] := List.map_eq_nil_iff.1 hl
      subst this; exact congrArg Fin.val hw
  | cons k L ih =>
    simp only [IsWalkI]
    constructor
    · rintro ⟨hk, htl, hw⟩
      rw [toInp_E_length] at hk
      rw [toInp_hd D B ⟨k, hk⟩] at hw
      rw [toInp_tl D B ⟨k, hk⟩] at htl
      obtain ⟨l, hl, hw'⟩ := (ih (D.head ⟨k, hk⟩)).1 hw
      exact ⟨⟨k, hk⟩ :: l, by simp [hl], Fin.ext htl, hw'⟩
    · rintro ⟨l, hl, hw⟩
      cases l with
      | nil => simp at hl
      | cons e l =>
        simp only [List.map_cons, List.cons.injEq] at hl
        obtain ⟨rfl, hl⟩ := hl
        obtain ⟨h1, h2⟩ := hw
        refine ⟨by rw [toInp_E_length]; exact e.2, ?_, ?_⟩
        · rw [toInp_tl D B e]; exact congrArg Fin.val h1
        · rw [toInp_hd D B e]; exact (ih (D.head e)).2 ⟨l, hl, h2⟩
theorem wsum_cast (w : List ℚ) (l : List (Fin D.nE)) :
    ((wsum w (l.map Fin.val) : ℚ) : ℝ) = (l.map fun e : Fin D.nE => ((w.getD (e : ℕ) 0 : ℚ) : ℝ)).sum := by
  induction l with
  | nil => simp [wsum]
  | cons e l ih =>
    simp only [wsum, List.map_cons, List.sum_cons, Rat.cast_add] at ih ⊢
    rw [ih]
theorem dist_spec (hD : D.toPANetwork.WellFormed) (w : List ℚ) (hw : ∀ e : Fin D.nE, 0 ≤ w.getD e 0)
    (i : Fin D.nI) :
    (∃ l : List (Fin D.nE),
        l.map Fin.val = walkTo (toInp D B).nV (toInp D B).E w (D.src i) (D.snk i) ∧
        D.toPANetwork.IsWalk (D.src i) l (D.snk i)) ∧
      distTo (toInp D B).nV (toInp D B).E w (D.src i) (D.snk i) =
        wsum w (walkTo (toInp D B).nV (toInp D B).E w (D.src i) (D.snk i)) ∧
      ((distTo (toInp D B).nV (toInp D B).E w (D.src i) (D.snk i) : ℚ) : ℝ) =
        Dm D.toPANetwork (fun e => ((w.getD e 0 : ℚ) : ℝ)) i := by
  set I := toInp D B
  have hE := toInp_hE D B
  have hBF := bf_spec I.E w I.nV (D.src i) hE I.nV
  obtain ⟨p0⟩ := hD.2.1 i
  have hp0 : IsWalkI I.E (D.src i) (p0.1.map Fin.val) (D.snk i) :=
    (walk_iff D B _ _ _).2 ⟨p0.1, rfl, p0.2.2.1⟩
  have hlen0 : (p0.1.map Fin.val).length ≤ I.nV := by
    have := spath_length_lt D.toPANetwork p0
    simp only [List.length_map]; exact this.le
  obtain ⟨d, hd, -⟩ := hBF.some_of_walk I.E w (D.snk i).2 hp0 hlen0
  obtain ⟨hW, hWs⟩ := walkTo_spec I.E w I.nV (D.src i) (D.snk i) d hE (D.snk i).2 hd
  have hdist : distTo I.nV I.E w (D.src i) (D.snk i) = d := by
    simp only [distTo]; rw [hd]; rfl
  obtain ⟨l, hl, hlw⟩ := (walk_iff D B _ _ _).1 hW
  refine ⟨⟨l, hl, hlw⟩, by rw [hdist, hWs], ?_⟩
  have hwR : ∀ e : Fin D.nE, 0 ≤ ((w.getD e 0 : ℚ) : ℝ) := fun e => by exact_mod_cast hw e
  apply le_antisymm
  · have : Nonempty (D.toPANetwork.SPath i) := ⟨p0⟩
    refine le_ciInf fun p => ?_
    have hp : IsWalkI I.E (D.src i) (p.1.map Fin.val) (D.snk i) :=
      (walk_iff D B _ _ _).2 ⟨p.1, rfl, p.2.2.1⟩
    have hlen : (p.1.map Fin.val).length ≤ I.nV := by
      have := spath_length_lt D.toPANetwork p
      simp only [List.length_map]; exact this.le
    have := ((hBF.2 _ (D.snk i).2).1 d hd).2 _ hp hlen
    rw [hdist]
    have h2 : ((wsum w (p.1.map Fin.val) : ℚ) : ℝ) = _ := wsum_cast D w p.1
    exact (by exact_mod_cast this : (d : ℝ) ≤ (wsum w (p.1.map Fin.val) : ℚ)).trans_eq h2
  · rw [hdist, ← hWs, ← hl, wsum_cast]
    exact Dm_le_walk D.toPANetwork (fun e => ((w.getD e 0 : ℚ) : ℝ)) hwR i l hlw
end Inp
section Dual
open CarbonPricingTraffic
theorem getV_mkV (n : ℕ) (g : ℕ → ℚ) (i : ℕ) (h : i < n) : getV (mkV n g) i = g i :=
  getD_range_map n i g 0 h
theorem getV_append_lt (L : List ℚ) (x : ℚ) (i : ℕ) (h : i < L.length) :
    getV (L ++ [x]) i = getV L i := by
  simp [getV, List.getD_eq_getElem?_getD, List.getElem?_append_left h]
theorem getV_append_eq (L : List ℚ) (x : ℚ) : getV (L ++ [x]) L.length = x := by
  simp [getV, List.getD_eq_getElem?_getD]
theorem getV_append_eq' (L : List ℚ) (x : ℚ) (i : ℕ) (h : L.length = i) :
    getV (L ++ [x]) i = x := by subst h; exact getV_append_eq L x
theorem sum_range_fin (n : ℕ) (f : ℕ → ℝ) : ((List.range n).map f).sum = ∑ i : Fin n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Fin.sum_univ_castSucc]; simp
theorem sum_range_fin_q (n : ℕ) (f : ℕ → ℚ) :
    ((((List.range n).map f).sum : ℚ) : ℝ) = ∑ i : Fin n, ((f i : ℚ) : ℝ) := by
  rw [Rat.cast_list_sum, List.map_map]; exact sum_range_fin n (fun i => ((f i : ℚ) : ℝ))
theorem list_sum_count {n : ℕ} (l : List (Fin n)) (f : Fin n → ℝ) :
    (l.map f).sum = ∑ e, (l.count e : ℝ) * f e := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.count_cons]
    push_cast
    simp only [add_mul, Finset.sum_add_distrib, beq_iff_eq]
    rw [add_comm]; congr 1
    simp
theorem count_val {n : ℕ} (l : List (Fin n)) (e : Fin n) :
    (l.map Fin.val).count (e : ℕ) = l.count e :=
  List.count_map_of_injective _ _ Fin.val_injective _
variable (D : RatNetwork) (B : ℚ)
theorem toInp_C_sum (F : Comm → ℚ) :
    ((toInp D B).C.map F).sum = ∑ i : Fin D.nI, F ((D.src i : ℕ), (D.snk i : ℕ), D.dem i) := by
  simp [toInp, Inp.C, List.map_ofFn, List.sum_ofFn, Function.comp_def]
theorem econj_cast (e : Fin D.nE) (q : ℚ) :
    ((econj ((toInp D B).edge e) q : ℚ) : ℝ) = conj D.toPANetwork e (q : ℝ) := by
  obtain ⟨h1, h2, h3, -⟩ := toInp_edge D B e
  simp only [econj, conj]; rw [econjG_cast, h1, h2, h3]
theorem einv_cast (e : Fin D.nE) (q : ℚ) :
    ((einv ((toInp D B).edge e) q : ℚ) : ℝ) = cinv D.toPANetwork e (q : ℝ) := by
  obtain ⟨h1, h2, h3, -⟩ := toInp_edge D B e
  simp only [einv, cinv]; rw [einvG_cast, h1, h2, h3]
theorem conj_subgrad (hD : D.toPANetwork.WellFormed) (e : Fin D.nE) (y y' : ℝ) :
    conj D.toPANetwork e y + cinv D.toPANetwork e y * (y' - y) ≤ conj D.toPANetwork e y' := by
  obtain ⟨hm, -, hms⟩ := cm0_spec D 0 hD
  have hok := edgeOK_of_wf D.toPANetwork hD e _ (by exact_mod_cast hm) (hms e)
  have h1 := edge_fy hok (einvG (bpL D.toPANetwork e) (slL D.toPANetwork e) (ofL D.toPANetwork e) y)
    y' (edge_inv_nonneg hok y)
  have h0 : (0 : ℝ) ≤ (cm0 (toInp D 0) : ℝ) / 2 *
      (einvG (bpL D.toPANetwork e) (slL D.toPANetwork e) (ofL D.toPANetwork e) y -
        einvG (bpL D.toPANetwork e) (slL D.toPANetwork e) (ofL D.toPANetwork e) y') ^ 2 := by
    have : (0 : ℝ) < cm0 (toInp D 0) := by exact_mod_cast hm
    positivity
  simp only [conj, cinv, econjG] at h1 ⊢
  nlinarith
section Lin
variable {nI nE : ℕ} (a : Fin nI → ℝ) (c : Fin nI → Fin nE → ℝ)
def T (x : Fin nE → ℝ) : ℝ := ∑ i, ∑ e, a i * c i e * x e
theorem T_L1 (x : Fin nE → ℝ) : ∑ i, a i * ∑ e, c i e * x e = T a c x := by
  unfold T; apply Finset.sum_congr rfl; intro i _; rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro e _; ring
theorem T_L2 (x : Fin nE → ℝ) : ∑ e, (∑ i, a i * c i e) * x e = T a c x := by
  unfold T; rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro e _; rw [Finset.sum_mul]
theorem T_lin (x y : Fin nE → ℝ) (μ : ℝ) :
    T a c (fun e => x e + μ * y e) = T a c x + μ * T a c y := by
  unfold T; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro e _; ring
theorem T_sub (x y : Fin nE → ℝ) : T a c (fun e => x e - y e) = T a c x - T a c y := by
  unfold T; rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro i _; rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro e _; ring
end Lin
theorem dual_facts (hD : D.toPANetwork.WellFormed) (yQ : List ℚ) (μQ : ℚ)
    (hy : ∀ e : Fin D.nE, 0 ≤ getV yQ e) (hμ : 0 ≤ μQ) :
    ((dualVal (toInp D B) yQ μQ : ℚ) : ℝ) =
        hR D.toPANetwork B (fun e => ((getV yQ e : ℚ) : ℝ)) μQ ∧
    ∀ (y' : Fin D.nE → ℝ) (μ' : ℝ), (∀ e, 0 ≤ y' e) → 0 ≤ μ' →
      hR D.toPANetwork B y' μ' ≤ ((dualVal (toInp D B) yQ μQ : ℚ) : ℝ) +
        ∑ e : Fin D.nE, ((getV (supgrad (toInp D B) yQ μQ) e : ℚ) : ℝ) * (y' e - getV yQ e) +
        ((getV (supgrad (toInp D B) yQ μQ) D.nE : ℚ) : ℝ) * (μ' - μQ) := by
  set I := toInp D B with hI
  set w := wvec I yQ μQ with hwdef
  have hnE : I.nE = D.nE := toInp_nE D B
  have hext : ∀ e, 0 ≤ D.toPANetwork.ext e := hD.2.2.2.2.2.1
  have hgR : ∀ e : Fin D.nE, (((I.edge e).g : ℚ) : ℝ) = D.toPANetwork.ext e :=
    fun e => (toInp_edge D B e).2.2.2.1
  have hwe : ∀ e : Fin D.nE, w.getD e 0 = getV yQ e + μQ * (I.edge e).g := by
    intro e; exact getV_mkV _ _ _ (by rw [hnE]; exact e.2)
  have hw : ∀ e : Fin D.nE, 0 ≤ w.getD e 0 := by
    intro e; rw [hwe]
    have hg : (0 : ℚ) ≤ (I.edge e).g := by
      have h1 := hgR e; have h2 := hext e
      exact_mod_cast (show (0 : ℝ) ≤ ((I.edge e).g : ℝ) by rw [h1]; exact h2)
    have := hy e; positivity
  have hwR : ∀ e : Fin D.nE, ((w.getD e 0 : ℚ) : ℝ) = ((getV yQ e : ℚ) : ℝ) + (μQ : ℝ) * D.toPANetwork.ext e := by
    intro e; rw [hwe]; push_cast; rw [hgR]
  have hds := fun i => dist_spec D B hD w hw i
  choose l hl hlw using fun i => (hds i).1
  set cnt : Fin D.nI → Fin D.nE → ℝ := fun i e => ((l i).count e : ℝ) with hcnt
  set dem : Fin D.nI → ℝ := fun i => (D.dem i : ℝ) with hdem
  have hDi : ∀ i, Dm D.toPANetwork (fun e => ((getV yQ e : ℚ) : ℝ) + (μQ : ℝ) * D.toPANetwork.ext e) i =
      ∑ e, cnt i e * (((getV yQ e : ℚ) : ℝ) + (μQ : ℝ) * D.toPANetwork.ext e) := by
    intro i
    have h1 := (hds i).2.2
    have h2 := (hds i).2.1
    have hfun : (fun e : Fin D.toPANetwork.nE => ((w.getD e 0 : ℚ) : ℝ)) =
        (fun e : Fin D.toPANetwork.nE => ((getV yQ e : ℚ) : ℝ) + (μQ : ℝ) * D.toPANetwork.ext e) := funext hwR
    rw [hfun] at h1
    rw [← h1, h2, ← hl i, wsum_cast, list_sum_count]
    apply Finset.sum_congr rfl; intro e _; rw [hwR]
  have hdual : ((dualVal I yQ μQ : ℚ) : ℝ) =
      ∑ i, dem i * ∑ e, cnt i e * (((getV yQ e : ℚ) : ℝ) + (μQ : ℝ) * D.toPANetwork.ext e) - μQ * B -
        ∑ e, conj D.toPANetwork e ((getV yQ e : ℚ) : ℝ) := by
    simp only [dualVal]
    rw [toInp_C_sum, hnE, Rat.cast_sub, Rat.cast_sub, sum_range_fin_q, Rat.cast_mul, Rat.cast_sum]
    simp only [Comm.dem, Comm.src, Comm.snk, Rat.cast_mul]
    congr 1
    · congr 1
      · apply Finset.sum_congr rfl; intro i _
        rw [(hds i).2.2]
        have hfun : (fun e : Fin D.toPANetwork.nE => ((w.getD e 0 : ℚ) : ℝ)) =
            (fun e : Fin D.toPANetwork.nE => ((getV yQ e : ℚ) : ℝ) + (μQ : ℝ) * D.toPANetwork.ext e) := funext hwR
        rw [hfun]; erw [hDi]
    · apply Finset.sum_congr rfl; intro e _; exact econj_cast D B e _
  set yR : Fin D.nE → ℝ := fun e => ((getV yQ e : ℚ) : ℝ) with hyR
  set ext : Fin D.nE → ℝ := fun e => D.toPANetwork.ext e with hextd
  have e2 : ((dualVal I yQ μQ : ℚ) : ℝ) = T dem cnt yR + μQ * T dem cnt ext - μQ * B -
      ∑ e, conj D.toPANetwork e (yR e) := by
    rw [hdual, ← T_lin, ← T_L1]
  refine ⟨?_, ?_⟩
  · rw [hdual]; simp only [hR]
    congr 2
    apply Finset.sum_congr rfl; intro i _
    exact (congrArg (fun t => dem i * t) (hDi i)).symm
  intro y' μ' hy' hμ'
  have hdem : ∀ i, 0 ≤ dem i := fun i => le_of_lt (hD.1 i)
  have hcR : ∀ e, conj D.toPANetwork e (yR e) + cinv D.toPANetwork e (yR e) * (y' e - yR e) ≤
      conj D.toPANetwork e (y' e) := fun e => conj_subgrad D hD e _ _
  have hDm : ∀ i, Dm D.toPANetwork (fun e => y' e + μ' * D.toPANetwork.ext e) i ≤
      ∑ e, cnt i e * (y' e + μ' * ext e) := by
    intro i
    refine (Dm_le_walk D.toPANetwork _ (fun e => by have := hext e; have := hy' e; positivity)
      i (l i) (hlw i)).trans_eq ?_
    exact list_sum_count (l i) _
  have hs_e : ∀ e : Fin D.nE, ((getV (supgrad I yQ μQ) e : ℚ) : ℝ) =
      ∑ i, dem i * cnt i e - cinv D.toPANetwork e (yR e) := by
    intro e
    have hlen : (mkV I.nE (fun k =>
      (I.C.map (fun c => c.dem * ((walkTo I.nV I.E (wvec I yQ μQ) c.src c.snk).count k : ℚ))).sum -
        einv (I.edge k) (getV yQ k))).length = D.nE := by simp [mkV, hnE]
    simp only [supgrad]
    rw [getV_append_lt _ _ _ (by rw [hlen]; exact e.2), getV_mkV _ _ _ (by rw [hnE]; exact e.2),
      toInp_C_sum, Rat.cast_sub, Rat.cast_sum, einv_cast]
    congr 1
    apply Finset.sum_congr rfl; intro i _
    simp only [Comm.dem, Comm.src, Comm.snk, Rat.cast_mul, Rat.cast_natCast]
    rw [← hl i, count_val]
  have hs_mu : ((getV (supgrad I yQ μQ) D.nE : ℚ) : ℝ) = T dem cnt ext - B := by
    have hlen : (mkV I.nE (fun k =>
      (I.C.map (fun c => c.dem * ((walkTo I.nV I.E (wvec I yQ μQ) c.src c.snk).count k : ℚ))).sum -
        einv (I.edge k) (getV yQ k))).length = D.nE := by simp [mkV, hnE]
    simp only [supgrad]
    rw [getV_append_eq' _ _ _ hlen, toInp_C_sum, Rat.cast_sub, Rat.cast_sum, ← T_L1]
    congr 1
    apply Finset.sum_congr rfl; intro i _
    simp only [Comm.dem, Comm.src, Comm.snk, Rat.cast_mul]
    rw [← hl i, List.map_map, Rat.cast_list_sum, List.map_map]
    congr 1
    rw [← list_sum_count]
    congr 1
    apply List.map_congr_left; intro e _
    simp only [Function.comp_apply]; exact hgR e
  have e1 : ∑ i, dem i * ∑ e, cnt i e * (y' e + μ' * ext e) = T dem cnt y' + μ' * T dem cnt ext := by
    rw [← T_lin]; exact T_L1 _ _ _
  have e3 : ∑ e : Fin D.nE, ((getV (supgrad I yQ μQ) e : ℚ) : ℝ) * (y' e - (getV yQ e : ℝ)) =
      T dem cnt y' - T dem cnt yR - ∑ e, cinv D.toPANetwork e (yR e) * (y' e - yR e) := by
    simp only [hs_e, sub_mul, Finset.sum_sub_distrib]
    rw [← T_sub]
    congr 1
    exact T_L2 dem cnt (fun e => y' e - yR e)
  have e5 : ∑ e, conj D.toPANetwork e (yR e) + ∑ e, cinv D.toPANetwork e (yR e) * (y' e - yR e) ≤
      ∑ e, conj D.toPANetwork e (y' e) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun e _ => hcR e
  have e6 : ∑ i, dem i * Dm D.toPANetwork (fun e => y' e + μ' * D.toPANetwork.ext e) i ≤
      ∑ i, dem i * ∑ e, cnt i e * (y' e + μ' * ext e) :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hDm i) (hdem i)
  have hRy : hR D.toPANetwork B y' μ' = ∑ i, dem i * Dm D.toPANetwork
      (fun e => y' e + μ' * D.toPANetwork.ext e) i - μ' * B - ∑ e, conj D.toPANetwork e (y' e) := rfl
  rw [hRy, e3, hs_mu, e2]
  nlinarith
end Dual
section Orc
open CarbonPricingTraffic Matrix
theorem oracle_none_cases (I : Inp) (z : List ℚ) (h : oracle I z = none) :
    (∀ k < I.nE, 0 ≤ getV z k) ∧ (∀ k < I.nE, getV z k ≤ cY I) ∧ 0 ≤ getV z I.nE ∧
      getV z I.nE ≤ cM I ∧ cTlow I ≤ getV z (I.nE + 1) ∧
      getV z (I.nE + 1) ≤ dualVal I (z.take I.nE) (getV z I.nE) := by
  unfold oracle at h
  split at h
  · simp at h
  · rename_i h1
    split at h
    · simp at h
    · rename_i h2
      rw [List.find?_eq_none] at h1 h2
      split_ifs at h with c1 c2 c3 c4
      refine ⟨fun k hk => ?_, fun k hk => ?_, not_lt.1 c1, not_lt.1 c2, not_lt.1 c3, not_lt.1 c4⟩
      · have := h1 k (List.mem_range.2 hk); simp at this; exact this
      · have := h2 k (List.mem_range.2 hk); simp at this; exact this
theorem oracle_some_cases (I : Inp) (z d : List ℚ) (h : oracle I z = some d) :
    (∃ k < I.nE, getV z k < 0 ∧ d = unitVec I.dim k (-1)) ∨
    (∃ k < I.nE, cY I < getV z k ∧ d = unitVec I.dim k 1) ∨
    (getV z I.nE < 0 ∧ d = unitVec I.dim I.nE (-1)) ∨
    (cM I < getV z I.nE ∧ d = unitVec I.dim I.nE 1) ∨
    (getV z (I.nE + 1) < cTlow I ∧ d = unitVec I.dim (I.nE + 1) (-1)) ∨
    ((∀ k < I.nE, 0 ≤ getV z k) ∧ 0 ≤ getV z I.nE ∧
      dualVal I (z.take I.nE) (getV z I.nE) < getV z (I.nE + 1) ∧
      d = (supgrad I (z.take I.nE) (getV z I.nE)).map (fun v => -v) ++ [1]) := by
  unfold oracle at h
  split at h
  · rename_i k h1
    have hk := List.mem_range.1 (List.mem_of_find?_eq_some h1)
    have hp := List.find?_some h1
    simp only [decide_eq_true_eq] at hp
    simp only [Option.some.injEq] at h
    exact Or.inl ⟨k, hk, hp, h.symm⟩
  · rename_i h1
    split at h
    · rename_i k h2
      have hk := List.mem_range.1 (List.mem_of_find?_eq_some h2)
      have hp := List.find?_some h2
      simp only [decide_eq_true_eq] at hp
      simp only [Option.some.injEq] at h
      exact Or.inr (Or.inl ⟨k, hk, hp, h.symm⟩)
    · rename_i h2
      rw [List.find?_eq_none] at h1
      split_ifs at h with c1 c2 c3 c4
      · simp only [Option.some.injEq] at h; exact Or.inr (Or.inr (Or.inl ⟨c1, h.symm⟩))
      · simp only [Option.some.injEq] at h; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨c2, h.symm⟩)))
      · simp only [Option.some.injEq] at h
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c3, h.symm⟩))))
      · simp only [Option.some.injEq] at h
        refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨fun k hk => ?_, not_lt.1 c1, c4, h.symm⟩))))
        have := h1 k (List.mem_range.2 hk); simp at this; exact this
theorem getV_take (z : List ℚ) (n i : ℕ) (hi : i < n) : getV (z.take n) i = getV z i := by
  simp [getV, List.getD_eq_getElem?_getD, hi]
theorem getV_neg (L : List ℚ) (i : ℕ) : getV (L.map (fun v => -v)) i = -getV L i := by
  unfold getV; rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases L[i]? <;> simp
theorem unitVec_length (n i : ℕ) (s : ℚ) : (unitVec n i s).length = n := by simp [unitVec, mkV]
theorem dot_unit (n i : ℕ) (hi : i < n) (s : ℚ) (v : Fin n → ℝ) :
    toVec n (unitVec n i s) ⬝ᵥ v = s * v ⟨i, hi⟩ := by
  have : ∀ j : Fin n, toVec n (unitVec n i s) j = if j = ⟨i, hi⟩ then (s : ℝ) else 0 := by
    intro j
    simp only [toVec, unitVec]
    rw [getV_mkV _ _ _ j.2]
    by_cases hj : j = ⟨i, hi⟩
    · subst hj; simp
    · have : (j : ℕ) ≠ i := fun h => hj (Fin.ext h)
      simp [this, hj]
  simp only [dotProduct, this, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
theorem norm_unit (n i : ℕ) (hi : i < n) (s : ℚ) (hs : s = 1 ∨ s = -1) :
    1 ≤ EllipsoidGLS.Rounded.euclNorm (toVec n (unitVec n i s)) := by
  unfold EllipsoidGLS.Rounded.euclNorm
  rw [dot_unit n i hi]
  have : toVec n (unitVec n i s) ⟨i, hi⟩ = s := by
    simp only [toVec, unitVec]; rw [getV_mkV _ _ _ hi]; simp
  rw [this]
  rcases hs with rfl | rfl <;> norm_num
theorem sum_fin_add_two {n : ℕ} (f : Fin (n + 2) → ℝ) :
    ∑ i, f i = ∑ e : Fin n, f (Fin.castAdd 2 e) + f ⟨n, by omega⟩ + f ⟨n + 1, by omega⟩ := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  rfl
theorem supgrad_length (I : Inp) (y : List ℚ) (μ : ℚ) : (supgrad I y μ).length = I.nE + 1 := by
  simp [supgrad, mkV]
theorem toInp_dim (D : RatNetwork) (B : ℚ) : (toInp D B).dim = D.nE + 2 := by
  unfold Inp.dim; rw [toInp_nE]
end Orc
end CPT2.ORACLE
namespace CPT2
open CarbonPricingTraffic Matrix CPT2.ORACLE
theorem oracle_none (D : RatNetwork) (B : ℚ) (hD : D.toPANetwork.WellFormed) (hB : 0 ≤ B)
    (z : List ℚ) (hz : z.length = D.nE + 2) (h : oracle (toInp D B) z = none) :
    toVec (D.nE + 2) z ∈ KD D B := by
  have hc := oracle_none_cases (toInp D B) z h
  rw [toInp_nE] at hc
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hc
  have hy : ∀ e : Fin D.nE, 0 ≤ getV (z.take D.nE) e := fun e => by
    rw [getV_take _ _ _ e.2]; exact h1 e e.2
  obtain ⟨hv, -⟩ := dual_facts D B hD (z.take D.nE) (getV z D.nE) hy h3
  have hfun : (fun e : Fin D.nE => ((getV (z.take D.nE) e : ℚ) : ℝ)) =
      fun e => toVec (D.nE + 2) z (yI D.toPANetwork e) := by
    funext e; simp only [toVec, yI]; rw [getV_take _ _ _ e.2]; rfl
  simp only [KD, Kset]
  refine ⟨fun e => ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · simp only [toVec, yI, Fin.val_castAdd]; exact_mod_cast h1 e e.2
  · simp only [toVec, yI, Fin.val_castAdd]; exact_mod_cast h2 e e.2
  · simp only [toVec, muI]; exact_mod_cast h3
  · simp only [toVec, muI]; exact_mod_cast h4
  · simp only [toVec, tI]; exact_mod_cast h5
  · erw [← hfun]
    show ((getV z (D.nE + 1) : ℚ) : ℝ) ≤ _
    erw [← hv]
    exact_mod_cast h6
theorem oracle_some (D : RatNetwork) (B : ℚ) (hD : D.toPANetwork.WellFormed) (hB : 0 ≤ B)
    (z d : List ℚ) (hz : z.length = D.nE + 2) (h : oracle (toInp D B) z = some d) :
    d.length = D.nE + 2 ∧ 1 ≤ EllipsoidGLS.Rounded.euclNorm (toVec (D.nE + 2) d) ∧
      ∀ y ∈ KD D B, toVec (D.nE + 2) d ⬝ᵥ y ≤ toVec (D.nE + 2) d ⬝ᵥ toVec (D.nE + 2) z := by
  show _ ∧ _ ∧ ∀ y : Fin (D.nE + 2) → ℝ, y ∈ KD D B → _
  have hc := oracle_some_cases (toInp D B) z d h
  rw [toInp_nE, toInp_dim] at hc
  rcases hc with ⟨k, hk, hzk, rfl⟩ | ⟨k, hk, hzk, rfl⟩ | ⟨hzk, rfl⟩ | ⟨hzk, rfl⟩ | ⟨hzk, rfl⟩ |
      ⟨h1, h3, h6, rfl⟩
  · refine ⟨unitVec_length _ _ _, norm_unit _ _ (by omega) _ (Or.inr rfl), fun y hy => ?_⟩
    simp only [KD, Kset] at hy
    have hb := (hy.1 ⟨k, hk⟩).1
    rw [dot_unit _ _ (by omega), dot_unit _ _ (by omega)]
    have : toVec (D.nE + 2) z ⟨k, by omega⟩ = getV z k := rfl
    rw [this]
    have hb' : 0 ≤ y ⟨k, by omega⟩ := hb
    have : ((getV z k : ℚ) : ℝ) < 0 := by exact_mod_cast hzk
    push_cast; linarith
  · refine ⟨unitVec_length _ _ _, norm_unit _ _ (by omega) _ (Or.inl rfl), fun y hy => ?_⟩
    simp only [KD, Kset] at hy
    have hb := (hy.1 ⟨k, hk⟩).2
    rw [dot_unit _ _ (by omega), dot_unit _ _ (by omega)]
    have : toVec (D.nE + 2) z ⟨k, by omega⟩ = getV z k := rfl
    rw [this]
    have hb' : y ⟨k, by omega⟩ ≤ (cY (toInp D B) : ℝ) := hb
    have : ((cY (toInp D B) : ℚ) : ℝ) < getV z k := by exact_mod_cast hzk
    push_cast; linarith
  · refine ⟨unitVec_length _ _ _, norm_unit _ _ (by omega) _ (Or.inr rfl), fun y hy => ?_⟩
    simp only [KD, Kset] at hy
    have hb' : 0 ≤ y ⟨D.nE, by omega⟩ := hy.2.1
    rw [dot_unit _ _ (by omega), dot_unit _ _ (by omega)]
    have : toVec (D.nE + 2) z ⟨D.nE, by omega⟩ = getV z D.nE := rfl
    rw [this]
    have : ((getV z D.nE : ℚ) : ℝ) < 0 := by exact_mod_cast hzk
    push_cast; linarith
  · refine ⟨unitVec_length _ _ _, norm_unit _ _ (by omega) _ (Or.inl rfl), fun y hy => ?_⟩
    simp only [KD, Kset] at hy
    have hb' : y ⟨D.nE, by omega⟩ ≤ (cM (toInp D B) : ℝ) := hy.2.2.1
    rw [dot_unit _ _ (by omega), dot_unit _ _ (by omega)]
    have : toVec (D.nE + 2) z ⟨D.nE, by omega⟩ = getV z D.nE := rfl
    rw [this]
    have : ((cM (toInp D B) : ℚ) : ℝ) < getV z D.nE := by exact_mod_cast hzk
    push_cast; linarith
  · refine ⟨unitVec_length _ _ _, norm_unit _ _ (by omega) _ (Or.inr rfl), fun y hy => ?_⟩
    simp only [KD, Kset] at hy
    have hb' : (cTlow (toInp D B) : ℝ) ≤ y ⟨D.nE + 1, by omega⟩ := hy.2.2.2.1
    rw [dot_unit _ _ (by omega), dot_unit _ _ (by omega)]
    have : toVec (D.nE + 2) z ⟨D.nE + 1, by omega⟩ = getV z (D.nE + 1) := rfl
    rw [this]
    have : ((getV z (D.nE + 1) : ℚ) : ℝ) < cTlow (toInp D B) := by exact_mod_cast hzk
    push_cast; linarith
  ·
    set s := supgrad (toInp D B) (z.take D.nE) (getV z D.nE) with hs
    have hsl : s.length = D.nE + 1 := by rw [hs, supgrad_length, toInp_nE]
    have hml : (s.map (fun v => -v)).length = D.nE + 1 := by rw [List.length_map, hsl]
    have hd_e : ∀ e : Fin D.nE, toVec (D.nE + 2) (s.map (fun v => -v) ++ [1]) (Fin.castAdd 2 e) =
        -((getV s e : ℚ) : ℝ) := by
      intro e
      simp only [toVec, Fin.val_castAdd]
      rw [getV_append_lt _ _ _ (by rw [hml]; omega), getV_neg]; push_cast; rfl
    have hd_mu : toVec (D.nE + 2) (s.map (fun v => -v) ++ [1]) ⟨D.nE, by omega⟩ =
        -((getV s D.nE : ℚ) : ℝ) := by
      simp only [toVec]
      rw [getV_append_lt _ _ _ (by rw [hml]; omega), getV_neg]; push_cast; rfl
    have hd_t : toVec (D.nE + 2) (s.map (fun v => -v) ++ [1]) ⟨D.nE + 1, by omega⟩ = 1 := by
      simp only [toVec]
      rw [getV_append_eq' _ _ _ hml]; simp
    have hdot : ∀ v : Fin (D.nE + 2) → ℝ, toVec (D.nE + 2) (s.map (fun v => -v) ++ [1]) ⬝ᵥ v =
        -∑ e : Fin D.nE, ((getV s e : ℚ) : ℝ) * v (Fin.castAdd 2 e) -
          ((getV s D.nE : ℚ) : ℝ) * v ⟨D.nE, by omega⟩ + v ⟨D.nE + 1, by omega⟩ := by
      intro v
      unfold dotProduct
      rw [sum_fin_add_two, hd_mu, hd_t]
      simp only [hd_e, neg_mul, Finset.sum_neg_distrib, one_mul]
      ring
    refine ⟨by rw [List.length_append, hml]; rfl, ?_, fun y hy => ?_⟩
    · unfold EllipsoidGLS.Rounded.euclNorm
      have hge : 1 ≤ toVec (D.nE + 2) (s.map (fun v => -v) ++ [1]) ⬝ᵥ
          toVec (D.nE + 2) (s.map (fun v => -v) ++ [1]) := by
        unfold dotProduct
        rw [sum_fin_add_two, hd_t]
        have h1 : 0 ≤ ∑ e : Fin D.nE, toVec (D.nE + 2) (s.map (fun v => -v) ++ [1]) (Fin.castAdd 2 e) *
            toVec (D.nE + 2) (s.map (fun v => -v) ++ [1]) (Fin.castAdd 2 e) :=
          Finset.sum_nonneg (fun e _ => mul_self_nonneg _)
        have h2 := mul_self_nonneg (toVec (D.nE + 2) (s.map (fun v => -v) ++ [1]) ⟨D.nE, by omega⟩)
        linarith
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hge
    · simp only [KD, Kset] at hy
      obtain ⟨hyb, hmu0, -, -, hyt⟩ := hy
      have hyQ : ∀ e : Fin D.nE, 0 ≤ getV (z.take D.nE) e := fun e => by
        rw [getV_take _ _ _ e.2]; exact h1 e e.2
      obtain ⟨hv, hsup⟩ := dual_facts D B hD (z.take D.nE) (getV z D.nE) hyQ h3
      have := hsup (fun e => y (yI D.toPANetwork e)) (y (muI D.toPANetwork))
        (fun e => (hyb e).1) hmu0
      rw [hdot, hdot]
      have hz6 : ((dualVal (toInp D B) (z.take D.nE) (getV z D.nE) : ℚ) : ℝ) <
          getV z (D.nE + 1) := by exact_mod_cast h6
      have hsum : ∑ e : Fin D.nE, ((getV s e : ℚ) : ℝ) *
            (y (yI D.toPANetwork e) - ((getV (z.take D.nE) e : ℚ) : ℝ)) =
          ∑ e : Fin D.nE, ((getV s e : ℚ) : ℝ) * y (Fin.castAdd 2 e) -
            ∑ e : Fin D.nE, ((getV s e : ℚ) : ℝ) * toVec (D.nE + 2) z (Fin.castAdd 2 e) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun e _ => ?_)
        rw [getV_take _ _ _ e.2, mul_sub]; rfl
      rw [hsum] at this
      have ht : y (tI D.toPANetwork) = y ⟨D.nE + 1, by omega⟩ := rfl
      have hm : y (muI D.toPANetwork) = y ⟨D.nE, by omega⟩ := rfl
      have hzm : toVec (D.nE + 2) z ⟨D.nE, by omega⟩ = getV z D.nE := rfl
      have hzt : toVec (D.nE + 2) z ⟨D.nE + 1, by omega⟩ = getV z (D.nE + 1) := rfl
      rw [hm] at this
      rw [ht] at hyt
      rw [hzm, hzt]
      have : y ⟨D.nE + 1, by omega⟩ ≤ _ := le_trans hyt this
      linarith
end CPT2
end

section
namespace CPT2.ELL
open CPT2 Matrix
theorem sqrt_rec (n : ℕ) : Nat.sqrt n =
    if (2 * Nat.sqrt (n / 4) + 1) ^ 2 ≤ n then 2 * Nat.sqrt (n / 4) + 1 else 2 * Nat.sqrt (n / 4) := by
  set r := Nat.sqrt (n / 4)
  have h1 : r * r ≤ n / 4 := Nat.sqrt_le _
  have h2 : n / 4 < (r + 1) * (r + 1) := Nat.lt_succ_sqrt _
  have h1' : 4 * (r * r) ≤ n := by omega
  have h2' : n < 4 * ((r + 1) * (r + 1)) := by omega
  split_ifs with h
  · symm; rw [Nat.eq_sqrt]; constructor
    · nlinarith
    · nlinarith
  · symm; rw [Nat.eq_sqrt]; constructor
    · nlinarith
    · push Not at h; nlinarith
theorem sqrtStep_eq (n m : ℕ) : sqrtStep n (Nat.sqrt (n / 4 ^ (m + 1))) m = Nat.sqrt (n / 4 ^ m) := by
  have e1 : n / 4 ^ (m + 1) = n / 4 ^ m / 4 := by rw [pow_succ, Nat.div_div_eq_div_mul]
  have e2 : 2 ^ (2 * m) = 4 ^ m := by rw [pow_mul]; norm_num
  rw [sqrt_rec (n / 4 ^ m), sqrtStep, e1, e2]
theorem sqrtR_fold (n : ℕ) : ∀ M, (List.range M).reverse.foldl (fun t m => sqrtStep n t m)
    (Nat.sqrt (n / 4 ^ M)) = Nat.sqrt n := by
  intro M
  induction M with
  | zero => simp
  | succ M ih =>
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.foldl_cons, sqrtStep_eq, ih]
theorem sqrtR_size (n : ℕ) : sqrtR n n.size = Nat.sqrt n := by
  have h : n < 4 ^ n.size := calc n < 2 ^ n.size := Nat.lt_size_self n
    _ ≤ 4 ^ n.size := Nat.pow_le_pow_left (by norm_num) _
  have h0 : n / 4 ^ n.size = 0 := Nat.div_eq_of_lt h
  have := sqrtR_fold n n.size
  rw [h0, Nat.sqrt_zero] at this
  exact this
theorem dyRound_le (p : ℕ) (x : ℚ) : dyRound p x ≤ x := by
  unfold dyRound
  rw [div_le_iff₀ (by positivity)]
  exact Int.floor_le _
theorem lt_dyRound (p : ℕ) (x : ℚ) : x - 1 / 2 ^ p < dyRound p x := by
  unfold dyRound
  rw [lt_div_iff₀ (by positivity)]
  have := Int.lt_floor_add_one (x * 2 ^ p)
  have e : (x - 1 / 2 ^ p) * 2 ^ p = x * 2 ^ p - 1 := by field_simp
  rw [e]; linarith
theorem abs_dyRound_sub (p : ℕ) (x : ℚ) : |((dyRound p x : ℚ) : ℝ) - (x : ℝ)| < 1 / 2 ^ p := by
  have h1 := dyRound_le p x
  have h2 := lt_dyRound p x
  rw [abs_lt]
  constructor
  · have : ((x - 1 / 2 ^ p : ℚ) : ℝ) < (dyRound p x : ℝ) := by exact_mod_cast h2
    push_cast at this; linarith
  · have : ((dyRound p x : ℚ) : ℝ) ≤ (x : ℝ) := by exact_mod_cast h1
    have : (0 : ℝ) < 1 / 2 ^ p := by positivity
    linarith
theorem sqrtFloor_spec (P : ℕ) (v : ℚ) (hv : 0 ≤ v) :
    ((sqrtFloor P v : ℚ) : ℝ) ≤ Real.sqrt v ∧ Real.sqrt v - 1 / 2 ^ P < ((sqrtFloor P v : ℚ) : ℝ) := by
  unfold sqrtFloor
  rw [sqrtR_size]
  set t : ℕ := (⌊v * 4 ^ P⌋).toNat with ht
  set s := Nat.sqrt t
  have hfl : 0 ≤ ⌊v * 4 ^ P⌋ := Int.floor_nonneg.mpr (by positivity)
  have htz : ((t : ℤ)) = ⌊v * 4 ^ P⌋ := Int.toNat_of_nonneg hfl
  have ht1 : (t : ℝ) ≤ (v : ℝ) * 4 ^ P := by
    have : ((⌊v * 4 ^ P⌋ : ℤ) : ℚ) ≤ v * 4 ^ P := Int.floor_le _
    have : ((t : ℤ) : ℚ) ≤ v * 4 ^ P := by rw [htz]; exact this
    exact_mod_cast this
  have ht2 : (v : ℝ) * 4 ^ P < (t : ℝ) + 1 := by
    have : v * 4 ^ P < ((⌊v * 4 ^ P⌋ : ℤ) : ℚ) + 1 := Int.lt_floor_add_one _
    have : v * 4 ^ P < ((t : ℤ) : ℚ) + 1 := by rw [htz]; exact this
    exact_mod_cast this
  have hs1 : s * s ≤ t := Nat.sqrt_le t
  have hs2 : t < (s + 1) * (s + 1) := Nat.lt_succ_sqrt t
  have hs1R : (s : ℝ) * s ≤ t := by exact_mod_cast hs1
  have hs2R : (t : ℝ) + 1 ≤ ((s : ℝ) + 1) * ((s : ℝ) + 1) := by exact_mod_cast hs2
  have h2P : (0 : ℝ) < 2 ^ P := by positivity
  have h4 : (4 : ℝ) ^ P = 2 ^ P * 2 ^ P := by rw [← mul_pow]; norm_num
  have hvR : (0 : ℝ) ≤ v := by exact_mod_cast hv
  have hsq : Real.sqrt ((v : ℝ) * 4 ^ P) = Real.sqrt v * 2 ^ P := by
    rw [h4, ← mul_assoc, Real.sqrt_mul' _ (by positivity), Real.sqrt_mul' _ h2P.le, mul_assoc,
      Real.mul_self_sqrt h2P.le]
  push_cast
  constructor
  · rw [div_le_iff₀ h2P, ← hsq]
    apply Real.le_sqrt_of_sq_le
    nlinarith
  · have hlt : Real.sqrt ((v : ℝ) * 4 ^ P) < (s : ℝ) + 1 := by
      rw [Real.sqrt_lt' (by positivity)]
      nlinarith
    rw [hsq] at hlt
    rw [lt_div_iff₀ h2P]
    have : (Real.sqrt v - 1 / 2 ^ P) * 2 ^ P = Real.sqrt v * 2 ^ P - 1 := by field_simp
    rw [this]; linarith
lemma getE_mk (N : ℕ) (g : ℕ → ℕ → ℚ) (i j : ℕ) (hi : i < N) (hj : j < N) :
    getE (mk N g) i j = g i j := by
  simp [getE, mk, hi, hj]
lemma getV_mkV (N : ℕ) (g : ℕ → ℚ) (i : ℕ) (hi : i < N) : getV (mkV N g) i = g i := by
  simp [getV, mkV, hi]
lemma sum_range_eq (n : ℕ) (f : ℕ → ℚ) : ((List.range n).map f).sum = ∑ i : Fin n, f i := by
  rw [Fin.sum_univ_eq_sum_range (fun i => f i)]
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, Finset.sum_range_succ]; simp [ih]
noncomputable def matOf (n : ℕ) (A : List (List ℚ)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ((getE A i j : ℚ) : ℝ)
lemma mulV_cast (n : ℕ) (A : List (List ℚ)) (a : List ℚ) (i : Fin n) :
    ((getV (mulV n A a) i : ℚ) : ℝ) = (matOf n A *ᵥ toVec n a) i := by
  rw [mulV, getV_mkV _ _ _ i.2, sum_range_eq]
  simp [mulVec, dotProduct, matOf, toVec]
lemma quadV_cast (n : ℕ) (A : List (List ℚ)) (a : List ℚ) :
    ((quadV n A a : ℚ) : ℝ) = toVec n a ⬝ᵥ (matOf n A *ᵥ toVec n a) := by
  rw [quadV, sum_range_eq]
  push_cast
  simp only [dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mulV_cast]; rfl
def Fx (n p : ℕ) (x : List ℚ) (A : List (List ℚ)) (a : List ℚ) (i : ℕ) : ℚ :=
  dyRound (p + 1)
      (getV x i + (if 0 ≤ getV (mulV n A a) i then 1 else -1) *
        sqrtFloor (p + 2) (getV (mulV n A a) i ^ 2 / quadV n A a) / ((n : ℚ) + 1))
def GA (n p : ℕ) (A : List (List ℚ)) (a : List ℚ) (i j : ℕ) : ℚ :=
  dyRound (p + 1)
      ((2 * (n : ℚ) ^ 2 + 3) / (2 * (n : ℚ) ^ 2) *
        (getE A i j - 2 / ((n : ℚ) + 1) *
          (getV (mulV n A a) i * getV (mulV n A a) j) / quadV n A a))
lemma ellStep_eq (n p W : ℕ) (x : List ℚ) (A : List (List ℚ)) (a : List ℚ) :
    ellStep n p W x A a =
      (mkV n (fun i => clampQ W (Fx n p x A a i)), mk n (fun i j => clampQ W (GA n p A a i j))) :=
  rfl
def stepM (n p : ℕ) (x : List ℚ) (A : List (List ℚ)) (a : List ℚ) : List ℚ × List (List ℚ) :=
  if 0 ≤ quadV n A a then (mkV n (Fx n p x A a), mk n (GA n p A a))
  else (mkV n (fun i => dyRound (p + 1) (getV x i)),
    mk n (fun i j => dyRound (p + 1) ((2 * (n : ℚ) ^ 2 + 3) / (2 * (n : ℚ) ^ 2) * getE A i j)))
lemma sgn_sqrt_err (P : ℕ) (m q : ℚ) (hq : 0 ≤ q) :
    |(((if 0 ≤ m then 1 else -1) * sqrtFloor P (m ^ 2 / q) : ℚ) : ℝ) -
        (Real.sqrt q)⁻¹ * (m : ℝ)| < 1 / 2 ^ P := by
  rcases hq.eq_or_lt with h0 | hpos
  · subst h0
    simp [sqrtFloor, sqrtR]
  · have hv : 0 ≤ m ^ 2 / q := by positivity
    obtain ⟨h1, h2⟩ := sqrtFloor_spec P (m ^ 2 / q) hv
    have hqR : (0 : ℝ) < q := by exact_mod_cast hpos
    have hsv : Real.sqrt ((m ^ 2 / q : ℚ) : ℝ) = |(m : ℝ)| * (Real.sqrt q)⁻¹ := by
      push_cast
      rw [Real.sqrt_div' _ hqR.le, Real.sqrt_sq_eq_abs, div_eq_mul_inv]
    rw [hsv] at h1 h2
    have hsq : 0 < Real.sqrt q := Real.sqrt_pos.mpr hqR
    have hi : 0 < (Real.sqrt q)⁻¹ := inv_pos.mpr hsq
    split_ifs with hm
    · have : |(m : ℝ)| = m := abs_of_nonneg (by exact_mod_cast hm)
      rw [this] at h1 h2
      push_cast
      rw [abs_lt]; constructor <;> nlinarith
    · have : |(m : ℝ)| = -m := abs_of_neg (by push Not at hm; exact_mod_cast hm)
      rw [this] at h1 h2
      push_cast
      rw [abs_lt]; constructor <;> nlinarith
open EllipsoidGLS.Rounded in
theorem step_round (n p : ℕ) (x : List ℚ) (A : List (List ℚ)) (a : List ℚ)
    (hS : ∀ i j : Fin n, getE A i j = getE A j i) :
    (∀ i : Fin n, |toVec n (stepM n p x A a).1 i - xstar (toVec n x) (matOf n A) (toVec n a) i| ≤
        (2 : ℝ) ^ (-(p : ℤ))) ∧
    (∀ i j : Fin n, |matOf n (stepM n p x A a).2 i j - Astar (matOf n A) (toVec n a) i j| ≤
        (2 : ℝ) ^ (-(p : ℤ))) ∧
    (∀ i j : Fin n, getE (stepM n p x A a).2 i j = getE (stepM n p x A a).2 j i) := by
  have hp : (2 : ℝ) ^ (-(p : ℤ)) = 1 / 2 ^ p := by rw [_root_.zpow_neg, zpow_natCast, one_div]
  have hp1 : (1 : ℝ) / 2 ^ (p + 1) = 1 / 2 ^ p / 2 := by rw [pow_succ]; field_simp
  have hp2 : (1 : ℝ) / 2 ^ (p + 2) = 1 / 2 ^ p / 4 := by
    rw [pow_add]; norm_num; field_simp
  have hpp : (0 : ℝ) < 1 / 2 ^ p := by positivity
  have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by have : (0:ℝ) ≤ n := Nat.cast_nonneg n; linarith
  set q := quadV n A a with hqdef
  have hq := quadV_cast n A a
  rw [← hqdef] at hq
  unfold stepM
  split_ifs with hq0
  · refine ⟨fun i => ?_, fun i j => ?_, fun i j => ?_⟩
    · simp only [toVec]
      rw [getV_mkV _ _ _ i.2, Fx]
      set m := getV (mulV n A a) i with hm
      have hmc : (m : ℝ) = (matOf n A *ᵥ toVec n a) i := mulV_cast n A a i
      have he := sgn_sqrt_err (p + 2) m q hq0
      have hd := abs_dyRound_sub (p + 1)
        (getV x ↑i + (if 0 ≤ m then 1 else -1) * sqrtFloor (p + 2) (m ^ 2 / q) / (↑n + 1))
      rw [hp]
      simp only [xstar, bvec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [← hmc, ← hq]
      have key : |(((if 0 ≤ m then 1 else -1) * sqrtFloor (p + 2) (m ^ 2 / q) : ℚ) : ℝ) / ((n : ℝ) + 1)
          - 1 / ((n : ℝ) + 1) * ((Real.sqrt q)⁻¹ * (m : ℝ))| < 1 / 2 ^ (p + 2) := by
        rw [show (((if 0 ≤ m then 1 else -1) * sqrtFloor (p + 2) (m ^ 2 / q) : ℚ) : ℝ) / ((n : ℝ) + 1)
          - 1 / ((n : ℝ) + 1) * ((Real.sqrt q)⁻¹ * (m : ℝ)) =
          ((((if 0 ≤ m then 1 else -1) * sqrtFloor (p + 2) (m ^ 2 / q) : ℚ) : ℝ) -
            (Real.sqrt q)⁻¹ * (m : ℝ)) / ((n : ℝ) + 1) by ring]
        have hpos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
        rw [abs_div, abs_of_pos hpos, div_lt_iff₀ hpos]
        have : 0 ≤ (1:ℝ) / 2 ^ (p + 2) := by positivity
        nlinarith [abs_nonneg ((((if 0 ≤ m then 1 else -1) * sqrtFloor (p + 2) (m ^ 2 / q) : ℚ) : ℝ) -
            (Real.sqrt q)⁻¹ * (m : ℝ))]
      rw [hp1] at hd; rw [hp2] at key
      have e : ((getV x ↑i + (if 0 ≤ m then 1 else -1) * sqrtFloor (p + 2) (m ^ 2 / q) / (↑n + 1) : ℚ) : ℝ)
          = (getV x i : ℝ) + (((if 0 ≤ m then 1 else -1) * sqrtFloor (p + 2) (m ^ 2 / q) : ℚ) : ℝ) /
            ((n : ℝ) + 1) := by push_cast; ring
      rw [e] at hd
      rw [← hqdef, show toVec n x i = ((getV x i : ℚ) : ℝ) from rfl]
      rw [abs_le]; rw [abs_lt] at hd key; constructor <;> linarith
    · rw [show matOf n (mk n (GA n p A a)) i j = ((getE (mk n (GA n p A a)) i j : ℚ) : ℝ) from rfl]
      rw [getE_mk _ _ _ _ i.2 j.2, GA, ← hqdef]
      have hd := abs_dyRound_sub (p + 1) ((2 * (n : ℚ) ^ 2 + 3) / (2 * (n : ℚ) ^ 2) *
        (getE A i j - 2 / ((n : ℚ) + 1) *
          (getV (mulV n A a) i * getV (mulV n A a) j) / q))
      have e : (((2 * (n : ℚ) ^ 2 + 3) / (2 * (n : ℚ) ^ 2) *
          (getE A i j - 2 / ((n : ℚ) + 1) * (getV (mulV n A a) i * getV (mulV n A a) j) / q) : ℚ) : ℝ)
          = Astar (matOf n A) (toVec n a) i j := by
        simp only [Astar, bvec, Matrix.smul_apply, Matrix.sub_apply, vecMulVec_apply,
          Pi.smul_apply, smul_eq_mul]
        rw [← mulV_cast, ← mulV_cast, ← hq, show matOf n A i j = ((getE A i j : ℚ) : ℝ) from rfl]
        have hqR : (0 : ℝ) ≤ q := by exact_mod_cast hq0
        have hs : (Real.sqrt q)⁻¹ * (Real.sqrt q)⁻¹ = (q : ℝ)⁻¹ := by
          rw [← mul_inv, Real.mul_self_sqrt hqR]
        push_cast
        rw [div_eq_mul_inv _ (q : ℝ)]
        linear_combination (2 * (n : ℝ) ^ 2 + 3) / (2 * (n : ℝ) ^ 2) * (2 / ((n : ℝ) + 1)) *
          ((getV (mulV n A a) i : ℝ) * (getV (mulV n A a) j : ℝ)) * hs
      rw [e] at hd
      rw [hp]; rw [hp1] at hd
      rw [abs_lt] at hd; rw [abs_le]; constructor <;> linarith
    · rw [getE_mk _ _ _ _ i.2 j.2, getE_mk _ _ _ _ j.2 i.2, GA, GA, hS i j]
      congr 2; ring
  · push Not at hq0
    have hqR : (q : ℝ) < 0 := by exact_mod_cast hq0
    have hsq : Real.sqrt (q : ℝ) = 0 := Real.sqrt_eq_zero'.mpr hqR.le
    refine ⟨fun i => ?_, fun i j => ?_, fun i j => ?_⟩
    · simp only [toVec]
      rw [getV_mkV _ _ _ i.2]
      simp only [xstar, bvec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [← hq, hsq]
      have hd := abs_dyRound_sub (p + 1) (getV x i)
      rw [hp, hp1] at *
      simp only [_root_.inv_zero, zero_mul, mul_zero, add_zero]
      rw [show toVec n x i = ((getV x i : ℚ) : ℝ) from rfl]
      rw [abs_lt] at hd; rw [abs_le]; constructor <;> linarith
    · rw [show matOf n (mk n (fun i j => dyRound (p + 1) ((2 * (n : ℚ) ^ 2 + 3) / (2 * (n : ℚ) ^ 2) *
          getE A i j))) i j = ((getE (mk n (fun i j => dyRound (p + 1) ((2 * (n : ℚ) ^ 2 + 3) /
          (2 * (n : ℚ) ^ 2) * getE A i j))) i j : ℚ) : ℝ) from rfl]
      rw [getE_mk _ _ _ _ i.2 j.2]
      simp only [Astar, bvec, Matrix.smul_apply, Matrix.sub_apply, vecMulVec_apply,
          Pi.smul_apply, smul_eq_mul]
      rw [← hq, hsq, show matOf n A i j = ((getE A i j : ℚ) : ℝ) from rfl]
      have hd := abs_dyRound_sub (p + 1) ((2 * (n : ℚ) ^ 2 + 3) / (2 * (n : ℚ) ^ 2) * getE A i j)
      rw [hp]; rw [hp1] at hd
      simp only [_root_.inv_zero, zero_mul, mul_zero, sub_zero]
      push_cast at hd
      rw [abs_lt] at hd; rw [abs_le]; constructor <;> linarith
    · rw [getE_mk _ _ _ _ i.2 j.2, getE_mk _ _ _ _ j.2 i.2, hS i j]
def A0 (n R : ℕ) : List (List ℚ) := mk n (fun i j => if i = j then (R : ℚ) ^ 2 else 0)
def iterM (n p : ℕ) (orc : List ℚ → Option (List ℚ)) (s : List ℚ × List (List ℚ)) :
    List ℚ × List (List ℚ) :=
  stepM n p s.1 s.2 (cutOf n (orc s.1))
def uM (n p R : ℕ) (a0 : List ℚ) (orc : List ℚ → Option (List ℚ)) (k : ℕ) : List ℚ × List (List ℚ) :=
  (iterM n p orc)^[k] (a0, A0 n R)
lemma uM_succ (n p R : ℕ) (a0 : List ℚ) (orc : List ℚ → Option (List ℚ)) (k : ℕ) :
    uM n p R a0 orc (k + 1) = iterM n p orc (uM n p R a0 orc k) := by
  simp only [uM]; rw [Function.iterate_succ_apply']
lemma stepM_len (n p : ℕ) (x : List ℚ) (A : List (List ℚ)) (a : List ℚ) :
    (stepM n p x A a).1.length = n := by
  unfold stepM; split_ifs <;> simp [mkV]
lemma uM_len (n p R : ℕ) (a0 : List ℚ) (ha0 : a0.length = n) (orc : List ℚ → Option (List ℚ))
    (k : ℕ) : (uM n p R a0 orc k).1.length = n := by
  cases k with
  | zero => exact ha0
  | succ k => rw [uM_succ, iterM, stepM_len]
lemma uM_symm (n p R : ℕ) (a0 : List ℚ) (orc : List ℚ → Option (List ℚ)) (k : ℕ) :
    ∀ i j : Fin n, getE (uM n p R a0 orc k).2 i j = getE (uM n p R a0 orc k).2 j i := by
  induction k with
  | zero =>
    intro i j
    simp only [uM, Function.iterate_zero, id, A0]
    rw [getE_mk _ _ _ _ i.2 j.2, getE_mk _ _ _ _ j.2 i.2]
    by_cases h : (i : ℕ) = j
    · simp [h]
    · simp [h, Ne.symm h]
  | succ k ih =>
    rw [uM_succ, iterM]
    exact (step_round n p _ _ _ ih).2.2
lemma toVec_neg (n : ℕ) (d : List ℚ) : toVec n (d.map (fun v => -v)) = -toVec n d := by
  funext i
  simp only [toVec, getV, Pi.neg_apply, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases d[(i : ℕ)]? <;> simp
lemma matOf_A0 (n R : ℕ) : matOf n (A0 n R) = ((R : ℝ) ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  ext i j
  simp only [matOf, A0, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  rw [getE_mk _ _ _ _ i.2 j.2]
  by_cases h : i = j
  · subst h; simp
  · have : (i : ℕ) ≠ j := fun h' => h (Fin.ext h')
    simp [h, this]
open EllipsoidGLS.Rounded in
theorem isRun (n p R N : ℕ) (a0 : List ℚ) (ha0 : a0.length = n) (orc : List ℚ → Option (List ℚ))
    (K : Set (Fin n → ℝ)) (δ : ℝ) (hδ : 0 ≤ δ)
    (hnone : ∀ z : List ℚ, z.length = n → orc z = none → toVec n z ∈ K)
    (hsome : ∀ z d : List ℚ, z.length = n → orc z = some d →
      d.length = n ∧ 1 ≤ euclNorm (toVec n d) ∧
        ∀ y ∈ K, toVec n d ⬝ᵥ y ≤ toVec n d ⬝ᵥ toVec n z) :
    IsRoundedRun K (toVec n (unitVec n (n - 1) 1)) (toVec n a0) R δ p N
      (fun k => toVec n (uM n p R a0 orc k).1) (fun k => matOf n (uM n p R a0 orc k).2)
      (fun k => orc (uM n p R a0 orc k).1 = none)
      (fun k => toVec n (cutOf n (orc (uM n p R a0 orc k).1)))
      (fun k => toVec n ((orc (uM n p R a0 orc k).1).getD [])) := by
  refine ⟨rfl, matOf_A0 n R, fun k _ => ⟨?_, ?_, ?_, ?_⟩⟩
  · dsimp only
    have hl := uM_len n p R a0 ha0 orc k
    rcases h : orc (uM n p R a0 orc k).1 with _ | d
    · left
      refine ⟨rfl, ⟨_, hnone _ hl h, ?_⟩, by simp [cutOf]⟩
      simp [euclNorm, hδ]
    · right
      obtain ⟨_, h1, h2⟩ := hsome _ d hl h
      refine ⟨by simp, by simpa using h1, fun y hy => ?_, by simp [cutOf, toVec_neg]⟩
      simp only [Option.getD_some]; linarith [h2 y hy]
  · intro i
    have := (step_round n p (uM n p R a0 orc k).1 (uM n p R a0 orc k).2
      (cutOf n (orc (uM n p R a0 orc k).1)) (uM_symm n p R a0 orc k)).1 i
    dsimp only; rw [uM_succ, iterM]; exact this
  · intro i j
    have := (step_round n p (uM n p R a0 orc k).1 (uM n p R a0 orc k).2
      (cutOf n (orc (uM n p R a0 orc k).1)) (uM_symm n p R a0 orc k)).2.1 i j
    dsimp only; rw [uM_succ, iterM]; exact this
  · ext i j
    simp only [Matrix.transpose_apply, matOf, Matrix.of_apply]
    rw [uM_symm n p R a0 orc (k + 1) j i]
open EllipsoidGLS.Rounded in
lemma abs_le_eucl {n : ℕ} (v : Fin n → ℝ) (i : Fin n) : |v i| ≤ euclNorm v := by
  unfold euclNorm
  apply Real.abs_le_sqrt
  simp only [dotProduct, ← sq]
  exact Finset.single_le_sum (f := fun j => v j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
open EllipsoidGLS.Rounded in
lemma eucl_le_l1 {n : ℕ} (v : Fin n → ℝ) : euclNorm v ≤ ∑ i, |v i| := by
  unfold euclNorm
  rw [Real.sqrt_le_left (Finset.sum_nonneg fun i _ => abs_nonneg _)]
  simp only [dotProduct]
  have : ∑ i, v i * v i = ∑ i, |v i| ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_; rw [sq_abs, sq]
  rw [this]
  exact Finset.sum_sq_le_sq_sum_of_nonneg (fun i _ => abs_nonneg _)
lemma l1_eq (n : ℕ) (a0 : List ℚ) (ha0 : a0.length = n) :
    ∑ i : Fin n, |toVec n a0 i| = (((a0.map (fun v => |v|)).sum : ℚ) : ℝ) := by
  have h1 : a0.map (fun v => |v|) = (List.range n).map (fun i => |getV a0 i|) := by
    apply List.ext_getElem
    · simp [ha0]
    · intro i h1 h2
      simp only [List.getElem_map, List.getElem_range, getV]
      rw [List.getD_eq_getElem]
  rw [h1, sum_range_eq]
  push_cast
  rfl
lemma entry_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hS : A.IsHermitian) (lam : ℝ)
    (hpos : ∀ v : Fin n → ℝ, 0 ≤ v ⬝ᵥ A *ᵥ v) (hup : ∀ v : Fin n → ℝ, v ⬝ᵥ A *ᵥ v ≤ lam * (v ⬝ᵥ v))
    (i j : Fin n) : |A i j| ≤ lam := by
  have hsym : A j i = A i j := by
    have := congrFun (congrFun hS.eq i) j
    simpa [Matrix.conjTranspose_apply] using this
  have quad : ∀ s : ℝ, (Pi.single i 1 + s • Pi.single j 1 : Fin n → ℝ) ⬝ᵥ
      A *ᵥ (Pi.single i 1 + s • Pi.single j 1) = A i i + s * A i j + s * A j i + s * s * A j j := by
    intro s
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_single_one, add_dotProduct,
      dotProduct_add, smul_dotProduct, dotProduct_smul, single_dotProduct, smul_eq_mul,
      one_mul, Pi.add_apply, Pi.smul_apply, Matrix.transpose_apply, Matrix.col_apply]
    ring
  by_cases hij : i = j
  · subst hij
    have h1 := hpos (Pi.single i 1)
    have h2 := hup (Pi.single i 1)
    simp only [Matrix.mulVec_single_one, single_dotProduct, one_mul, Matrix.transpose_apply,
      Matrix.col_apply] at h1 h2
    simp at h2
    rw [abs_le]; constructor <;> nlinarith
  · have nn : ∀ s : ℝ, (Pi.single i 1 + s • Pi.single j 1 : Fin n → ℝ) ⬝ᵥ
        (Pi.single i 1 + s • Pi.single j 1) = 1 + s * s := by
      intro s
      simp [dotProduct_add, add_dotProduct, Pi.single_apply, hij, Ne.symm hij]
    have hd1 := hpos (Pi.single i 1)
    have hd2 := hpos (Pi.single j 1)
    simp only [Matrix.mulVec_single_one, single_dotProduct, one_mul, Matrix.transpose_apply,
      Matrix.col_apply] at hd1 hd2
    have u1 := hup (Pi.single i 1 + (1 : ℝ) • Pi.single j 1)
    have u2 := hup (Pi.single i 1 + (-1 : ℝ) • Pi.single j 1)
    rw [quad, nn] at u1 u2
    rw [hsym] at u1 u2
    rw [abs_le]; constructor <;> nlinarith
lemma clampQ_of {W : ℕ} {v : ℚ} (h : |v| ≤ W) : clampQ W v = v := by
  unfold clampQ
  rw [abs_le] at h
  rw [min_eq_right h.2, max_eq_right h.1]
lemma quad_nonneg_of_posDef (n : ℕ) (A : List (List ℚ)) (a : List ℚ) (h : (matOf n A).PosDef) :
    0 ≤ quadV n A a := by
  have h1 := h.posSemidef.dotProduct_mulVec_nonneg (toVec n a)
  have h2 := quadV_cast n A a
  have : (0 : ℝ) ≤ (quadV n A a : ℝ) := by rw [h2]; simpa using h1
  exact_mod_cast this
open EllipsoidGLS.Rounded in
theorem agree (n p W R N : ℕ) (a0 : List ℚ) (orc : List ℚ → Option (List ℚ)) (hR : 1 ≤ R)
    (hW : ((a0.map (fun v => |v|)).sum : ℚ) + (R : ℚ) ^ 2 * 2 ^ N + 1 ≤ W)
    (hl1 : euclNorm (toVec n a0) ≤ (((a0.map (fun v => |v|)).sum : ℚ) : ℝ))
    (hb : ∀ k ≤ N, (matOf n (uM n p R a0 orc k).2).PosDef ∧
      euclNorm (toVec n (uM n p R a0 orc k).1) ≤ euclNorm (toVec n a0) + (R : ℝ) * 2 ^ k ∧
      (∀ v : Fin n → ℝ, v ⬝ᵥ (matOf n (uM n p R a0 orc k).2).mulVec v ≤
        (R : ℝ) ^ 2 * 2 ^ k * (v ⬝ᵥ v))) :
    ∀ k ≤ N, ((ellIterG n p W orc)^[k] (initStateG n R a0)).1 = (uM n p R a0 orc k).1 ∧
      ((ellIterG n p W orc)^[k] (initStateG n R a0)).2.1 = (uM n p R a0 orc k).2 := by
  have hWR : ((((a0.map (fun v => |v|)).sum : ℚ) : ℝ)) + (R : ℝ) ^ 2 * 2 ^ N + 1 ≤ (W : ℝ) := by
    exact_mod_cast hW
  have hRR : (1 : ℝ) ≤ R := by exact_mod_cast hR
  intro k
  induction k with
  | zero => intro _; exact ⟨rfl, rfl⟩
  | succ k ih =>
    intro hk
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    have hq := quad_nonneg_of_posDef n (uM n p R a0 orc k).2 (cutOf n (orc (uM n p R a0 orc k).1))
      (hb k (by omega)).1
    set x := (uM n p R a0 orc k).1
    set A := (uM n p R a0 orc k).2
    set a := cutOf n (orc x)
    have hU : uM n p R a0 orc (k + 1) = (mkV n (Fx n p x A a), mk n (GA n p A a)) := by
      rw [uM_succ, iterM, stepM, if_pos hq]
    obtain ⟨_, hb2, hb3⟩ := hb (k + 1) hk
    have hpow : (R : ℝ) * 2 ^ (k + 1) ≤ (R : ℝ) ^ 2 * 2 ^ N := by
      have h1 : (R : ℝ) ≤ (R : ℝ) ^ 2 := by nlinarith
      have h2 : (2 : ℝ) ^ (k + 1) ≤ 2 ^ N := pow_le_pow_right₀ (by norm_num) hk
      exact mul_le_mul h1 h2 (by positivity) (by positivity)
    have hpow2 : (R : ℝ) ^ 2 * 2 ^ (k + 1) ≤ (R : ℝ) ^ 2 * 2 ^ N :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hk) (by positivity)
    have hxb : ∀ i, i < n → |Fx n p x A a i| ≤ W := by
      intro i hi
      have e : ((Fx n p x A a i : ℚ) : ℝ) = toVec n (uM n p R a0 orc (k + 1)).1 ⟨i, hi⟩ := by
        rw [hU]; simp only [toVec]; rw [getV_mkV _ _ _ hi]
      have h1 := abs_le_eucl (toVec n (uM n p R a0 orc (k + 1)).1) ⟨i, hi⟩
      have : |((Fx n p x A a i : ℚ) : ℝ)| ≤ (W : ℝ) := by rw [e]; linarith
      exact_mod_cast this
    have hAb : ∀ i j, i < n → j < n → |GA n p A a i j| ≤ W := by
      intro i j hi hj
      have e : ((GA n p A a i j : ℚ) : ℝ) = matOf n (uM n p R a0 orc (k + 1)).2 ⟨i, hi⟩ ⟨j, hj⟩ := by
        rw [hU]; simp only [matOf, Matrix.of_apply]; rw [getE_mk _ _ _ _ hi hj]
      have hPD := (hb (k + 1) hk).1
      have h1 := entry_le (matOf n (uM n p R a0 orc (k + 1)).2) hPD.isHermitian _
        (fun v => by simpa using hPD.posSemidef.dotProduct_mulVec_nonneg v) hb3 ⟨i, hi⟩ ⟨j, hj⟩
      have : |((GA n p A a i j : ℚ) : ℝ)| ≤ (W : ℝ) := by
        rw [e]; have : (0:ℝ) ≤ (((a0.map (fun v => |v|)).sum : ℚ) : ℝ) := le_trans (by
          unfold euclNorm; exact Real.sqrt_nonneg _) hl1
        linarith
      exact_mod_cast this
    rw [Function.iterate_succ_apply']
    simp only [ellIterG]
    rw [ih1, ih2, ellStep_eq, hU]
    constructor
    · simp only [mkV]
      refine List.map_congr_left fun i hi => clampQ_of (hxb i (List.mem_range.mp hi))
    · simp only [mk]
      refine List.map_congr_left fun i hi => List.map_congr_left fun j hj =>
        clampQ_of (hAb i j (List.mem_range.mp hi) (List.mem_range.mp hj))
theorem best_inv (n p W R N : ℕ) (a0 : List ℚ) (orc : List ℚ → Option (List ℚ))
    (hag : ∀ k ≤ N, ((ellIterG n p W orc)^[k] (initStateG n R a0)).1 = (uM n p R a0 orc k).1) :
    ∀ k ≤ N,
      (((ellIterG n p W orc)^[k] (initStateG n R a0)).2.2 = none ∧
        ∀ i < k, orc (uM n p R a0 orc i).1 ≠ none) ∨
      ∃ j < k, orc (uM n p R a0 orc j).1 = none ∧
        ((ellIterG n p W orc)^[k] (initStateG n R a0)).2.2 = some (uM n p R a0 orc j).1 ∧
        ∀ i < k, orc (uM n p R a0 orc i).1 = none →
          getV (uM n p R a0 orc i).1 (n - 1) ≤ getV (uM n p R a0 orc j).1 (n - 1) := by
  intro k
  induction k with
  | zero => intro _; left; exact ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ k ih =>
    intro hk
    have hS : ((ellIterG n p W orc)^[k + 1] (initStateG n R a0)).2.2 =
        bestUpd n (orc (uM n p R a0 orc k).1) (uM n p R a0 orc k).1
          ((ellIterG n p W orc)^[k] (initStateG n R a0)).2.2 := by
      rw [Function.iterate_succ_apply']; simp only [ellIterG]; rw [hag k (by omega)]
    rw [hS]
    rcases h : orc (uM n p R a0 orc k).1 with _ | d
    · rcases ih (by omega) with ⟨h1, h2⟩ | ⟨j, hj, hjf, hjb, hjm⟩
      · right
        refine ⟨k, by omega, h, by simp [bestUpd, h1], fun i hi hif => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
        · exact absurd hif (h2 i hi)
        · rw [hi]
      · right
        simp only [bestUpd, Option.isSome_none, Bool.false_eq_true, if_false, hjb]
        split_ifs with hlt
        · refine ⟨k, by omega, h, rfl, fun i hi hif => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
          · exact (hjm i hi hif).trans hlt.le
          · rw [hi]
        · refine ⟨j, by omega, hjf, rfl, fun i hi hif => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
          · exact hjm i hi hif
          · rw [hi]; exact not_lt.mp hlt
    · have hb : bestUpd n (some d) (uM n p R a0 orc k).1
          ((ellIterG n p W orc)^[k] (initStateG n R a0)).2.2 =
          ((ellIterG n p W orc)^[k] (initStateG n R a0)).2.2 := by simp [bestUpd]
      rw [hb]
      rcases ih (by omega) with ⟨h1, h2⟩ | ⟨j, hj, hjf, hjb, hjm⟩
      · left
        refine ⟨h1, fun i hi => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
        · exact h2 i hi
        · rw [hi, h]; simp
      · right
        refine ⟨j, by omega, hjf, hjb, fun i hi hif => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
        · exact hjm i hi hif
        · rw [hi, h] at hif; simp at hif
lemma unit_eq (n : ℕ) (hn : 1 ≤ n) :
    toVec n (unitVec n (n - 1) 1) = Pi.single (⟨n - 1, by omega⟩ : Fin n) (1 : ℝ) := by
  funext i
  simp only [toVec, unitVec]
  rw [getV_mkV _ _ _ i.2, Pi.single_apply]
  by_cases h : (i : ℕ) = n - 1
  · have : i = ⟨n - 1, by omega⟩ := Fin.ext h
    simp [h, this]
  · have : i ≠ ⟨n - 1, by omega⟩ := fun h' => h (by rw [h'])
    simp [h, this]
lemma eucl_single {n : ℕ} (k : Fin n) : EllipsoidGLS.Rounded.euclNorm (Pi.single k (1 : ℝ)) = 1 := by
  unfold EllipsoidGLS.Rounded.euclNorm
  rw [single_dotProduct]; simp
end CPT2.ELL
namespace CPT2
open Matrix EllipsoidGLS.Rounded CPT2.ELL
theorem ell_main (n : ℕ) (hn : 2 ≤ n) (orc : List ℚ → Option (List ℚ)) (K : Set (Fin n → ℝ))
    (a0 : List ℚ) (ha0 : a0.length = n) (r : ℝ) (R : ℕ) (hR1 : 1 ≤ R)
    (hK : EllipsoidGLS.Rounded.IsConvexBody K (toVec n a0) r R) (j : ℕ)
    (hj : 8 * (R : ℝ) ^ 2 / r < 2 ^ j) (hj' : 8 * (R : ℝ) ^ 2 / r ^ 2 < 2 ^ j)
    (N p W : ℕ) (hN : N = 4 * n ^ 2 * j) (hp : p = 5 * N)
    (hW : ((a0.map (fun v => |v|)).sum : ℚ) + (R : ℚ) ^ 2 * 2 ^ N + 1 ≤ W)
    (hnone : ∀ z : List ℚ, z.length = n → orc z = none → toVec n z ∈ K)
    (hsome : ∀ z d : List ℚ, z.length = n → orc z = some d →
      d.length = n ∧ 1 ≤ EllipsoidGLS.Rounded.euclNorm (toVec n d) ∧
        ∀ y ∈ K, toVec n d ⬝ᵥ y ≤ toVec n d ⬝ᵥ toVec n z) :
    (ellRunG n p N W R a0 orc).length = n ∧ toVec n (ellRunG n p N W R a0 orc) ∈ K ∧
      ∀ y ∈ K, y ⟨n - 1, by omega⟩ - 2 * (R : ℝ) ^ 2 / (r * Real.exp j) ≤
        toVec n (ellRunG n p N W R a0 orc) ⟨n - 1, by omega⟩ := by
  have hn1 : 1 ≤ n := by omega
  have hcv := unit_eq n hn1
  have hc : 1 ≤ euclNorm (toVec n (unitVec n (n - 1) 1)) := by rw [hcv, eucl_single]
  obtain ⟨_, _, hr, hrR, hball, _⟩ := hK
  have hRR : (1 : ℝ) ≤ R := by exact_mod_cast hR1
  have hexp : (2 : ℝ) ^ j ≤ Real.exp j := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
    calc (2 : ℝ) ^ j ≤ (Real.exp 1) ^ j := pow_le_pow_left₀ (by norm_num) h2 j
      _ = Real.exp j := by rw [← Real.exp_nat_mul]; ring_nf
  have hepos : 0 < Real.exp j := Real.exp_pos _
  set ε : ℝ := 2 * (R : ℝ) ^ 2 / (r * Real.exp j) with hεdef
  have hε : 0 < ε := by positivity
  have h8a : 8 * (R : ℝ) ^ 2 < r * Real.exp j := by
    have := lt_of_lt_of_le hj hexp
    rw [div_lt_iff₀ hr] at this; linarith
  have h8b : 8 * (R : ℝ) ^ 2 < r ^ 2 * Real.exp j := by
    have := lt_of_lt_of_le hj' hexp
    rw [div_lt_iff₀ (by positivity)] at this; linarith
  have hεr : ε < r := by
    rw [hεdef, div_lt_iff₀ (by positivity)]
    nlinarith [sq_nonneg (R : ℝ)]
  have hε1 : ε ≤ 1 := by
    rw [hεdef, div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (R : ℝ)]
  have hNit : N = itN n R r ε (toVec n (unitVec n (n - 1) 1)) := by
    unfold itN
    rw [hcv, eucl_single]
    have : 2 * (R : ℝ) ^ 2 * 1 / (r * ε) = Real.exp j := by
      rw [hεdef]; field_simp
    rw [this, Real.log_exp, Nat.ceil_natCast, hN]
  have hδ : 0 ≤ itDelta n N R := by unfold itDelta; positivity
  subst hp
  have hrun := isRun n (5 * N) R N a0 ha0 orc K (itDelta n N R) hδ hnone hsome
  have hK : IsConvexBody K (toVec n a0) r R := ⟨‹_›, ‹_›, hr, hrR, hball, ‹_›⟩
  have hb := lemma_2_1 hn K (toVec n a0) (toVec n (unitVec n (n - 1) 1)) r R ε hK hc hε hεr hRR N hNit
    _ _ _ _ _ hrun
  have hl1 : euclNorm (toVec n a0) ≤ (((a0.map (fun v => |v|)).sum : ℚ) : ℝ) :=
    (eucl_le_l1 _).trans (le_of_eq (l1_eq n a0 ha0))
  have hag := agree n (5 * N) W R N a0 orc hR1 hW hl1
    (fun k hk => ⟨(hb k hk).1, (hb k hk).2.1, (hb k hk).2.2.1⟩)
  have hinv := best_inv n (5 * N) W R N a0 orc (fun k hk => (hag k hk).1) N le_rfl
  rcases hinv with ⟨_, hnf⟩ | ⟨jj, hjj, hjf, hjb, hjm⟩
  · exfalso
    obtain ⟨v1, v2, v3⟩ := eq_32 hn K (toVec n a0) (toVec n (unitVec n (n - 1) 1)) r R ε hK hc hε hεr
      hRR hε1 N hNit _ _ _ _ _ hrun
    have hKk : Kk K (toVec n (unitVec n (n - 1) 1)) (fun k => toVec n (uM n (5 * N) R a0 orc k).1)
        (fun k => orc (uM n (5 * N) R a0 orc k).1 = none) N = K := by
      ext y; constructor
      · intro h; exact h.1
      · intro h; exact ⟨h, fun i hi hf => absurd hf (hnf i hi)⟩
    rw [hKk] at v1
    obtain ⟨hV, hvol⟩ := volume_ellipsoidBall hn1 (toVec n a0) r hr
    have hmono := MeasureTheory.measure_mono (μ := MeasureTheory.volume) hball
    rw [hvol] at hmono
    have hchain := hmono.trans (v1.trans v2)
    rw [v3, ← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at hchain
    have hNn : -(N : ℝ) / (4 * (n : ℝ)) = (n : ℝ) * (-(j : ℝ)) := by
      rw [hN]; push_cast; field_simp
    rw [hNn, Real.exp_nat_mul] at hchain
    have hr1 : r ^ n ≤ (Real.exp (-(j : ℝ)) * R) ^ n := by
      rw [mul_pow]
      have h' : r ^ n * unitBallVol n ≤ (Real.exp (-(j : ℝ)) ^ n * (R : ℝ) ^ n) * unitBallVol n := by
        nlinarith [hchain]
      exact le_of_mul_le_mul_right h' hV
    have hr2 : r ≤ Real.exp (-(j : ℝ)) * R :=
      (pow_le_pow_iff_left₀ hr.le (by positivity) (by omega)).mp hr1
    have hr3 : r * Real.exp j ≤ R := by
      have := mul_le_mul_of_nonneg_right hr2 hepos.le
      rwa [mul_comm (Real.exp _) (R : ℝ), mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
        mul_one] at this
    nlinarith
  · have hrunG : ellRunG n (5 * N) N W R a0 orc = (uM n (5 * N) R a0 orc jj).1 := by
      simp [ellRunG, hjb]
    rw [hrunG]
    refine ⟨uM_len n (5 * N) R a0 ha0 orc jj, hnone _ (uM_len n (5 * N) R a0 ha0 orc jj) hjf,
      fun y hy => ?_⟩
    have hmax : ∀ k < N, orc (uM n (5 * N) R a0 orc k).1 = none →
        toVec n (unitVec n (n - 1) 1) ⬝ᵥ toVec n (uM n (5 * N) R a0 orc k).1 ≤
          toVec n (unitVec n (n - 1) 1) ⬝ᵥ toVec n (uM n (5 * N) R a0 orc jj).1 := by
      intro k hk hf
      rw [hcv, single_dotProduct, single_dotProduct]
      simp only [one_mul, toVec]
      exact_mod_cast hjm k hk hf
    have h24 := theorem_2_4 hn K (toVec n a0) (toVec n (unitVec n (n - 1) 1)) r R ε hK hc hε hεr hRR
      hε1 N hNit _ _ _ _ _ hrun jj hjj hjf hmax y hy
    rw [hcv, single_dotProduct, single_dotProduct] at h24
    simpa using h24
end CPT2
end

section
open CarbonPricingTraffic
namespace CPT2.DELTA.L51
open PANetwork
variable (N : PANetwork)
theorem walkNodes_eq (v : Fin N.nV) (l : List (Fin N.nE)) : N.walkNodes v l = v :: l.map N.head := by
  induction l generalizing v with
  | nil => rfl
  | cons e l ih => simp [PANetwork.walkNodes, ih]
theorem isWalk_append (l1 l2 : List (Fin N.nE)) (v w : Fin N.nV) :
    N.IsWalk v (l1 ++ l2) w ↔ ∃ u, N.IsWalk v l1 u ∧ N.IsWalk u l2 w := by
  induction l1 generalizing v with
  | nil => simp [PANetwork.IsWalk]
  | cons e l ih =>
    simp only [List.cons_append, PANetwork.IsWalk, ih]
    constructor
    · rintro ⟨h1, u, h2, h3⟩; exact ⟨u, ⟨h1, h2⟩, h3⟩
    · rintro ⟨u, ⟨h1, h2⟩, h3⟩; exact ⟨h1, u, h2, h3⟩
theorem walkNodes_append (v : Fin N.nV) (l1 l2 : List (Fin N.nE)) :
    N.walkNodes v (l1 ++ l2) = N.walkNodes v l1 ++ l2.map N.head := by
  simp [walkNodes_eq]
theorem tail_mem_walkNodes {u w : Fin N.nV} {l : List (Fin N.nE)} (hw : N.IsWalk u l w)
    {e : Fin N.nE} (he : e ∈ l) : N.tail e ∈ N.walkNodes u l := by
  induction l generalizing u with
  | nil => simp at he
  | cons f l ih =>
    obtain ⟨h1, h2⟩ := hw
    rcases List.mem_cons.1 he with rfl | he
    · simp [PANetwork.walkNodes, h1]
    · simp only [PANetwork.walkNodes, List.mem_cons]; exact Or.inr (ih h2 he)
theorem split_at_node {a b u : Fin N.nV} {l : List (Fin N.nE)} (hw : N.IsWalk a l b)
    (hu : u ∈ N.walkNodes a l) :
    ∃ l1 l2, l = l1 ++ l2 ∧ N.IsWalk u l2 b ∧ ∃ L1, N.walkNodes a l = L1 ++ N.walkNodes u l2 := by
  induction l generalizing a with
  | nil =>
    simp only [PANetwork.walkNodes, List.mem_singleton] at hu
    subst hu; exact ⟨[], [], rfl, hw, [], rfl⟩
  | cons e l ih =>
    by_cases hua : u = a
    · subst hua; exact ⟨[], e :: l, rfl, hw, [], rfl⟩
    · obtain ⟨h1, h2⟩ := hw
      simp only [PANetwork.walkNodes, List.mem_cons, hua, false_or] at hu
      obtain ⟨l1, l2, rfl, hw2, L1, hL⟩ := ih h2 hu
      exact ⟨e :: l1, l2, rfl, hw2, a :: L1, by simp [PANetwork.walkNodes, hL]⟩
theorem nodup_of_walkNodes {v : Fin N.nV} {l : List (Fin N.nE)} (h : (N.walkNodes v l).Nodup) :
    l.Nodup := by
  rw [walkNodes_eq] at h
  exact (List.nodup_cons.1 h).2.of_map _
theorem shortcut : ∀ (l : List (Fin N.nE)) (v w : Fin N.nV), N.IsWalk v l w →
    ∃ q : N.SPathBetween v w, q.1.Sublist l := by
  intro l
  induction l with
  | nil =>
    intro v w hw
    exact ⟨⟨[], List.nodup_nil, hw, by simp [PANetwork.walkNodes]⟩, List.Sublist.refl _⟩
  | cons e l ih =>
    intro v w hw
    obtain ⟨h1, h2⟩ := hw
    obtain ⟨⟨q, hqn, hqw, hqv⟩, hsub⟩ := ih _ _ h2
    by_cases hv : v ∈ N.walkNodes (N.head e) q
    · obtain ⟨l1, l2, rfl, hw2, L1, hL⟩ := split_at_node N hqw hv
      refine ⟨⟨l2, hqn.sublist (List.sublist_append_right _ _), hw2, ?_⟩, ?_⟩
      · rw [hL] at hqv; exact hqv.of_append_right
      · exact ((List.sublist_append_right _ _).trans hsub).trans (List.sublist_cons_self _ _)
    · refine ⟨⟨e :: q, ?_, ⟨h1, hqw⟩, ?_⟩, hsub.cons_cons e⟩
      · refine List.nodup_cons.2 ⟨fun he => hv ?_, hqn⟩
        rw [← h1]; exact tail_mem_walkNodes N hqw he
      · simp only [PANetwork.walkNodes]; exact List.nodup_cons.2 ⟨hv, hqv⟩
theorem telescope (π : Fin N.nV → ℝ) : ∀ (l : List (Fin N.nE)) (a b : Fin N.nV), N.IsWalk a l b →
    (l.map fun e => π (N.head e) - π (N.tail e)).sum = π b - π a := by
  intro l
  induction l with
  | nil => intro a b h; simp only [PANetwork.IsWalk] at h; subst h; simp
  | cons e l ih =>
    intro a b h
    obtain ⟨h1, h2⟩ := h
    simp only [List.map_cons, List.sum_cons, ih _ _ h2, h1]; ring
end CPT2.DELTA.L51
namespace CPT2.DELTA.L51
open PANetwork
variable {N : PANetwork}
theorem sum_map_le_sum_map {α : Type} (l : List α) (f g : α → ℝ) (h : ∀ a ∈ l, f a ≤ g a) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h a (by simp)) (ih fun b hb => h b (by simp [hb]))
theorem sublist_sum_le {α : Type} {l1 l2 : List α} (hs : l1.Sublist l2) (f : α → ℝ)
    (hf : ∀ a, 0 ≤ f a) : (l1.map f).sum ≤ (l2.map f).sum := by
  induction hs with
  | slnil => simp
  | cons a _ ih => simp only [List.map_cons, List.sum_cons]; linarith [hf a]
  | cons_cons a _ ih => simp only [List.map_cons, List.sum_cons]; linarith
theorem pricedCost_eq (hN : N.WellFormed) (t : ℝ) (x : N.PFlow) (ip : (N.toInst hN).Path) :
    Inst.pricedCost N.tau ((N.toInst hN).single N.pathExt) (fun _ => t) x ip =
      (ip.2.1.map fun e => N.edgeCost e t (N.load x e)).sum := by
  simp only [Inst.pricedCost, Inst.single, Finset.univ_unique, Finset.sum_singleton,
    PANetwork.tau, PANetwork.pathExt, PANetwork.edgeCost]
  rw [List.sum_map_add, List.sum_map_mul_right, mul_comm]
theorem ceFlow_nonneg (hN : N.WellFormed) {x : N.PFlow} (hx : x ∈ (N.toInst hN).feasible)
    (i : Fin N.nI) (e : Fin N.nE) : 0 ≤ N.ceFlow x (i, e) :=
  Finset.sum_nonneg fun p _ => by split_ifs; exacts [hx.1 _, le_refl _]
theorem ceFlow_pos_of_used (hN : N.WellFormed) {x : N.PFlow} (hx : x ∈ (N.toInst hN).feasible)
    {i : Fin N.nI} {p : N.SPath i} (hp : 0 < x ⟨i, p⟩) {e : Fin N.nE} (he : e ∈ p.1) :
    0 < N.ceFlow x (i, e) := by
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun q : N.SPath i =>
    if e ∈ q.1 then x ⟨i, q⟩ else 0) (fun q _ => by
      split_ifs; exacts [hx.1 _, le_refl _]) (Finset.mem_univ p))
  simp [he, hp]
theorem used_of_ceFlow_pos {x : N.PFlow} {i : Fin N.nI} {e : Fin N.nE}
    (h : 0 < N.ceFlow x (i, e)) : ∃ p : N.SPath i, e ∈ p.1 ∧ 0 < x ⟨i, p⟩ := by
  by_contra hne
  push Not at hne
  have : N.ceFlow x (i, e) ≤ 0 := Finset.sum_nonpos fun p _ => by
    split_ifs with he; exacts [hne p he, le_refl _]
  linarith
end CPT2.DELTA.L51
namespace CPT2.DELTA.L53
open PANetwork
variable {N : PANetwork}
theorem piece_eq (hN : N.WellFormed) (e : Fin N.nE) (m : Fin (N.K + 1)) (z : ℝ)
    (hlo : ∀ k : Fin N.K, k.val + 1 = m.val → N.bp e k ≤ z)
    (hhi : ∀ k : Fin N.K, k.val = m.val → z < N.bp e k) : N.piece e z = m := by
  classical
  have hmono : StrictMono (N.bp e) := hN.2.2.2.1 e
  apply Fin.ext
  simp only [PANetwork.piece]
  have hfil : (Finset.univ.filter fun k : Fin N.K => N.bp e k ≤ z) =
      Finset.univ.filter fun k : Fin N.K => k.val < m.val := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hk; by_contra hlt; push Not at hlt
      have hmK : m.val < N.K := lt_of_le_of_lt hlt k.2
      have := hhi ⟨m.val, hmK⟩ rfl
      have hle : N.bp e ⟨m.val, hmK⟩ ≤ N.bp e k := hmono.monotone (Fin.mk_le_mk.2 hlt |>.trans (le_of_eq rfl))
      linarith
    · intro hk
      have hm1 : m.val - 1 < N.K := by omega
      have := hlo ⟨m.val - 1, hm1⟩ (by simp; omega)
      exact (hmono.monotone (show k ≤ ⟨m.val - 1, hm1⟩ from Fin.mk_le_mk.2 (by omega) |>.trans le_rfl)).trans this
  rw [hfil, Fin.card_filter_val_lt]
  exact min_eq_right (by omega)
theorem piece_bounds (hN : N.WellFormed) (e : Fin N.nE) (z : ℝ) :
    (∀ k : Fin N.K, k.val + 1 = (N.piece e z).val → N.bp e k ≤ z) ∧
    (∀ k : Fin N.K, k.val = (N.piece e z).val → z < N.bp e k) := by
  classical
  have hmono : StrictMono (N.bp e) := hN.2.2.2.1 e
  constructor
  · intro k hk; by_contra hlt; push Not at hlt
    have hsub : (Finset.univ.filter fun k' : Fin N.K => N.bp e k' ≤ z) ⊆
        Finset.univ.filter fun k' : Fin N.K => k'.val < k.val := by
      intro k' hk'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk' ⊢
      by_contra hge; push Not at hge
      have := hmono.monotone (Fin.mk_le_mk.2 hge : k ≤ k'); linarith
    have := Finset.card_le_card hsub
    rw [Fin.card_filter_val_lt] at this
    simp only [PANetwork.piece] at hk
    omega
  · intro k hk; by_contra hlt; push Not at hlt
    have hsub : (Finset.univ.filter fun k' : Fin N.K => k'.val < k.val + 1) ⊆
        Finset.univ.filter fun k' : Fin N.K => N.bp e k' ≤ z := by
      intro k' hk'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk' ⊢
      exact (hmono.monotone (Fin.mk_le_mk.2 (by omega) : k' ≤ k)).trans hlt
    have := Finset.card_le_card hsub
    rw [Fin.card_filter_val_lt] at this
    simp only [PANetwork.piece] at hk
    have := k.2
    omega
theorem travelCost_on_part (hN : N.WellFormed) (e : Fin N.nE) (m : Fin (N.K + 1)) (z : ℝ)
    (hz : 0 ≤ z) (hlo : ∀ k : Fin N.K, k.val + 1 = m.val → N.bp e k ≤ z)
    (hhi : ∀ k : Fin N.K, k.val = m.val → z ≤ N.bp e k) :
    N.travelCost e z = N.slope e m * z + N.offset e m := by
  have hmono : StrictMono (N.bp e) := hN.2.2.2.1 e
  by_cases hlt : ∀ k : Fin N.K, k.val = m.val → z < N.bp e k
  · simp only [PANetwork.travelCost, piece_eq hN e m z hlo hlt]
  push Not at hlt
  obtain ⟨k, hkm, hk⟩ := hlt
  have hzs : z = N.bp e k := le_antisymm (hhi k hkm) hk
  obtain ⟨a, ha0, haz, hpiece⟩ : ∃ a : ℝ, 0 ≤ a ∧ a < z ∧
      ∀ y ∈ Set.Ico a z, N.piece e y = m := by
    by_cases hm0 : m.val = 0
    · refine ⟨0, le_refl _, hzs ▸ hN.2.2.1 e k, fun y hy => piece_eq hN e m y
        (fun k' hk' => by omega) (fun k' hk' => ?_)⟩
      have : k' = k := Fin.ext (by omega)
      subst this; rw [← hzs]; exact hy.2
    · have hm1 : m.val - 1 < N.K := by omega
      refine ⟨N.bp e ⟨m.val - 1, hm1⟩, (hN.2.2.1 e _).le,
        hzs ▸ hmono (Fin.mk_lt_mk.2 (by omega)), fun y hy => piece_eq hN e m y
        (fun k' hk' => ?_) (fun k' hk' => ?_)⟩
      · have : k' = ⟨m.val - 1, hm1⟩ := Fin.ext (by simp; omega)
        subst this; exact hy.1
      · have : k' = k := Fin.ext (by omega)
        subst this; rw [← hzs]; exact hy.2
  have hcont : ContinuousWithinAt (N.travelCost e) (Set.Ico a z) z :=
    ((hN.2.2.2.2.2.2.1 e) z hz).mono (fun y hy => ha0.trans hy.1)
  have hcl : z ∈ closure (Set.Ico a z) := by rw [closure_Ico haz.ne]; exact ⟨haz.le, le_rfl⟩
  have : (nhdsWithin z (Set.Ico a z)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
  have h1 : Filter.Tendsto (fun y => N.slope e m * y + N.offset e m) (nhdsWithin z (Set.Ico a z))
      (nhds (N.travelCost e z)) := by
    refine hcont.tendsto.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    simp only [PANetwork.travelCost, hpiece y hy]
  have h2 : Filter.Tendsto (fun y => N.slope e m * y + N.offset e m) (nhdsWithin z (Set.Ico a z))
      (nhds (N.slope e m * z + N.offset e m)) :=
    ((continuous_const.mul continuous_id).add continuous_const).continuousWithinAt.tendsto
  exact tendsto_nhds_unique h1 h2
end CPT2.DELTA.L53
namespace CPT2.DELTA.L53
open PANetwork CPT2.DELTA.L51
variable {N : PANetwork}
section SP
variable (hN : N.WellFormed) {t : ℝ} (ht : 0 ≤ t) {x : N.PFlow} (hx : x ∈ (N.toInst hN).feasible)
include hN ht hx in
theorem wt_nonneg (e : Fin N.nE) : 0 ≤ N.edgeCost e t (N.load x e) := by
  have hload : 0 ≤ N.load x e :=
    Finset.sum_nonneg fun ip _ => by split_ifs; exacts [hx.1 _, le_refl _]
  exact add_nonneg (hN.2.2.2.2.2.2.2.2 e _ hload) (mul_nonneg (hN.2.2.2.2.2.1 e) ht)
theorem dist_le (i : Fin N.nI) (v : Fin N.nV) (q : N.SPathBetween (N.src i) v) :
    N.dist x t i v ≤ (q.1.map fun e => N.edgeCost e t (N.load x e)).sum :=
  ciInf_le (Finite.bddBelow_range _) q
theorem le_dist (i : Fin N.nI) (v : Fin N.nV) (hv : Nonempty (N.SPathBetween (N.src i) v))
    (c : ℝ) (h : ∀ q : N.SPathBetween (N.src i) v,
      c ≤ (q.1.map fun e => N.edgeCost e t (N.load x e)).sum) : c ≤ N.dist x t i v :=
  le_ciInf h
theorem dist_att (i : Fin N.nI) (v : Fin N.nV) (hv : Nonempty (N.SPathBetween (N.src i) v)) :
    ∃ q : N.SPathBetween (N.src i) v,
      N.dist x t i v = (q.1.map fun e => N.edgeCost e t (N.load x e)).sum := by
  obtain ⟨q, hq⟩ := exists_eq_ciInf_of_finite
    (f := fun q : N.SPathBetween (N.src i) v => (q.1.map fun e => N.edgeCost e t (N.load x e)).sum)
  exact ⟨q, hq.symm⟩
include hN ht hx in
theorem dist_relax (i : Fin N.nI) (e : Fin N.nE)
    (he : Nonempty (N.SPathBetween (N.src i) (N.tail e))) :
    Nonempty (N.SPathBetween (N.src i) (N.head e)) ∧
      N.dist x t i (N.head e) ≤ N.dist x t i (N.tail e) + N.edgeCost e t (N.load x e) := by
  obtain ⟨q, hq⟩ := dist_att i _ he
  have hw : N.IsWalk (N.src i) (q.1 ++ [e]) (N.head e) :=
    (isWalk_append N _ _ _ _).2 ⟨_, q.2.2.1, rfl, rfl⟩
  obtain ⟨r, hr⟩ := shortcut N _ _ _ hw
  refine ⟨⟨r⟩, (dist_le i _ r).trans ?_⟩
  have := sublist_sum_le hr _ (wt_nonneg hN ht hx)
  simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero] at this
  linarith
include hN ht hx in
theorem dist_used (hwe : ∀ (i : Fin N.nI) (p q : N.SPath i), 0 < x ⟨i, p⟩ →
      (p.1.map fun e => N.edgeCost e t (N.load x e)).sum ≤
        (q.1.map fun e => N.edgeCost e t (N.load x e)).sum)
    (i : Fin N.nI) (p : N.SPath i) (e : Fin N.nE) (hp : 0 < x ⟨i, p⟩) (he : e ∈ p.1) :
    Nonempty (N.SPathBetween (N.src i) (N.tail e)) ∧
      N.dist x t i (N.head e) - N.dist x t i (N.tail e) = N.edgeCost e t (N.load x e) := by
  set wt : Fin N.nE → ℝ := fun e => N.edgeCost e t (N.load x e) with hwtdef
  have hwt := wt_nonneg hN ht hx
  obtain ⟨p1, p2, hsplit⟩ := List.append_of_mem he
  obtain ⟨hpn, hpw, hpv⟩ := p.2
  rw [hsplit] at hpn hpw hpv
  obtain ⟨u, hw1, hu, hw2⟩ := (isWalk_append N _ _ _ _).1 hpw
  subst hu
  have hpv1 := hpv; rw [walkNodes_append] at hpv1
  let hq1 : N.SPathBetween (N.src i) (N.tail e) :=
    ⟨p1, hpn.sublist (List.sublist_append_left _ _), hw1, hpv1.of_append_left⟩
  have hpv2 := hpv
  rw [show p1 ++ e :: p2 = (p1 ++ [e]) ++ p2 by simp, walkNodes_append] at hpv2
  let hq2 : N.SPathBetween (N.src i) (N.head e) :=
    ⟨p1 ++ [e], hpn.sublist (by simp), (isWalk_append N _ _ _ _).2 ⟨_, hw1, rfl, rfl⟩,
      hpv2.of_append_left⟩
  have hcp : (p.1.map wt).sum = (p1.map wt).sum + wt e + (p2.map wt).sum := by
    rw [hsplit]; simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
    ring
  have hmin : ∀ r : N.SPath i, (p.1.map wt).sum ≤ (r.1.map wt).sum := fun r => hwe i p r hp
  have h1 : N.dist x t i (N.tail e) = (p1.map wt).sum := by
    refine le_antisymm (dist_le i _ hq1) (le_dist i _ ⟨hq1⟩ _ fun q => ?_)
    have hw : N.IsWalk (N.src i) (q.1 ++ e :: p2) (N.snk i) :=
      (isWalk_append N _ _ _ _).2 ⟨_, q.2.2.1, rfl, hw2⟩
    obtain ⟨r, hr⟩ := shortcut N _ _ _ hw
    have := sublist_sum_le hr wt hwt
    simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at this
    have := hmin r; linarith
  have h2 : N.dist x t i (N.head e) = (p1.map wt).sum + wt e := by
    refine le_antisymm ((dist_le i _ hq2).trans (le_of_eq (by
      show ((p1 ++ [e]).map wt).sum = _; simp))) (le_dist i _ ⟨hq2⟩ _ fun q => ?_)
    have hw : N.IsWalk (N.src i) (q.1 ++ p2) (N.snk i) :=
      (isWalk_append N _ _ _ _).2 ⟨_, q.2.2.1, hw2⟩
    obtain ⟨r, hr⟩ := shortcut N _ _ _ hw
    have := sublist_sum_le hr wt hwt
    simp only [List.map_append, List.sum_append] at this
    have := hmin r; linarith
  exact ⟨⟨hq1⟩, by rw [h1, h2]; ring⟩
end SP
end CPT2.DELTA.L53
namespace CPT2.DELTA
open PANetwork CPT2.DELTA.L51 CPT2.DELTA.L53
variable {N : PANetwork}
theorem sum_if_mem (l : List (Fin N.nE)) (hl : l.Nodup) (f : Fin N.nE → ℝ) :
    ∑ e, (if e ∈ l then f e else 0) = (l.map f).sum := by
  classical
  rw [← Finset.sum_filter]
  have : (Finset.univ.filter (fun e => e ∈ l)) = l.toFinset := by ext; simp
  rw [this, List.sum_toFinset _ hl]
theorem sum_load (x : N.PFlow) (f : Fin N.nE → ℝ) :
    ∑ e, f e * N.load x e = ∑ ip, x ip * (ip.2.1.map f).sum := by
  simp only [PANetwork.load, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ip _ => ?_
  rw [← sum_if_mem ip.2.1 ip.2.2.1 f, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs <;> ring
theorem sum_ceFlow (x : N.PFlow) (i : Fin N.nI) (f : Fin N.nE → ℝ) :
    ∑ e, f e * N.ceFlow x (i, e) = ∑ p : N.SPath i, x ⟨i, p⟩ * (p.1.map f).sum := by
  have h1 : ∑ e, f e * N.ceFlow x (i, e) =
      ∑ e, ∑ p : N.SPath i, f e * (if e ∈ p.1 then x ⟨i, p⟩ else 0) := by
    simp only [PANetwork.ceFlow, Finset.mul_sum]
  have h2 : (∑ e, ∑ p : N.SPath i, f e * (if e ∈ p.1 then x ⟨i, p⟩ else 0)) =
      ∑ p : N.SPath i, ∑ e, f e * (if e ∈ p.1 then x ⟨i, p⟩ else 0) := Finset.sum_comm
  rw [h1, h2]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← sum_if_mem p.1 p.2.1 f, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs <;> ring
theorem load_eq_sum_ceFlow (x : N.PFlow) (e : Fin N.nE) :
    N.load x e = ∑ i, N.ceFlow x (i, e) := by
  simp only [PANetwork.load, PANetwork.ceFlow]
  rw [Fintype.sum_sigma]
theorem Gx_eq (x : N.PFlow) : N.Gx x = ∑ e, N.ext e * N.load x e := by
  rw [sum_load]
  simp only [PANetwork.Gx, PANetwork.pathExt]
  exact Finset.sum_congr rfl fun ip _ => mul_comm _ _
def cf (N : PANetwork) (v : Fin N.nV) (e : Fin N.nE) : ℝ :=
  (if N.head e = v then 1 else 0) - (if N.tail e = v then 1 else 0)
theorem ceFlow_cons (hN : N.WellFormed) (x : N.PFlow) (hx : x ∈ (N.toInst hN).feasible)
    (i : Fin N.nI) (v : Fin N.nV) :
    ∑ e, cf N v e * N.ceFlow x (i, e) =
      N.dem i * ((if N.snk i = v then 1 else 0) - (if N.src i = v then 1 else 0)) := by
  rw [sum_ceFlow]
  have h : ∀ p : N.SPath i, (p.1.map (cf N v)).sum =
      (if N.snk i = v then 1 else 0) - (if N.src i = v then 1 else 0) := fun p =>
    telescope N (fun u => if u = v then (1 : ℝ) else 0) p.1 _ _ p.2.2.1
  simp_rw [h, ← Finset.sum_mul]
  congr 1
  exact hx.2 i
theorem pot_identity (X : Fin N.nE → ℝ) (P : Fin N.nV → ℝ) (d : ℝ) (s t : Fin N.nV)
    (hc : ∀ v, ∑ e, cf N v e * X e = d * ((if t = v then 1 else 0) - (if s = v then 1 else 0))) :
    ∑ e, (P (N.head e) - P (N.tail e)) * X e = d * (P t - P s) := by
  have h1 : ∀ e, (P (N.head e) - P (N.tail e)) * X e = ∑ v, P v * (cf N v e * X e) := by
    intro e
    simp only [cf, sub_mul, mul_sub, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
      mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [Finset.sum_congr rfl (fun e _ => h1 e), Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hc]
  simp only [mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
  ring
theorem path_sum_le_total (hN : N.WellFormed) {t : ℝ} (ht : 0 ≤ t) {x : N.PFlow}
    (hx : x ∈ (N.toInst hN).feasible) (l : List (Fin N.nE)) (hl : l.Nodup) :
    (l.map fun e => N.edgeCost e t (N.load x e)).sum ≤ ∑ e, N.edgeCost e t (N.load x e) := by
  rw [← sum_if_mem l hl]
  exact Finset.sum_le_sum fun e _ => by
    split_ifs
    · exact le_rfl
    · exact wt_nonneg hN ht hx e
theorem exists_pot (hN : N.WellFormed) {q : ℝ} (hq0 : 0 ≤ q) (x : N.PFlow)
    (hx : x ∈ N.WEq hN q) :
    ∃ π : Fin N.nI → Fin N.nV → ℝ, (∀ i v, 0 ≤ π i v) ∧
      (∀ i e, π i (N.head e) - π i (N.tail e) ≤ N.edgeCost e q (N.load x e)) ∧
      (∀ i e, 0 < N.ceFlow x (i, e) →
        π i (N.head e) - π i (N.tail e) = N.edgeCost e q (N.load x e)) := by
  classical
  have hxf : x ∈ (N.toInst hN).feasible := hx.1
  have hwe : ∀ (i : Fin N.nI) (p p' : N.SPath i), 0 < x ⟨i, p⟩ →
      (p.1.map fun e => N.edgeCost e q (N.load x e)).sum ≤
        (p'.1.map fun e => N.edgeCost e q (N.load x e)).sum := by
    intro i p p' hp
    have := hx.2 i p p' hp
    rwa [pricedCost_eq hN, pricedCost_eq hN] at this
  set S := ∑ e, N.edgeCost e q (N.load x e) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun e _ => wt_nonneg hN hq0 hxf e
  have hdist0 : ∀ i v, Nonempty (N.SPathBetween (N.src i) v) → 0 ≤ N.dist x q i v := by
    intro i v hv
    exact le_dist i v hv 0 fun r => List.sum_nonneg (by
      intro a ha; obtain ⟨e, _, rfl⟩ := List.mem_map.1 ha; exact wt_nonneg hN hq0 hxf e)
  have hdistS : ∀ i v, Nonempty (N.SPathBetween (N.src i) v) → N.dist x q i v ≤ S := by
    intro i v ⟨r⟩
    exact (dist_le i v r).trans (path_sum_le_total hN hq0 hxf r.1 r.2.1)
  refine ⟨fun i v => if Nonempty (N.SPathBetween (N.src i) v) then N.dist x q i v else S,
    ?_, ?_, ?_⟩
  · intro i v; dsimp only; split_ifs with h
    · exact hdist0 i v h
    · exact hS0
  · intro i e
    dsimp only
    by_cases ht : Nonempty (N.SPathBetween (N.src i) (N.tail e))
    · obtain ⟨hh, hle⟩ := dist_relax hN hq0 hxf i e ht
      rw [if_pos hh, if_pos ht]; linarith
    · rw [if_neg ht]
      have : (if Nonempty (N.SPathBetween (N.src i) (N.head e)) then N.dist x q i (N.head e)
          else S) ≤ S := by
        split_ifs with h
        · exact hdistS i _ h
        · exact le_rfl
      linarith [wt_nonneg hN hq0 hxf e]
  · intro i e hpos
    obtain ⟨p, hep, hp⟩ := used_of_ceFlow_pos hpos
    obtain ⟨ht, heq⟩ := dist_used hN hq0 hxf hwe i p e hp hep
    obtain ⟨hh, _⟩ := dist_relax hN hq0 hxf i e ht
    dsimp only
    rw [if_pos hh, if_pos ht, heq]
theorem mono_prod {f : ℝ → ℝ} (hf : StrictMonoOn f (Set.Ici 0)) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) : (f a - f b) * (b - a) ≤ 0 := by
  rcases lt_trichotomy a b with h | h | h
  · have := hf ha hb h; nlinarith
  · subst h; simp
  · have := hf hb ha h; nlinarith
theorem mono_prod_eq {f : ℝ → ℝ} (hf : StrictMonoOn f (Set.Ici 0)) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (h0 : (f a - f b) * (b - a) = 0) : a = b := by
  rcases lt_trichotomy a b with h | h | h
  · have := hf ha hb h
    have : (f a - f b) * (b - a) < 0 := mul_neg_of_neg_of_pos (by linarith) (by linarith)
    linarith
  · exact h
  · have := hf hb ha h
    have : (f a - f b) * (b - a) < 0 := mul_neg_of_pos_of_neg (by linarith) (by linarith)
    linarith
theorem sum_sigma_dem (hN : N.WellFormed) (x : N.PFlow) (hx : x ∈ (N.toInst hN).feasible)
    (F : Fin N.nI → ℝ) :
    ∑ ip : (Σ i : Fin N.nI, N.SPath i), x ip * F ip.1 = ∑ i, N.dem i * F i := by
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only
  rw [← Finset.sum_mul]
  congr 1
  exact hx.2 i
theorem uniq (hN : N.WellFormed) (q : ℝ) (hq0 : 0 ≤ q) (B : ℝ) (x : N.PFlow)
    (hx : x ∈ N.WEq hN q) (hG : N.Gx x ≤ B) (hcompl : 0 < q → N.Gx x = B)
    (X : Fin N.nI → Fin N.nE → ℝ) (P : Fin N.nI → Fin N.nV → ℝ) (L : Fin N.nE → ℝ) (Λ : ℝ)
    (hX : ∀ i e, 0 ≤ X i e) (hΛ : 0 ≤ Λ)
    (hcons : ∀ i v, ∑ e, cf N v e * X i e =
      N.dem i * ((if N.snk i = v then 1 else 0) - (if N.src i = v then 1 else 0)))
    (hL : ∀ e, L e = ∑ i, X i e)
    (hzero : ∀ i e, N.ceFlow x (i, e) = 0 → X i e = 0)
    (hdual : ∀ i e, P i (N.head e) - P i (N.tail e) ≤ N.travelCost e (L e) + Λ * N.ext e)
    (hdualeq : ∀ i e, 0 < N.ceFlow x (i, e) →
      P i (N.head e) - P i (N.tail e) = N.travelCost e (L e) + Λ * N.ext e)
    (hGL : ∑ e, N.ext e * L e ≤ B) (hGL' : 0 < q → ∑ e, N.ext e * L e = B)
    (hΛ0 : q = 0 → Λ = 0) :
    ∀ e, L e = N.load x e := by
  classical
  have hxf : x ∈ (N.toInst hN).feasible := hx.1
  have hx0 : ∀ ip, 0 ≤ x ip := hxf.1
  set ℓ := N.load x with hℓdef
  have hℓ0 : ∀ e, 0 ≤ ℓ e := fun e => Finset.sum_nonneg fun ip _ => by
    split_ifs; exacts [hx0 _, le_rfl]
  have hL0 : ∀ e, 0 ≤ L e := fun e => by rw [hL]; exact Finset.sum_nonneg fun i _ => hX i e
  set w : Fin N.nE → ℝ := fun e => N.travelCost e (L e) + Λ * N.ext e with hw
  have hA : ∑ e, w e * L e = ∑ i, N.dem i * (P i (N.snk i) - P i (N.src i)) := by
    have : ∑ e, w e * L e = ∑ i, ∑ e, (P i (N.head e) - P i (N.tail e)) * X i e := by
      simp_rw [hL, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun e _ => ?_
      by_cases h0 : N.ceFlow x (i, e) = 0
      · rw [hzero i e h0]; ring
      · have hpos : 0 < N.ceFlow x (i, e) :=
          lt_of_le_of_ne (ceFlow_nonneg hN hxf i e) (Ne.symm h0)
        rw [hdualeq i e hpos]
    rw [this]
    exact Finset.sum_congr rfl fun i _ => pot_identity _ _ _ _ _ (hcons i)
  have hB : ∑ i, N.dem i * (P i (N.snk i) - P i (N.src i)) ≤ ∑ e, w e * ℓ e := by
    rw [hℓdef, sum_load, ← sum_sigma_dem hN x hxf]
    refine Finset.sum_le_sum fun ip _ => mul_le_mul_of_nonneg_left ?_ (hx0 ip)
    rw [← telescope N (P ip.1) ip.2.1 _ _ ip.2.2.2.1]
    exact sum_map_le_sum_map _ _ _ fun e _ => hdual ip.1 e
  obtain ⟨π, -, hπ, hπeq⟩ := exists_pot hN hq0 x hx
  set ws : Fin N.nE → ℝ := fun e => N.edgeCost e q (ℓ e) with hws
  have hC : ∑ i, N.dem i * (π i (N.snk i) - π i (N.src i)) ≤ ∑ e, ws e * L e := by
    have : ∑ i, ∑ e, (π i (N.head e) - π i (N.tail e)) * X i e ≤ ∑ e, ws e * L e := by
      simp_rw [hL, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (hπ i e) (hX i e)
    refine le_trans (le_of_eq ?_) this
    exact (Finset.sum_congr rfl fun i _ => pot_identity _ _ _ _ _ (hcons i)).symm
  have hD : ∑ e, ws e * ℓ e = ∑ i, N.dem i * (π i (N.snk i) - π i (N.src i)) := by
    rw [hℓdef, sum_load, ← sum_sigma_dem hN x hxf]
    refine Finset.sum_congr rfl fun ip _ => ?_
    rcases (hx0 ip).lt_or_eq with hp | hp
    · congr 1
      rw [← telescope N (π ip.1) ip.2.1 _ _ ip.2.2.2.1]
      congr 1
      exact List.map_congr_left fun e he =>
        (hπeq ip.1 e (ceFlow_pos_of_used hN hxf (p := ip.2) hp he)).symm
    · rw [← hp]; ring
  have hGℓ : ∑ e, N.ext e * ℓ e ≤ B := by rw [hℓdef, ← Gx_eq]; exact hG
  have h1 : 0 ≤ ∑ e, N.travelCost e (L e) * (ℓ e - L e) := by
    have hsum : ∑ e, w e * (ℓ e - L e) =
        ∑ e, N.travelCost e (L e) * (ℓ e - L e) +
          Λ * (∑ e, N.ext e * ℓ e - ∑ e, N.ext e * L e) := by
      simp only [hw, add_mul, Finset.sum_add_distrib, mul_sub, Finset.sum_sub_distrib,
        Finset.mul_sum]
      ring_nf
    have hge : 0 ≤ ∑ e, w e * (ℓ e - L e) := by
      simp only [mul_sub, Finset.sum_sub_distrib]; linarith
    have : Λ * (∑ e, N.ext e * ℓ e - ∑ e, N.ext e * L e) ≤ 0 := by
      rcases hq0.lt_or_eq with hq | hq
      · exact mul_nonpos_of_nonneg_of_nonpos hΛ (by rw [hGL' hq]; linarith)
      · rw [hΛ0 hq.symm]; simp
    linarith
  have h2 : 0 ≤ ∑ e, N.travelCost e (ℓ e) * (L e - ℓ e) := by
    have hsum : ∑ e, ws e * (L e - ℓ e) =
        ∑ e, N.travelCost e (ℓ e) * (L e - ℓ e) +
          q * (∑ e, N.ext e * L e - ∑ e, N.ext e * ℓ e) := by
      simp only [hws, PANetwork.edgeCost, add_mul, Finset.sum_add_distrib, mul_sub,
        Finset.sum_sub_distrib, Finset.mul_sum]
      have hc : ∀ y, N.ext y * q * L y = q * N.ext y * L y := fun y => by ring
      simp only [hc]
      ring
    have hge : 0 ≤ ∑ e, ws e * (L e - ℓ e) := by
      simp only [mul_sub, Finset.sum_sub_distrib]; linarith
    have : q * (∑ e, N.ext e * L e - ∑ e, N.ext e * ℓ e) ≤ 0 := by
      rcases hq0.lt_or_eq with hq | hq
      · have hgx : ∑ e, N.ext e * ℓ e = B := by rw [hℓdef, ← Gx_eq]; exact hcompl hq
        exact mul_nonpos_of_nonneg_of_nonpos hq.le (by linarith)
      · rw [← hq]; simp
    linarith
  have hsum0 : 0 ≤ ∑ e, (N.travelCost e (L e) - N.travelCost e (ℓ e)) * (ℓ e - L e) := by
    have : ∑ e, (N.travelCost e (L e) - N.travelCost e (ℓ e)) * (ℓ e - L e) =
        ∑ e, N.travelCost e (L e) * (ℓ e - L e) + ∑ e, N.travelCost e (ℓ e) * (L e - ℓ e) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun e _ => by ring
    linarith
  have hterm : ∀ e, (N.travelCost e (L e) - N.travelCost e (ℓ e)) * (ℓ e - L e) ≤ 0 :=
    fun e => mono_prod (hN.2.2.2.2.2.2.2.1 e) (hL0 e) (hℓ0 e)
  have hall := (Finset.sum_eq_zero_iff_of_nonpos (fun e _ => hterm e)).1
    (le_antisymm (Finset.sum_nonpos fun e _ => hterm e) hsum0)
  intro e
  exact mono_prod_eq (hN.2.2.2.2.2.2.2.1 e) (hL0 e) (hℓ0 e) (hall e (Finset.mem_univ e))
end CPT2.DELTA
namespace CPT2.DELTA
open PANetwork
variable (D : RatNetwork)
abbrev Var := (Fin D.nI × Fin D.nE) ⊕ ((Fin D.nI × Fin D.nV) ⊕ (Fin D.nE ⊕ Unit))
def lin (fx : Fin D.nI → Fin D.nE → ℚ) (fp : Fin D.nI → Fin D.nV → ℚ) (fl : Fin D.nE → ℚ)
    (fl0 : ℚ) : Var D → ℚ :=
  Sum.elim (fun p => fx p.1 p.2) (Sum.elim (fun p => fp p.1 p.2) (Sum.elim fl (fun _ => fl0)))
def vX (z : Var D → ℝ) (i : Fin D.nI) (e : Fin D.nE) : ℝ := z (Sum.inl (i, e))
def vP (z : Var D → ℝ) (i : Fin D.nI) (v : Fin D.nV) : ℝ := z (Sum.inr (Sum.inl (i, v)))
def vL (z : Var D → ℝ) (e : Fin D.nE) : ℝ := z (Sum.inr (Sum.inr (Sum.inl e)))
def vLam (z : Var D → ℝ) : ℝ := z (Sum.inr (Sum.inr (Sum.inr ())))
theorem lin_eval (fx : Fin D.nI → Fin D.nE → ℚ) (fp : Fin D.nI → Fin D.nV → ℚ)
    (fl : Fin D.nE → ℚ) (fl0 : ℚ) (z : Var D → ℝ) :
    ∑ m, ((lin D fx fp fl fl0 m : ℚ) : ℝ) * z m =
      ∑ i, ∑ e, (fx i e : ℝ) * vX D z i e + ∑ i, ∑ v, (fp i v : ℝ) * vP D z i v +
        ∑ e, (fl e : ℝ) * vL D z e + (fl0 : ℝ) * vLam D z := by
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, lin, Sum.elim_inl, Sum.elim_inr,
    vX, vP, vL, vLam, Finset.univ_unique, Finset.sum_singleton]
  ring
def cfQ (v : Fin D.nV) (e : Fin D.nE) : ℚ :=
  (if D.head e = v then 1 else 0) - (if D.tail e = v then 1 else 0)
def negRow (r : (Var D → ℚ) × ℚ) : (Var D → ℚ) × ℚ := (fun m => -r.1 m, -r.2)
def zeroRow : (Var D → ℚ) × ℚ := (fun _ => 0, 0)
section Rows
variable (B : ℚ) (pc : Fin D.nE → Fin (D.K + 1)) (sup : Fin D.nI → Fin D.nE → Bool) (qpos : Bool)
def consR (i : Fin D.nI) (v : Fin D.nV) : (Var D → ℚ) × ℚ :=
  (lin D (fun i' e => if i' = i then cfQ D v e else 0) (fun _ _ => 0) (fun _ => 0) 0,
   D.dem i * ((if D.snk i = v then 1 else 0) - (if D.src i = v then 1 else 0)))
def ldefR (e : Fin D.nE) : (Var D → ℚ) × ℚ :=
  (lin D (fun _ e' => if e' = e then -1 else 0) (fun _ _ => 0) (fun e' => if e' = e then 1 else 0) 0, 0)
def zeroR (i : Fin D.nI) (e : Fin D.nE) : (Var D → ℚ) × ℚ :=
  (lin D (fun i' e' => if i' = i then (if e' = e then (if sup i e then 0 else 1) else 0) else 0)
    (fun _ _ => 0) (fun _ => 0) 0, 0)
def lowR (e : Fin D.nE) (k : Fin D.K) : (Var D → ℚ) × ℚ :=
  (lin D (fun _ _ => 0) (fun _ _ => 0)
    (fun e' => if e' = e then (if k.val + 1 = (pc e).val then -1 else 0) else 0) 0,
   if k.val + 1 = (pc e).val then -D.bp e k else 0)
def upR (e : Fin D.nE) (k : Fin D.K) : (Var D → ℚ) × ℚ :=
  (lin D (fun _ _ => 0) (fun _ _ => 0)
    (fun e' => if e' = e then (if k.val = (pc e).val then 1 else 0) else 0) 0,
   if k.val = (pc e).val then D.bp e k else 0)
def dualR (i : Fin D.nI) (e : Fin D.nE) : (Var D → ℚ) × ℚ :=
  (lin D (fun _ _ => 0) (fun i' v => if i' = i then cfQ D v e else 0)
    (fun e' => if e' = e then -D.slope e (pc e) else 0) (-D.ext e), D.offset e (pc e))
def dualRevR (i : Fin D.nI) (e : Fin D.nE) : (Var D → ℚ) × ℚ :=
  if sup i e then negRow D (dualR D pc i e) else zeroRow D
def gR : (Var D → ℚ) × ℚ := (lin D (fun _ _ => 0) (fun _ _ => 0) (fun e => D.ext e) 0, B)
def gRevR : (Var D → ℚ) × ℚ :=
  if qpos then negRow D (gR D B) else (lin D (fun _ _ => 0) (fun _ _ => 0) (fun _ => 0) 1, 0)
noncomputable def rows : List ((Var D → ℚ) × ℚ) :=
  ((Finset.univ : Finset (Fin D.nI × Fin D.nV)).toList.map (fun p => consR D p.1 p.2)) ++
  ((Finset.univ : Finset (Fin D.nI × Fin D.nV)).toList.map (fun p => negRow D (consR D p.1 p.2))) ++
  ((Finset.univ : Finset (Fin D.nE)).toList.map (fun e => ldefR D e)) ++
  ((Finset.univ : Finset (Fin D.nE)).toList.map (fun e => negRow D (ldefR D e))) ++
  ((Finset.univ : Finset (Fin D.nI × Fin D.nE)).toList.map (fun p => zeroR D sup p.1 p.2)) ++
  ((Finset.univ : Finset (Fin D.nE × Fin D.K)).toList.map (fun p => lowR D pc p.1 p.2)) ++
  ((Finset.univ : Finset (Fin D.nE × Fin D.K)).toList.map (fun p => upR D pc p.1 p.2)) ++
  ((Finset.univ : Finset (Fin D.nI × Fin D.nE)).toList.map (fun p => dualR D pc p.1 p.2)) ++
  ((Finset.univ : Finset (Fin D.nI × Fin D.nE)).toList.map (fun p => dualRevR D pc sup p.1 p.2)) ++
  [gR D B, gRevR D B qpos]
theorem mem_rows (r : (Var D → ℚ) × ℚ) :
    r ∈ rows D B pc sup qpos ↔
      (∃ i v, r = consR D i v) ∨ (∃ i v, r = negRow D (consR D i v)) ∨ (∃ e, r = ldefR D e) ∨
      (∃ e, r = negRow D (ldefR D e)) ∨ (∃ i e, r = zeroR D sup i e) ∨
      (∃ e k, r = lowR D pc e k) ∨ (∃ e k, r = upR D pc e k) ∨ (∃ i e, r = dualR D pc i e) ∨
      (∃ i e, r = dualRevR D pc sup i e) ∨ r = gR D B ∨ r = gRevR D B qpos := by
  simp only [rows, List.mem_append, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and,
    Prod.exists, List.mem_cons, List.mem_nil_iff, or_false, or_assoc]
  constructor
  · rintro (⟨i, v, h⟩ | ⟨i, v, h⟩ | ⟨e, h⟩ | ⟨e, h⟩ | ⟨i, v, h⟩ | ⟨i, v, h⟩ | ⟨i, v, h⟩ |
      ⟨i, v, h⟩ | ⟨i, v, h⟩ | h | h)
    · exact Or.inl ⟨i, v, h.symm⟩
    · exact Or.inr (Or.inl ⟨i, v, h.symm⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨e, h.symm⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨e, h.symm⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, v, h.symm⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, v, h.symm⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, v, h.symm⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, v, h.symm⟩)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨i, v, h.symm⟩))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl h)))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr h)))))))))
  · rintro (⟨i, v, h⟩ | ⟨i, v, h⟩ | ⟨e, h⟩ | ⟨e, h⟩ | ⟨i, v, h⟩ | ⟨i, v, h⟩ | ⟨i, v, h⟩ |
      ⟨i, v, h⟩ | ⟨i, v, h⟩ | h | h)
    · exact Or.inl ⟨i, v, h.symm⟩
    · exact Or.inr (Or.inl ⟨i, v, h.symm⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨e, h.symm⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨e, h.symm⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, v, h.symm⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, v, h.symm⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, v, h.symm⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, v, h.symm⟩)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨i, v, h.symm⟩))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl h)))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr h)))))))))
end Rows
def holds (z : Var D → ℝ) (r : (Var D → ℚ) × ℚ) : Prop :=
  ∑ m, ((r.1 m : ℚ) : ℝ) * z m ≤ ((r.2 : ℚ) : ℝ)
theorem holds_neg (z : Var D → ℝ) (r : (Var D → ℚ) × ℚ) :
    holds D z (negRow D r) ↔ ((r.2 : ℚ) : ℝ) ≤ ∑ m, ((r.1 m : ℚ) : ℝ) * z m := by
  simp only [holds, negRow, Rat.cast_neg, neg_mul, Finset.sum_neg_distrib, neg_le_neg_iff]
theorem holds_zero (z : Var D → ℝ) : holds D z (zeroRow D) := by simp [holds, zeroRow]
end CPT2.DELTA
namespace CPT2.DELTA
open PANetwork
variable (D : RatNetwork)
theorem castIte (c : Prop) [Decidable c] (a b : ℚ) :
    (((if c then a else b : ℚ)) : ℝ) = if c then (a : ℝ) else (b : ℝ) := by
  split_ifs <;> rfl
theorem cf_cast (v : Fin D.nV) (e : Fin D.nE) : ((cfQ D v e : ℚ) : ℝ) = cf D.toPANetwork v e := by
  simp only [cfQ, cf]; push_cast; split_ifs <;> simp_all [RatNetwork.toPANetwork]
section Eval
variable (B : ℚ) (pc : Fin D.nE → Fin (D.K + 1)) (sup : Fin D.nI → Fin D.nE → Bool) (qpos : Bool)
  (z : Var D → ℝ)
theorem ev_cons (i : Fin D.nI) (v : Fin D.nV) :
    ∑ m, (((consR D i v).1 m : ℚ) : ℝ) * z m = ∑ e, cf D.toPANetwork v e * vX D z i e := by
  simp only [consR]; rw [lin_eval]
  simp only [castIte, ite_mul, zero_mul, Rat.cast_zero, Finset.sum_const_zero, add_zero, cf_cast]
  rw [Finset.sum_eq_single i (fun b _ hb => by simp [hb]) (by simp)]
  simp only [if_true]
  rfl
theorem rhs_cons (i : Fin D.nI) (v : Fin D.nV) :
    (((consR D i v).2 : ℚ) : ℝ) = (D.dem i : ℝ) *
      ((if D.snk i = v then 1 else 0) - (if D.src i = v then 1 else 0)) := by
  simp only [consR]; push_cast; simp only [castIte, Rat.cast_one, Rat.cast_zero]
theorem ev_ldef (e : Fin D.nE) :
    ∑ m, (((ldefR D e).1 m : ℚ) : ℝ) * z m = vL D z e - ∑ i, vX D z i e := by
  simp only [ldefR]; rw [lin_eval]
  simp [castIte, ite_mul, Finset.sum_ite_eq']
  ring
theorem ev_zero (i : Fin D.nI) (e : Fin D.nE) :
    ∑ m, (((zeroR D sup i e).1 m : ℚ) : ℝ) * z m = if sup i e then 0 else vX D z i e := by
  simp only [zeroR]; rw [lin_eval]
  cases sup i e <;> simp [castIte, ite_mul, Finset.sum_ite_eq']
theorem ev_low (e : Fin D.nE) (k : Fin D.K) :
    holds D z (lowR D pc e k) ↔ (k.val + 1 = (pc e).val → (D.bp e k : ℝ) ≤ vL D z e) := by
  simp only [holds, lowR]; rw [lin_eval]
  by_cases h : k.val + 1 = (pc e).val
  · simp [h, castIte, ite_mul, Finset.sum_ite_eq']
  · simp [h, castIte]
theorem ev_up (e : Fin D.nE) (k : Fin D.K) :
    holds D z (upR D pc e k) ↔ (k.val = (pc e).val → vL D z e ≤ (D.bp e k : ℝ)) := by
  simp only [holds, upR]; rw [lin_eval]
  by_cases h : k.val = (pc e).val
  · simp [h, castIte, ite_mul, Finset.sum_ite_eq']
  · simp [h, castIte]
theorem ev_dual (i : Fin D.nI) (e : Fin D.nE) :
    ∑ m, (((dualR D pc i e).1 m : ℚ) : ℝ) * z m =
      (vP D z i (D.head e) - vP D z i (D.tail e)) - (D.slope e (pc e) : ℝ) * vL D z e -
        (D.ext e : ℝ) * vLam D z := by
  simp only [dualR]; rw [lin_eval]
  simp [castIte, ite_mul, Finset.sum_ite_eq', cfQ, sub_mul, Finset.sum_sub_distrib]
  ring
theorem ev_g : ∑ m, (((gR D B).1 m : ℚ) : ℝ) * z m = ∑ e, (D.ext e : ℝ) * vL D z e := by
  simp only [gR]; rw [lin_eval]
  simp
theorem ev_lam : ∑ m, (((lin D (fun _ _ => 0) (fun _ _ => 0) (fun _ => 0) 1) m : ℚ) : ℝ) * z m =
    vLam D z := by
  rw [lin_eval]; simp
end Eval
end CPT2.DELTA
namespace CPT2.DELTA
open PANetwork CPT2.DELTA.L53
variable (D : RatNetwork)
noncomputable def pcOf (x : D.toPANetwork.PFlow) (e : Fin D.nE) : Fin (D.K + 1) :=
  D.toPANetwork.piece e (D.toPANetwork.load x e)
noncomputable def supOf (x : D.toPANetwork.PFlow) (i : Fin D.nI) (e : Fin D.nE) : Bool := by
  classical
  exact decide (0 < D.toPANetwork.ceFlow x (i, e))
theorem supOf_iff (x : D.toPANetwork.PFlow) (i : Fin D.nI) (e : Fin D.nE) :
    supOf D x i e = true ↔ 0 < D.toPANetwork.ceFlow x (i, e) := by
  classical
  simp [supOf]
noncomputable def qposOf (q : ℝ) : Bool := by
  classical
  exact decide (0 < q)
theorem qposOf_iff (q : ℝ) : qposOf q = true ↔ 0 < q := by
  classical
  simp [qposOf]
noncomputable def z0 (x : D.toPANetwork.PFlow) (π : Fin D.nI → Fin D.nV → ℝ) (q : ℝ) : Var D → ℝ :=
  Sum.elim (fun p => D.toPANetwork.ceFlow x p)
    (Sum.elim (fun p => π p.1 p.2) (Sum.elim (fun e => D.toPANetwork.load x e) (fun _ => q)))
theorem real_mem (hD : D.toPANetwork.WellFormed) (B : ℚ) (q : ℝ) (hq0 : 0 ≤ q)
    (x : D.toPANetwork.PFlow) (hx : x ∈ D.toPANetwork.WEq hD q) (hG : D.toPANetwork.Gx x ≤ B)
    (hcompl : 0 < q → D.toPANetwork.Gx x = B)
    (π : Fin D.nI → Fin D.nV → ℝ)
    (hπ : ∀ i e, π i (D.toPANetwork.head e) - π i (D.toPANetwork.tail e) ≤
      D.toPANetwork.edgeCost e q (D.toPANetwork.load x e))
    (hπeq : ∀ i e, 0 < D.toPANetwork.ceFlow x (i, e) →
      π i (D.toPANetwork.head e) - π i (D.toPANetwork.tail e) =
        D.toPANetwork.edgeCost e q (D.toPANetwork.load x e)) :
    ∀ r ∈ rows D B (pcOf D x) (supOf D x) (qposOf q), holds D (z0 D x π q) r := by
  have hxf : x ∈ (D.toPANetwork.toInst hD).feasible := hx.1
  intro r hr
  rw [mem_rows] at hr
  rcases hr with ⟨i, v, rfl⟩ | ⟨i, v, rfl⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨i, e, rfl⟩ | ⟨e, k, rfl⟩ |
    ⟨e, k, rfl⟩ | ⟨i, e, rfl⟩ | ⟨i, e, rfl⟩ | rfl | rfl
  · simp only [holds]; rw [ev_cons, rhs_cons]
    exact le_of_eq (ceFlow_cons hD x hxf i v)
  · rw [holds_neg, ev_cons, rhs_cons]
    exact le_of_eq (ceFlow_cons hD x hxf i v).symm
  · simp only [holds]; rw [ev_ldef]
    simp only [ldefR, vL, vX, z0, Sum.elim_inl, Sum.elim_inr, Rat.cast_zero]
    exact sub_nonpos.2 (le_of_eq (load_eq_sum_ceFlow (N := D.toPANetwork) x e))
  · rw [holds_neg, ev_ldef]
    simp only [ldefR, vL, vX, z0, Sum.elim_inl, Sum.elim_inr, Rat.cast_zero]
    exact sub_nonneg.2 (le_of_eq (load_eq_sum_ceFlow (N := D.toPANetwork) x e).symm)
  · simp only [holds]; rw [ev_zero]
    cases h : supOf D x i e
    · have : ¬ 0 < D.toPANetwork.ceFlow x (i, e) := by rw [← supOf_iff]; simp [h]
      simp only [zeroR, Bool.false_eq_true, if_false, vX, z0, Sum.elim_inl, Rat.cast_zero]
      exact not_lt.1 this
    · simp [zeroR]
  · rw [ev_low]
    intro hk
    exact (piece_bounds hD e _).1 k hk
  · rw [ev_up]
    intro hk
    exact ((piece_bounds hD e _).2 k hk).le
  · simp only [holds]; rw [ev_dual]
    have := hπ i e
    simp only [PANetwork.edgeCost, PANetwork.travelCost] at this
    simp only [vP, vL, vLam, z0, Sum.elim_inl, Sum.elim_inr, pcOf]
    change _ ≤ ((D.offset e (D.toPANetwork.piece e (D.toPANetwork.load x e)) : ℚ) : ℝ)
    change _ ≤ D.toPANetwork.slope e _ * _ + D.toPANetwork.offset e _ + D.toPANetwork.ext e * q
      at this
    simp only [RatNetwork.toPANetwork] at this ⊢
    linarith
  · simp only [dualRevR]
    cases h : supOf D x i e
    · exact holds_zero D _
    · simp only [if_true]
      rw [holds_neg, ev_dual]
      have := hπeq i e ((supOf_iff D x i e).1 h)
      simp only [PANetwork.edgeCost, PANetwork.travelCost] at this
      simp only [vP, vL, vLam, z0, Sum.elim_inl, Sum.elim_inr, pcOf]
      change ((D.offset e (D.toPANetwork.piece e (D.toPANetwork.load x e)) : ℚ) : ℝ) ≤ _
      change _ = D.toPANetwork.slope e _ * _ + D.toPANetwork.offset e _ + D.toPANetwork.ext e * q
        at this
      simp only [RatNetwork.toPANetwork] at this ⊢
      linarith
  · simp only [holds]; rw [ev_g]
    have := Gx_eq (N := D.toPANetwork) x
    simp only [vL, z0, Sum.elim_inr, Sum.elim_inl]
    change _ ≤ ((B : ℚ) : ℝ)
    exact this.symm.trans_le hG
  · simp only [gRevR]
    cases h : qposOf q
    · simp only [Bool.false_eq_true, if_false, holds]
      rw [ev_lam]
      have : ¬ 0 < q := by rw [← qposOf_iff]; simp [h]
      simp only [vLam, z0, Sum.elim_inr, Rat.cast_zero]
      linarith
    · simp only [if_true]
      rw [holds_neg, ev_g]
      have := Gx_eq (N := D.toPANetwork) x
      simp only [vL, z0, Sum.elim_inr, Sum.elim_inl]
      show ((B : ℚ) : ℝ) ≤ _
      exact le_of_eq ((hcompl ((qposOf_iff q).1 h)).symm.trans this)
end CPT2.DELTA
namespace CPT2.DELTA
open PANetwork CPT2.DELTA.L53
variable (D : RatNetwork)
theorem extract (hD : D.toPANetwork.WellFormed) (B : ℚ) (q : ℝ) (hq0 : 0 ≤ q)
    (x : D.toPANetwork.PFlow) (hx : x ∈ D.toPANetwork.WEq hD q) (hG : D.toPANetwork.Gx x ≤ B)
    (hcompl : 0 < q → D.toPANetwork.Gx x = B)
    (z : Var D → ℝ) (hz0 : ∀ m, 0 ≤ z m)
    (hz : ∀ r ∈ rows D B (pcOf D x) (supOf D x) (qposOf q), holds D z r) :
    ∀ e, vL D z e = D.toPANetwork.load x e := by
  have M := fun r => (mem_rows D B (pcOf D x) (supOf D x) (qposOf q) r).2
  have htc : ∀ e : Fin D.nE, D.toPANetwork.travelCost e (vL D z e) =
      D.toPANetwork.slope e (pcOf D x e) * vL D z e + D.toPANetwork.offset e (pcOf D x e) := by
    intro e
    have hlo : ∀ k : Fin D.K, k.val + 1 = (pcOf D x e).val → (D.bp e k : ℝ) ≤ vL D z e :=
      fun k => (ev_low D (pcOf D x) z e k).1 (hz _ (M _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e, k, rfl⟩))))))))
    have hhi : ∀ k : Fin D.K, k.val = (pcOf D x e).val → vL D z e ≤ (D.bp e k : ℝ) :=
      fun k => (ev_up D (pcOf D x) z e k).1 (hz _ (M _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e, k, rfl⟩)))))))))
    exact travelCost_on_part hD e (pcOf D x e) (vL D z e) (hz0 _) hlo hhi
  refine uniq (N := D.toPANetwork) hD q hq0 (B : ℝ) x hx hG hcompl (vX D z) (vP D z) (vL D z)
    (vLam D z) (fun i e => hz0 _) (hz0 _) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro (i : Fin D.nI) (v : Fin D.nV)
    have h1 := hz _ (M _ (Or.inl ⟨i, v, rfl⟩))
    have h2 := hz _ (M _ (Or.inr (Or.inl ⟨i, v, rfl⟩)))
    simp only [holds] at h1
    rw [holds_neg] at h2
    rw [ev_cons, rhs_cons] at h1 h2
    exact le_antisymm h1 h2
  · intro (e : Fin D.nE)
    have h1 := hz _ (M _ (Or.inr (Or.inr (Or.inl ⟨e, rfl⟩))))
    have h2 := hz _ (M _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨e, rfl⟩)))))
    simp only [holds] at h1
    rw [holds_neg] at h2
    rw [ev_ldef] at h1 h2
    simp only [ldefR, Rat.cast_zero] at h1 h2
    exact le_antisymm (sub_nonpos.1 h1) (sub_nonneg.1 h2)
  · intro (i : Fin D.nI) (e : Fin D.nE) he
    have h1 := hz _ (M _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, e, rfl⟩))))))
    simp only [holds] at h1
    rw [ev_zero] at h1
    have hs : supOf D x i e = false := by
      cases h : supOf D x i e
      · rfl
      · rw [supOf_iff] at h; rw [he] at h; exact absurd h (lt_irrefl 0)
    simp only [hs, Bool.false_eq_true, if_false, zeroR, Rat.cast_zero] at h1
    exact le_antisymm h1 (hz0 _)
  · intro (i : Fin D.nI) (e : Fin D.nE)
    have h1 := hz _ (M _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, e, rfl⟩)))))))))
    simp only [holds] at h1
    rw [ev_dual] at h1
    rw [htc e]
    simp only [dualR] at h1
    simp only [RatNetwork.toPANetwork] at h1 ⊢
    linarith
  · intro (i : Fin D.nI) (e : Fin D.nE) hpos
    have hs : supOf D x i e = true := (supOf_iff D x i e).2 hpos
    have h1 := hz _ (M _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, e, rfl⟩)))))))))
    have h2 := hz _ (M _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, e, rfl⟩))))))))))
    simp only [holds] at h1
    rw [ev_dual] at h1
    simp only [dualRevR, hs, if_true] at h2
    rw [holds_neg, ev_dual] at h2
    rw [htc e]
    simp only [dualR] at h1 h2
    simp only [RatNetwork.toPANetwork] at h1 h2 ⊢
    linarith
  · have h1 := hz _ (M _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
    simp only [holds] at h1
    rw [ev_g] at h1
    simp only [gR] at h1
    exact h1
  · intro hpos
    have hs : qposOf q = true := (qposOf_iff q).2 hpos
    have h1 := hz _ (M _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
    have h2 := hz _ (M _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))))))
    simp only [holds] at h1
    rw [ev_g] at h1
    simp only [gRevR, hs, if_true] at h2
    rw [holds_neg, ev_g] at h2
    simp only [gR] at h1 h2
    exact le_antisymm h1 h2
  · intro hq
    have hs : qposOf q = false := by
      cases h : qposOf q
      · rfl
      · rw [qposOf_iff] at h; rw [hq] at h; exact absurd h (lt_irrefl 0)
    have h2 := hz _ (M _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))))))
    simp only [gRevR, hs, Bool.false_eq_true, if_false, holds] at h2
    rw [ev_lam] at h2
    simp only [Rat.cast_zero] at h2
    exact le_antisymm h2 (hz0 _)
end CPT2.DELTA
namespace CPT2.DELTA
variable (D : RatNetwork)
def Sm (P : ℚ → Prop) (q : ℚ) : Prop := q = 0 ∨ q = 1 ∨ q = -1 ∨ P q ∨ P (-q)
theorem Sm_neg {P : ℚ → Prop} {q : ℚ} (h : Sm P q) : Sm P (-q) := by
  rcases h with h | h | h | h | h
  · left; simp [h]
  · right; right; left; simp [h]
  · right; left; simp [h]
  · right; right; right; right; simpa using h
  · right; right; right; left; exact h
theorem Sm_zero {P : ℚ → Prop} : Sm P 0 := Or.inl rfl
theorem Sm_one {P : ℚ → Prop} : Sm P 1 := Or.inr (Or.inl rfl)
theorem Sm_of {P : ℚ → Prop} {q : ℚ} (h : P q) : Sm P q := Or.inr (Or.inr (Or.inr (Or.inl h)))
theorem Sm_ite {P : ℚ → Prop} (c : Prop) [Decidable c] {a b : ℚ} (ha : Sm P a) (hb : Sm P b) :
    Sm P (if c then a else b) := by split_ifs; exacts [ha, hb]
theorem Sm_lin {P : ℚ → Prop} (fx : Fin D.nI → Fin D.nE → ℚ) (fp : Fin D.nI → Fin D.nV → ℚ)
    (fl : Fin D.nE → ℚ) (fl0 : ℚ) (hx : ∀ i e, Sm P (fx i e)) (hp : ∀ i v, Sm P (fp i v))
    (hl : ∀ e, Sm P (fl e)) (h0 : Sm P fl0) (m : Var D) : Sm P (lin D fx fp fl fl0 m) := by
  rcases m with ⟨i, e⟩ | ⟨i, v⟩ | e | u
  · exact hx i e
  · exact hp i v
  · exact hl e
  · exact h0
theorem Sm_cfQ {P : ℚ → Prop} (v : Fin D.nV) (e : Fin D.nE) : Sm P (cfQ D v e) := by
  simp only [cfQ]
  split_ifs
  · simpa using (Sm_zero (P := P))
  · simpa using (Sm_one (P := P))
  · simpa using Sm_neg (Sm_one (P := P))
  · simpa using (Sm_zero (P := P))
theorem rows_small (B : ℚ) (pc : Fin D.nE → Fin (D.K + 1)) (sup : Fin D.nI → Fin D.nE → Bool)
    (qpos : Bool) (P : ℚ → Prop)
    (hbp : ∀ e k, P (D.bp e k)) (hsl : ∀ e k, P (D.slope e k)) (hof : ∀ e k, P (D.offset e k))
    (hg : ∀ e, P (D.ext e)) (hdem : ∀ i, P (D.dem i)) (hB : P B) :
    ∀ r ∈ rows D B pc sup qpos, (∀ m, Sm P (r.1 m)) ∧ Sm P r.2 := by
  have hz : Sm P 0 := Sm_zero
  have h1 : Sm P 1 := Sm_one
  have hm1 : Sm P (-1) := Sm_neg Sm_one
  have hneg : ∀ r : (Var D → ℚ) × ℚ, ((∀ m, Sm P (r.1 m)) ∧ Sm P r.2) →
      (∀ m, Sm P ((negRow D r).1 m)) ∧ Sm P (negRow D r).2 :=
    fun r h => ⟨fun m => Sm_neg (h.1 m), Sm_neg h.2⟩
  have hcons : ∀ i v, (∀ m, Sm P ((consR D i v).1 m)) ∧ Sm P (consR D i v).2 := by
    intro i v
    dsimp only [consR]
    refine ⟨fun m => Sm_lin D _ _ _ _ ?_ ?_ ?_ ?_ m, ?_⟩ <;> ((try intros) <;> (try split_ifs) <;> first | exact hz | exact h1 | exact hm1 | exact Sm_cfQ D _ _ | exact Sm_of (hsl _ _) | exact Sm_neg (Sm_of (hsl _ _)) | exact Sm_of (hof _ _) | exact Sm_of (hg _) | exact Sm_neg (Sm_of (hg _)) | exact Sm_of (hbp _ _) | exact Sm_neg (Sm_of (hbp _ _)) | exact Sm_of hB | (simpa using hz) | (simpa using Sm_of (hdem _)) | (simpa using Sm_neg (Sm_of (hdem _))))
  have hldef : ∀ e, (∀ m, Sm P ((ldefR D e).1 m)) ∧ Sm P (ldefR D e).2 := by
    intro e
    dsimp only [ldefR]
    refine ⟨fun m => Sm_lin D _ _ _ _ ?_ ?_ ?_ ?_ m, ?_⟩ <;> ((try intros) <;> (try split_ifs) <;> first | exact hz | exact h1 | exact hm1 | exact Sm_cfQ D _ _ | exact Sm_of (hsl _ _) | exact Sm_neg (Sm_of (hsl _ _)) | exact Sm_of (hof _ _) | exact Sm_of (hg _) | exact Sm_neg (Sm_of (hg _)) | exact Sm_of (hbp _ _) | exact Sm_neg (Sm_of (hbp _ _)) | exact Sm_of hB | (simpa using hz) | (simpa using Sm_of (hdem _)) | (simpa using Sm_neg (Sm_of (hdem _))))
  have hdual : ∀ i e, (∀ m, Sm P ((dualR D pc i e).1 m)) ∧ Sm P (dualR D pc i e).2 := by
    intro i e
    dsimp only [dualR]
    refine ⟨fun m => Sm_lin D _ _ _ _ ?_ ?_ ?_ ?_ m, ?_⟩ <;> ((try intros) <;> (try split_ifs) <;> first | exact hz | exact h1 | exact hm1 | exact Sm_cfQ D _ _ | exact Sm_of (hsl _ _) | exact Sm_neg (Sm_of (hsl _ _)) | exact Sm_of (hof _ _) | exact Sm_of (hg _) | exact Sm_neg (Sm_of (hg _)) | exact Sm_of (hbp _ _) | exact Sm_neg (Sm_of (hbp _ _)) | exact Sm_of hB | (simpa using hz) | (simpa using Sm_of (hdem _)) | (simpa using Sm_neg (Sm_of (hdem _))))
  have hgR : (∀ m, Sm P ((gR D B).1 m)) ∧ Sm P (gR D B).2 := by
    dsimp only [gR]
    refine ⟨fun m => Sm_lin D _ _ _ _ ?_ ?_ ?_ ?_ m, ?_⟩ <;> ((try intros) <;> (try split_ifs) <;> first | exact hz | exact h1 | exact hm1 | exact Sm_cfQ D _ _ | exact Sm_of (hsl _ _) | exact Sm_neg (Sm_of (hsl _ _)) | exact Sm_of (hof _ _) | exact Sm_of (hg _) | exact Sm_neg (Sm_of (hg _)) | exact Sm_of (hbp _ _) | exact Sm_neg (Sm_of (hbp _ _)) | exact Sm_of hB | (simpa using hz) | (simpa using Sm_of (hdem _)) | (simpa using Sm_neg (Sm_of (hdem _))))
  intro r hr
  rw [mem_rows] at hr
  rcases hr with ⟨i, v, rfl⟩ | ⟨i, v, rfl⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨i, e, rfl⟩ | ⟨e, k, rfl⟩ |
    ⟨e, k, rfl⟩ | ⟨i, e, rfl⟩ | ⟨i, e, rfl⟩ | rfl | rfl
  · exact hcons i v
  · exact hneg _ (hcons i v)
  · exact hldef e
  · exact hneg _ (hldef e)
  · dsimp only [zeroR]
    refine ⟨fun m => Sm_lin D _ _ _ _ ?_ ?_ ?_ ?_ m, ?_⟩ <;> ((try intros) <;> (try split_ifs) <;> first | exact hz | exact h1 | exact hm1 | exact Sm_cfQ D _ _ | exact Sm_of (hsl _ _) | exact Sm_neg (Sm_of (hsl _ _)) | exact Sm_of (hof _ _) | exact Sm_of (hg _) | exact Sm_neg (Sm_of (hg _)) | exact Sm_of (hbp _ _) | exact Sm_neg (Sm_of (hbp _ _)) | exact Sm_of hB | (simpa using hz) | (simpa using Sm_of (hdem _)) | (simpa using Sm_neg (Sm_of (hdem _))))
  · dsimp only [lowR]
    refine ⟨fun m => Sm_lin D _ _ _ _ ?_ ?_ ?_ ?_ m, ?_⟩ <;> ((try intros) <;> (try split_ifs) <;> first | exact hz | exact h1 | exact hm1 | exact Sm_cfQ D _ _ | exact Sm_of (hsl _ _) | exact Sm_neg (Sm_of (hsl _ _)) | exact Sm_of (hof _ _) | exact Sm_of (hg _) | exact Sm_neg (Sm_of (hg _)) | exact Sm_of (hbp _ _) | exact Sm_neg (Sm_of (hbp _ _)) | exact Sm_of hB | (simpa using hz) | (simpa using Sm_of (hdem _)) | (simpa using Sm_neg (Sm_of (hdem _))))
  · dsimp only [upR]
    refine ⟨fun m => Sm_lin D _ _ _ _ ?_ ?_ ?_ ?_ m, ?_⟩ <;> ((try intros) <;> (try split_ifs) <;> first | exact hz | exact h1 | exact hm1 | exact Sm_cfQ D _ _ | exact Sm_of (hsl _ _) | exact Sm_neg (Sm_of (hsl _ _)) | exact Sm_of (hof _ _) | exact Sm_of (hg _) | exact Sm_neg (Sm_of (hg _)) | exact Sm_of (hbp _ _) | exact Sm_neg (Sm_of (hbp _ _)) | exact Sm_of hB | (simpa using hz) | (simpa using Sm_of (hdem _)) | (simpa using Sm_neg (Sm_of (hdem _))))
  · exact hdual i e
  · simp only [dualRevR]
    split_ifs
    · exact hneg _ (hdual i e)
    · exact ⟨fun _ => hz, hz⟩
  · exact hgR
  · simp only [gRevR]
    split_ifs
    · exact hneg _ hgR
    · dsimp only
      refine ⟨fun m => Sm_lin D _ _ _ _ ?_ ?_ ?_ ?_ m, ?_⟩ <;> ((try intros) <;> (try split_ifs) <;> first | exact hz | exact h1 | exact hm1 | exact Sm_cfQ D _ _ | exact Sm_of (hsl _ _) | exact Sm_neg (Sm_of (hsl _ _)) | exact Sm_of (hof _ _) | exact Sm_of (hg _) | exact Sm_neg (Sm_of (hg _)) | exact Sm_of (hbp _ _) | exact Sm_neg (Sm_of (hbp _ _)) | exact Sm_of hB | (simpa using hz) | (simpa using Sm_of (hdem _)) | (simpa using Sm_neg (Sm_of (hdem _))))
end CPT2.DELTA
namespace CPT2.DELTA
def LL (I : Inp) : List ℚ :=
  I.E.flatMap (fun e => e.bp ++ e.sl ++ e.of ++ [e.g]) ++ I.C.map Comm.dem ++ [I.B]
theorem sIn_eq (I : Inp) : sIn I = ((LL I).map (fun q => q.num.natAbs.size + q.den.size)).sum := rfl
theorem prod_le_pow (l : List ℚ) :
    (l.map (fun q => q.den * (q.num.natAbs + 1))).prod ≤
      2 ^ (l.map (fun q => q.num.natAbs.size + q.den.size)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, pow_add]
    have h1 : a.den ≤ 2 ^ a.den.size := (Nat.lt_size_self _).le
    have h2 : a.num.natAbs + 1 ≤ 2 ^ a.num.natAbs.size := Nat.lt_size_self _
    calc a.den * (a.num.natAbs + 1) * (l.map (fun q => q.den * (q.num.natAbs + 1))).prod
        ≤ (2 ^ a.den.size * 2 ^ a.num.natAbs.size) *
            2 ^ (l.map (fun q => q.num.natAbs.size + q.den.size)).sum :=
          Nat.mul_le_mul (Nat.mul_le_mul h1 h2) ih
      _ = _ := by ring
def Dd (l : List ℚ) : ℕ := (l.map (fun q => q.den)).prod
def Mn (l : List ℚ) : ℕ := (l.map (fun q => q.num.natAbs + 1)).prod
def Hh (l : List ℚ) : ℕ := (l.map (fun q => q.den * (q.num.natAbs + 1))).prod
theorem Hh_eq (l : List ℚ) : Hh l = Dd l * Mn l := by
  simp only [Hh, Dd, Mn]; rw [List.prod_map_mul]
theorem Dd_pos (l : List ℚ) : 0 < Dd l := by
  simp only [Dd]
  rw [List.prod_pos_iff_forall_pos_nat]
  intro a ha
  obtain ⟨q, -, rfl⟩ := List.mem_map.1 ha
  exact q.den_pos
theorem Mn_pos (l : List ℚ) : 0 < Mn l := by
  simp only [Mn]
  rw [List.prod_pos_iff_forall_pos_nat]
  intro a ha
  obtain ⟨q, -, rfl⟩ := List.mem_map.1 ha
  omega
theorem good_mem (l : List ℚ) (q : ℚ) (hq : q ∈ l) :
    ∃ k : ℤ, ((Dd l : ℕ) : ℚ) * q = k ∧ |k| ≤ (Hh l : ℕ) := by
  have hdvd : q.den ∣ Dd l := List.dvd_prod (List.mem_map_of_mem hq)
  obtain ⟨c, hc⟩ := hdvd
  have hmn : q.num.natAbs + 1 ≤ Mn l :=
    Nat.le_of_dvd (Mn_pos l) (List.dvd_prod (List.mem_map_of_mem (f := fun q : ℚ => q.num.natAbs + 1) hq))
  refine ⟨(c : ℤ) * q.num, ?_, ?_⟩
  · rw [hc]; push_cast
    rw [mul_comm (q.den : ℚ) c, mul_assoc, mul_comm (q.den : ℚ) q, Rat.mul_den_eq_num]
  · have hcD : c ≤ Dd l := by
      rw [hc]; exact Nat.le_mul_of_pos_left c q.den_pos
    rw [abs_mul, Nat.abs_cast, Int.abs_eq_natAbs, Hh_eq]
    have : c * q.num.natAbs ≤ Dd l * Mn l := Nat.mul_le_mul hcD (by omega)
    exact_mod_cast this
theorem good_of_Sm (l : List ℚ) (q : ℚ) (hq : Sm (· ∈ l) q) :
    ∃ k : ℤ, ((Dd l : ℕ) : ℚ) * q = k ∧ |k| ≤ (Hh l : ℕ) := by
  have hDH : Dd l ≤ Hh l := by
    rw [Hh_eq]; exact Nat.le_mul_of_pos_right _ (Mn_pos l)
  rcases hq with h | h | h | h | h
  · exact ⟨0, by simp [h], by simp⟩
  · exact ⟨(Dd l : ℤ), by simp [h], by rw [Nat.abs_cast]; exact_mod_cast hDH⟩
  · exact ⟨-(Dd l : ℤ), by simp [h], by rw [abs_neg, Nat.abs_cast]; exact_mod_cast hDH⟩
  · exact good_mem l q h
  · obtain ⟨k, hk, hkH⟩ := good_mem l (-q) h
    exact ⟨-k, by push_cast; rw [← hk]; ring, by rw [abs_neg]; exact hkH⟩
theorem size_Hh (I : Inp) : (Hh (LL I)).size ≤ sIn I + 1 := by
  rw [Nat.size_le, sIn_eq, pow_succ]
  have := prod_le_pow (LL I)
  simp only [Hh]
  have h2 : 0 < 2 ^ ((LL I).map (fun q => q.num.natAbs.size + q.den.size)).sum := by positivity
  omega
end CPT2.DELTA
namespace CPT2.DELTA
open CarbonPricingTraffic
variable (D : RatNetwork)
theorem mem_edge (B : ℚ) (e : Fin D.nE) (q : ℚ)
    (hq : q ∈ List.ofFn (D.bp e) ++ List.ofFn (D.slope e) ++ List.ofFn (D.offset e) ++ [D.ext e]) :
    q ∈ LL (toInp D B) := by
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.2
    ⟨(((D.tail e : ℕ), (D.head e : ℕ), List.ofFn (D.bp e),
      List.ofFn (D.slope e), List.ofFn (D.offset e), D.ext e) : Edge), ?_, hq⟩))
  simp only [toInp, Inp.E]
  exact List.mem_ofFn.2 ⟨e, rfl⟩
theorem card_var : Fintype.card (Var D) = D.nI * D.nE + (D.nI * D.nV + (D.nE + 1)) := by
  simp [Var, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
theorem vB_eq (B : ℚ) : vB (toInp D B) = 4 * (D.nI * D.nE + D.nI * D.nV + D.nE + 2) := by
  simp [vB, toInp, Inp.C, Inp.nE, Inp.E, Inp.nV]
theorem C_len (B : ℚ) : (toInp D B).C.length = D.nI := by
  simp [toInp, Inp.C]
end CPT2.DELTA
namespace CPT2
open CarbonPricingTraffic CPT2.DELTA CPT2.DELTA.L51 CPT2.DELTA.L53
theorem loads_den (D : RatNetwork) (B : ℚ) (hD : D.toPANetwork.WellFormed) (hB : 0 ≤ B)
    (hfeas : ∃ x ∈ (D.toPANetwork.toInst hD).feasible, D.toPANetwork.Gx x ≤ B)
    (q : ℝ) (hq : MinPrice D B hD q) (x : D.toPANetwork.PFlow)
    (hx : x ∈ D.toPANetwork.WEq hD q) (hG : D.toPANetwork.Gx x ≤ B) (e : Fin D.nE) :
    ∃ r : ℚ, (r : ℝ) = D.toPANetwork.load x e ∧ r.den ≤ cDelta (toInp D B) := by
  classical
  have hq0 : 0 ≤ q := hq.1.1
  have hcompl : 0 < q → D.toPANetwork.Gx x = B := fun h => minprice_compl D B hD hB q hq h x hx
  obtain ⟨π, hπ0, hπ, hπeq⟩ := exists_pot hD hq0 x hx
  set R := rows D B (pcOf D x) (supOf D x) (qposOf q) with hR
  have hreal := real_mem D hD B q hq0 x hx hG hcompl π hπ hπeq
  set l := LL (toInp D B) with hl
  have hP : ∀ r ∈ R, (∀ m, Sm (· ∈ l) (r.1 m)) ∧ Sm (· ∈ l) r.2 :=
    rows_small D B _ _ _ (· ∈ l)
      (fun e k => mem_edge D B e _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_ofFn.2 ⟨k, rfl⟩)))))
      (fun e k => mem_edge D B e _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ (List.mem_ofFn.2 ⟨k, rfl⟩)))))
      (fun e k => mem_edge D B e _ (List.mem_append_left _
        (List.mem_append_right _ (List.mem_ofFn.2 ⟨k, rfl⟩))))
      (fun e => mem_edge D B e _ (by simp))
      (fun i => List.mem_append_left _ (List.mem_append_right _ (by
        simp only [toInp, Inp.C]
        exact List.mem_map.2 ⟨(((D.src i : ℕ), (D.snk i : ℕ), D.dem i) : Comm),
          List.mem_ofFn.2 ⟨i, rfl⟩, rfl⟩)))
      (List.mem_append_right _ (by simp [toInp, Inp.B]))
  have hz0 : ∀ m, 0 ≤ z0 D x π q m := by
    intro m
    rcases m with ⟨i, e⟩ | ⟨i, v⟩ | e | u
    · exact ceFlow_nonneg hD hx.1 i e
    · exact hπ0 i v
    · exact (Finset.sum_nonneg fun i _ => ceFlow_nonneg hD hx.1 i e).trans_eq
        (load_eq_sum_ceFlow (N := D.toPANetwork) x e).symm
    · exact hq0
  obtain ⟨z, hzn, hz1, -, hbit⟩ := PLCMarkets.Rationality.LP.exists_rat_point_bitSize
    (ι := Var D) (κ := Fin R.length) (σ := Empty)
    (fun r => (R.get r).1) (fun r => (R.get r).2) (fun s => s.elim) (fun s => s.elim)
    (Dd l) (Hh l) (Dd_pos l) (by rw [Hh_eq]; exact Nat.le_mul_of_pos_right _ (Mn_pos l))
    (fun r m => good_of_Sm l _ ((hP _ (List.get_mem _ _)).1 m))
    (fun r => good_of_Sm l _ (hP _ (List.get_mem _ _)).2)
    (fun s => s.elim) (fun s => s.elim)
    (z0 D x π q) hz0 (fun r => hreal _ (List.get_mem _ _)) (fun s => s.elim)
  have hext := extract D hD B q hq0 x hx hG hcompl (fun m => (z m : ℝ))
    (fun m => by exact_mod_cast hzn m) (by
      intro r hr
      obtain ⟨k, rfl⟩ := List.get_of_mem hr
      have := hz1 k
      simp only [holds]
      exact_mod_cast this)
  refine ⟨z (Sum.inr (Sum.inr (Sum.inl e))), hext e, ?_⟩
  have hb := hbit (Sum.inr (Sum.inr (Sum.inl e)))
  set w := z (Sum.inr (Sum.inr (Sum.inl e)))
  have hcard : Fintype.card (Var D) + 1 ≤ vB (toInp D B) + 1 := by
    rw [card_var, vB_eq]; omega
  have hsz : (Hh l).size ≤ 4 * sIn (toInp D B) + 8 := by
    have : (Hh l).size ≤ sIn (toInp D B) + 1 := size_Hh (toInp D B)
    omega
  have hT : PLCMarkets.Rationality.bitSize w ≤ deltaBits (toInp D B) := by
    refine hb.trans ?_
    simp only [deltaBits]
    calc 2 * ((Fintype.card (Var D) + 1) ^ 2 + (Fintype.card (Var D) + 1) * (Hh l).size + 1)
        ≤ 2 * ((vB (toInp D B) + 1) ^ 2 + (vB (toInp D B) + 1) * (4 * sIn (toInp D B) + 8) + 1) := by
          gcongr
      _ ≤ _ := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hden : w.den < 2 ^ deltaBits (toInp D B) := by
    calc w.den < 2 ^ w.den.size := Nat.lt_size_self _
      _ ≤ 2 ^ PLCMarkets.Rationality.bitSize w := by
          apply Nat.pow_le_pow_right (by norm_num)
          simp only [PLCMarkets.Rationality.bitSize]; omega
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hT
  exact hden.le
end CPT2
end

section
namespace CPT2
namespace LP
open CarbonPricingTraffic
variable (N : PANetwork)
theorem walkNodes_append (v : Fin N.nV) (l : List (Fin N.nE)) (e : Fin N.nE) :
    N.walkNodes v (l ++ [e]) = N.walkNodes v l ++ [N.head e] := by
  induction l generalizing v with
  | nil => simp [PANetwork.walkNodes]
  | cons a l ih => simp [PANetwork.walkNodes, ih]
theorem isWalk_append {v u : Fin N.nV} {l : List (Fin N.nE)} (h : N.IsWalk v l u) (e : Fin N.nE)
    (he : N.tail e = u) : N.IsWalk v (l ++ [e]) (N.head e) := by
  induction l generalizing v with
  | nil => simp only [PANetwork.IsWalk] at h ⊢; subst h; exact ⟨he, rfl⟩
  | cons a l ih =>
    simp only [List.cons_append, PANetwork.IsWalk] at h ⊢
    exact ⟨h.1, ih h.2⟩
theorem head_mem_walkNodes {v u : Fin N.nV} {l : List (Fin N.nE)} (h : N.IsWalk v l u)
    {e : Fin N.nE} (he : e ∈ l) : N.head e ∈ N.walkNodes v l := by
  induction l generalizing v with
  | nil => simp at he
  | cons a l ih =>
    simp only [PANetwork.IsWalk] at h
    simp only [PANetwork.walkNodes, List.mem_cons]
    rcases List.mem_cons.mp he with rfl | he'
    · right; cases l <;> simp [PANetwork.walkNodes]
    · right; exact ih h.2 he'
theorem walk_prefix {v u : Fin N.nV} {l : List (Fin N.nE)} (h : N.IsWalk v l u)
    {t : Fin N.nV} (ht : t ∈ N.walkNodes v l) :
    ∃ l₁ l₂, l = l₁ ++ l₂ ∧ N.IsWalk v l₁ t ∧ N.walkNodes v l₁ <+: N.walkNodes v l := by
  induction l generalizing v with
  | nil =>
    simp only [PANetwork.walkNodes, List.mem_singleton] at ht
    subst ht
    exact ⟨[], [], rfl, rfl, List.prefix_refl _⟩
  | cons a l ih =>
    simp only [PANetwork.IsWalk] at h
    simp only [PANetwork.walkNodes, List.mem_cons] at ht
    by_cases hv : t = v
    · subst hv
      refine ⟨[], a :: l, rfl, rfl, ?_⟩
      simp [PANetwork.walkNodes]
    · have ht' : t ∈ N.walkNodes (N.head a) l := ht.resolve_left hv
      obtain ⟨l₁, l₂, hl, hw, hp⟩ := ih h.2 ht'
      refine ⟨a :: l₁, l₂, by simp [hl], ⟨h.1, hw⟩, ?_⟩
      simp only [PANetwork.walkNodes]
      exact List.prefix_cons_inj v |>.mpr hp
theorem telescope (π : Fin N.nV → ℝ) (w : Fin N.nE → ℝ)
    (hπ : ∀ e, π (N.head e) - π (N.tail e) ≤ w e) {v u : Fin N.nV} {l : List (Fin N.nE)}
    (h : N.IsWalk v l u) : π u - π v ≤ (l.map w).sum := by
  induction l generalizing v with
  | nil => simp only [PANetwork.IsWalk] at h; subst h; simp
  | cons a l ih =>
    simp only [PANetwork.IsWalk] at h
    have := ih h.2
    have h2 := hπ a
    rw [h.1] at h2
    simp only [List.map_cons, List.sum_cons]
    linarith
theorem sum_map_nodup {M : Type} [AddCommMonoid M] (l : List (Fin N.nE)) (hl : l.Nodup)
    (f : Fin N.nE → M) : (l.map f).sum = ∑ e, if e ∈ l then f e else 0 := by
  classical
  rw [← List.sum_toFinset f hl, ← Finset.sum_filter]
  congr 1
  ext e; simp
theorem sum_paths_load (x : N.PFlow) (f : Fin N.nE → ℝ) :
    ∑ ip, x ip * (ip.2.1.map f).sum = ∑ e, f e * N.load x e := by
  simp only [PANetwork.load, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ip _ => ?_
  rw [sum_map_nodup N _ ip.2.2.1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs <;> ring
theorem Gx_eq (x : N.PFlow) : N.Gx x = ∑ e, N.ext e * N.load x e := by
  rw [← sum_paths_load]
  simp only [PANetwork.Gx, PANetwork.pathExt]
  exact Finset.sum_congr rfl fun ip _ => mul_comm _ _
theorem mem_WEq (hD : N.WellFormed) (x : N.PFlow) (t : ℝ) :
    x ∈ N.WEq hD t ↔ x ∈ (N.toInst hD).feasible ∧ ∀ (i : Fin N.nI) (p p' : N.SPath i),
      0 < x ⟨i, p⟩ → (p.1.map (fun e => N.travelCost e (N.load x e) + t * N.ext e)).sum ≤
        (p'.1.map (fun e => N.travelCost e (N.load x e) + t * N.ext e)).sum := by
  have hc : ∀ ip : (Σ i : Fin N.nI, N.SPath i), N.tau x ip + t * N.pathExt ip =
      (ip.2.1.map (fun e => N.travelCost e (N.load x e) + t * N.ext e)).sum := by
    intro ip
    simp [PANetwork.tau, PANetwork.pathExt, List.sum_map_add, List.sum_map_mul_left]
  simp only [PANetwork.WEq, Inst.WE1, Inst.WE, Inst.IsWardrop, Inst.pricedCost,
    Inst.single, Finset.univ_unique, Finset.sum_singleton]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun i p p' hp => ?_⟩
    have := h2 i p p' hp
    exact ((hc ⟨i, p⟩).symm.trans_le this).trans_eq (hc ⟨i, p'⟩)
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun i p p' hp => ?_⟩
    have := h2 i p p' hp
    exact ((hc ⟨i, p⟩).trans_le this).trans_eq (hc ⟨i, p'⟩).symm
theorem sum_dem (hD : N.WellFormed) (x : N.PFlow) (hxf : x ∈ (N.toInst hD).feasible)
    (g : Fin N.nI → ℝ) : ∑ ip : (Σ i : Fin N.nI, N.SPath i), x ip * g ip.1 = ∑ i, N.dem i * g i := by
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  show ∑ y, x ⟨i, y⟩ * g i = _
  rw [← Finset.sum_mul]
  have := hxf.2 i
  simp only [PANetwork.toInst] at this
  exact congrArg (· * g i) this
theorem we_of_dual (hD : N.WellFormed) (B : ℝ) (x : N.PFlow)
    (hxf : x ∈ (N.toInst hD).feasible) (hG : N.Gx x ≤ B) (μ : ℝ) (hμ : 0 ≤ μ)
    (π : Fin N.nI → Fin N.nV → ℝ) (hs : ∀ i, π i (N.src i) = 0)
    (he : ∀ i e, π i (N.head e) - π i (N.tail e) ≤ N.travelCost e (N.load x e) + μ * N.ext e)
    (hlast : B * μ + ∑ e, N.travelCost e (N.load x e) * N.load x e ≤
      ∑ i, N.dem i * π i (N.snk i)) : x ∈ N.WEq hD μ := by
  set w : Fin N.nE → ℝ := fun e => N.travelCost e (N.load x e) + μ * N.ext e with hw
  have hpath : ∀ i (p : N.SPath i), π i (N.snk i) ≤ (p.1.map w).sum := by
    intro i p
    have := telescope N (π i) w (he i) p.2.2.1
    rw [hs i] at this; linarith
  have hx0 : ∀ ip, 0 ≤ x ip := hxf.1
  have hterm : ∀ ip ∈ (Finset.univ : Finset (Σ i : Fin N.nI, N.SPath i)),
      0 ≤ x ip * ((ip.2.1.map w).sum - π ip.1 (N.snk ip.1)) :=
    fun ip _ => mul_nonneg (hx0 ip) (sub_nonneg.mpr (hpath ip.1 ip.2))
  have htot : ∑ ip : (Σ i : Fin N.nI, N.SPath i), x ip * ((ip.2.1.map w).sum - π ip.1 (N.snk ip.1)) ≤ 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [sum_paths_load, sum_dem N hD x hxf (fun i => π i (N.snk i))]
    have hG' := Gx_eq N x
    have : ∑ e, w e * N.load x e = ∑ e, N.travelCost e (N.load x e) * N.load x e +
        μ * ∑ e, N.ext e * N.load x e := by
      simp only [hw, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun e _ => by ring
    rw [this, ← hG']
    nlinarith
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg hterm).mp (le_antisymm htot (Finset.sum_nonneg hterm))
  rw [mem_WEq]
  refine ⟨hxf, fun i p p' hp => ?_⟩
  have h1 := hzero ⟨i, p⟩ (Finset.mem_univ _)
  have h2 : (p.1.map w).sum - π i (N.snk i) = 0 := by
    rcases mul_eq_zero.mp h1 with h | h
    · exact absurd h hp.ne'
    · exact h
  have := hpath i p'
  show (p.1.map w).sum ≤ (p'.1.map w).sum
  linarith
open Classical in
noncomputable def dpot (wQ : Fin N.nE → ℚ) (i : Fin N.nI) (v : Fin N.nV) : ℚ :=
  if h : Nonempty (N.SPathBetween (N.src i) v) then
    (Finset.univ : Finset (N.SPathBetween (N.src i) v)).inf' (@Finset.univ_nonempty _ _ h)
      (fun p => (p.1.map wQ).sum)
  else ∑ e, wQ e
theorem dpot_le (wQ : Fin N.nE → ℚ) (i : Fin N.nI) (v : Fin N.nV) (p : N.SPathBetween (N.src i) v) :
    dpot N wQ i v ≤ (p.1.map wQ).sum := by
  unfold dpot
  rw [dif_pos ⟨p⟩]
  exact Finset.inf'_le _ (Finset.mem_univ p)
theorem dpot_eq (wQ : Fin N.nE → ℚ) (i : Fin N.nI) (v : Fin N.nV)
    (h : Nonempty (N.SPathBetween (N.src i) v)) :
    ∃ p : N.SPathBetween (N.src i) v, dpot N wQ i v = (p.1.map wQ).sum := by
  unfold dpot
  rw [dif_pos h]
  obtain ⟨p, _, hp⟩ := Finset.exists_mem_eq_inf' (@Finset.univ_nonempty _ _ h) (fun p => (p.1.map wQ).sum)
  exact ⟨p, hp⟩
theorem path_le_total (wQ : Fin N.nE → ℚ) (hw : ∀ e, 0 ≤ wQ e) (l : List (Fin N.nE)) (hl : l.Nodup) :
    (l.map wQ).sum ≤ ∑ e, wQ e := by
  rw [sum_map_nodup N l hl]
  refine Finset.sum_le_sum fun e _ => ?_
  split_ifs
  · exact le_rfl
  · exact hw e
theorem path_nonneg (wQ : Fin N.nE → ℚ) (hw : ∀ e, 0 ≤ wQ e) (l : List (Fin N.nE)) :
    0 ≤ (l.map wQ).sum :=
  List.sum_nonneg (by intro a ha; obtain ⟨e, _, rfl⟩ := List.mem_map.mp ha; exact hw e)
theorem dpot_nonneg (wQ : Fin N.nE → ℚ) (hw : ∀ e, 0 ≤ wQ e) (i : Fin N.nI) (v : Fin N.nV) :
    0 ≤ dpot N wQ i v := by
  by_cases h : Nonempty (N.SPathBetween (N.src i) v)
  · obtain ⟨p, hp⟩ := dpot_eq N wQ i v h
    rw [hp]; exact path_nonneg N wQ hw _
  · unfold dpot; rw [dif_neg h]; exact Finset.sum_nonneg fun e _ => hw e
theorem dpot_le_total (wQ : Fin N.nE → ℚ) (hw : ∀ e, 0 ≤ wQ e) (i : Fin N.nI) (v : Fin N.nV) :
    dpot N wQ i v ≤ ∑ e, wQ e := by
  by_cases h : Nonempty (N.SPathBetween (N.src i) v)
  · obtain ⟨p, hp⟩ := dpot_eq N wQ i v h
    rw [hp]; exact path_le_total N wQ hw _ p.2.1
  · unfold dpot; rw [dif_neg h]
theorem dpot_src (wQ : Fin N.nE → ℚ) (hw : ∀ e, 0 ≤ wQ e) (i : Fin N.nI) :
    dpot N wQ i (N.src i) = 0 := by
  have := dpot_le N wQ i (N.src i)
    ⟨[], List.nodup_nil, by simp [PANetwork.IsWalk], by simp [PANetwork.walkNodes]⟩
  simp only [List.map_nil, List.sum_nil] at this
  exact le_antisymm this (dpot_nonneg N wQ hw i _)
theorem dpot_edge (wQ : Fin N.nE → ℚ) (hw : ∀ e, 0 ≤ wQ e) (i : Fin N.nI) (e : Fin N.nE) :
    dpot N wQ i (N.head e) ≤ dpot N wQ i (N.tail e) + wQ e := by
  by_cases ht : Nonempty (N.SPathBetween (N.src i) (N.tail e))
  · obtain ⟨⟨l, hnd, hwk, hnn⟩, hp⟩ := dpot_eq N wQ i _ ht
    simp only at hp
    rw [hp]
    by_cases hh : N.head e ∈ N.walkNodes (N.src i) l
    · obtain ⟨l₁, l₂, rfl, hw1, hpre⟩ := walk_prefix N hwk hh
      have h1 := dpot_le N wQ i _
        ⟨l₁, hnd.sublist (List.sublist_append_left _ _), hw1, hnn.sublist hpre.sublist⟩
      simp only at h1
      have h2 : (l₁.map wQ).sum ≤ ((l₁ ++ l₂).map wQ).sum := by
        simp only [List.map_append, List.sum_append]
        linarith [path_nonneg N wQ hw l₂]
      linarith [hw e]
    · have hnot : e ∉ l := fun hel => hh (head_mem_walkNodes N hwk hel)
      have h1 := dpot_le N wQ i _
        ⟨l ++ [e], List.nodup_append.mpr ⟨hnd, List.nodup_singleton e,
            by simp only [List.mem_singleton]; rintro a ha b rfl rfl; exact hnot ha⟩,
          isWalk_append N hwk e rfl,
          by rw [walkNodes_append]; exact List.nodup_append.mpr ⟨hnn, List.nodup_singleton _,
            by simp only [List.mem_singleton]; rintro a ha b rfl rfl; exact hh ha⟩⟩
      simpa using h1
  · have : dpot N wQ i (N.tail e) = ∑ e, wQ e := by unfold dpot; rw [dif_neg ht]
    rw [this]
    linarith [dpot_le_total N wQ hw i (N.head e), hw e]
theorem cast_path (wQ : Fin N.nE → ℚ) (w : Fin N.nE → ℝ) (hwQ : ∀ e, (wQ e : ℝ) = w e)
    (l : List (Fin N.nE)) : (((l.map wQ).sum : ℚ) : ℝ) = (l.map w).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, hwQ]
theorem dual_point (hD : N.WellFormed) (B q : ℝ) (x : N.PFlow) (hx : x ∈ N.WEq hD q)
    (hc : q * N.Gx x = q * B) (wQ : Fin N.nE → ℚ)
    (hwQ : ∀ e, (wQ e : ℝ) = N.travelCost e (N.load x e) + q * N.ext e) :
    B * q + ∑ e, N.travelCost e (N.load x e) * N.load x e =
      ∑ i, N.dem i * ((dpot N wQ i (N.snk i) : ℚ) : ℝ) := by
  set w : Fin N.nE → ℝ := fun e => N.travelCost e (N.load x e) + q * N.ext e with hw
  rw [mem_WEq] at hx
  obtain ⟨hxf, hwar⟩ := hx
  have hterm : ∀ ip : (Σ i : Fin N.nI, N.SPath i),
      x ip * ((dpot N wQ ip.1 (N.snk ip.1) : ℚ) : ℝ) = x ip * (ip.2.1.map w).sum := by
    rintro ⟨i, p⟩
    rcases (hxf.1 ⟨i, p⟩).lt_or_eq with hpos | hzero
    · congr 1
      obtain ⟨p0, hp0⟩ := dpot_eq N wQ i (N.snk i) (hD.2.1 i)
      have h1 := dpot_le N wQ i (N.snk i) p
      have h2 := hwar i p p0 hpos
      have c1 : ((dpot N wQ i (N.snk i) : ℚ) : ℝ) ≤ (p.1.map w).sum := by
        rw [← cast_path N wQ w hwQ]; exact_mod_cast h1
      have c2 : ((dpot N wQ i (N.snk i) : ℚ) : ℝ) = (p0.1.map w).sum := by
        rw [← cast_path N wQ w hwQ]; exact_mod_cast hp0
      exact le_antisymm c1 (c2 ▸ h2)
    · have h0 : x ⟨i, p⟩ = 0 := hzero.symm
      simp only [h0, zero_mul]
  rw [← sum_dem N hD x hxf (fun i => ((dpot N wQ i (N.snk i) : ℚ) : ℝ))]
  simp only [hterm]
  rw [sum_paths_load]
  have : ∑ e, w e * N.load x e = ∑ e, N.travelCost e (N.load x e) * N.load x e +
      q * ∑ e, N.ext e * N.load x e := by
    simp only [hw, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun e _ => by ring
  rw [this, ← Gx_eq, hc]; ring
theorem sum_range_eq {M : Type} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, Finset.sum_range_succ]; simp [ih]
theorem getV_mkV {n j : ℕ} (f : ℕ → ℚ) (hj : j < n) : getV (mkV n f) j = f j := by
  simp [getV, mkV, List.getD_eq_getElem?_getD, hj]
theorem length_mkV (n : ℕ) (f : ℕ → ℚ) : (mkV n f).length = n := by simp [mkV]
theorem ofFn_getV {k : ℕ} (l : List ℚ) (h : l.length = k) :
    List.ofFn (fun j : Fin k => getV l j) = l := by
  subst h
  apply List.ext_getElem (by simp)
  intro n h1 h2
  simp [getV, List.getD_eq_getElem?_getD]
def wv {k : ℕ} (w : Fin k → ℚ) (j : ℕ) : ℚ := if h : j < k then w ⟨j, h⟩ else 0
theorem dot_mkV {k : ℕ} (f : ℕ → ℚ) (w : Fin k → ℚ) :
    (fun j : Fin k => getV (mkV k f) j) ⬝ᵥ w = ∑ j : Fin k, f j * w j := by
  simp only [dotProduct]
  exact Finset.sum_congr rfl fun j _ => by rw [getV_mkV f j.2]
theorem sum_ind {k : ℕ} (w : Fin k → ℚ) (a : ℕ) (c : ℚ) :
    ∑ j : Fin k, (if (j : ℕ) = a then c else 0) * w j = c * wv w a := by
  unfold wv
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨a, h⟩]
    · simp
    · intro b _ hb
      rw [if_neg (fun e => hb (Fin.ext e)), zero_mul]
    · simp
  · rw [mul_zero]
    exact Finset.sum_eq_zero fun j _ => by
      have := j.2
      rw [if_neg (by omega), zero_mul]
section Inp
variable (D : RatNetwork) (B : ℚ)
theorem toInp_C_length : (toInp D B).C.length = D.nI := by simp [toInp, Inp.C]
theorem toInp_nE : (toInp D B).nE = D.nE := by simp [toInp, Inp.nE, Inp.E]
theorem toInp_nV : (toInp D B).nV = D.nV := rfl
theorem toInp_B : (toInp D B).B = B := rfl
theorem toInp_comm (i : ℕ) (hi : i < D.nI) :
    (toInp D B).C.getD i default = ((D.src ⟨i, hi⟩ : ℕ), (D.snk ⟨i, hi⟩ : ℕ), D.dem ⟨i, hi⟩) := by
  simp [toInp, Inp.C, List.getD_eq_getElem?_getD, hi]
theorem toInp_edge' (e : ℕ) (he : e < D.nE) :
    (toInp D B).edge e = ((D.tail ⟨e, he⟩ : ℕ), (D.head ⟨e, he⟩ : ℕ), List.ofFn (D.bp ⟨e, he⟩),
      List.ofFn (D.slope ⟨e, he⟩), List.ofFn (D.offset ⟨e, he⟩), D.ext ⟨e, he⟩) := by
  simp [toInp, Inp.edge, Inp.E, List.getD_eq_getElem?_getD, he]
theorem ecost_cast (e : Fin D.nE) (z : ℚ) :
    ((ecost ((toInp D B).edge e) z : ℚ) : ℝ) = D.toPANetwork.travelCost e (z : ℝ) := by
  refine Eq.trans ?_ (travelCost_eq D.toPANetwork e (z : ℝ)).symm
  rw [toInp_edge' D B e e.2]
  simp only [ecost, Edge.bp, Edge.sl, Edge.of]
  rw [ecostG_cast]
  simp [bpL, slL, ofL, List.map_ofFn, RatNetwork.toPANetwork, Function.comp_def]
end Inp
theorem rowE_dot {k : ℕ} (w : Fin k → ℚ) (a b : ℕ) (g : ℚ) :
    ∑ j : Fin k, ((if (j : ℕ) = a then 1 else 0) - (if (j : ℕ) = b then 1 else 0) -
      (if (j : ℕ) = 0 then g else 0)) * w j = wv w a - wv w b - g * wv w 0 := by
  simp only [sub_mul, Finset.sum_sub_distrib, sum_ind]; ring
theorem rowL_dot {k : ℕ} (w : Fin k → ℚ) (B : ℚ) (m : ℕ) (a : ℕ → ℕ) (d : ℕ → ℚ) :
    ∑ j : Fin k, ((if (j : ℕ) = 0 then B else 0) -
      ∑ i ∈ Finset.range m, (if (j : ℕ) = a i then d i else 0)) * w j =
      B * wv w 0 - ∑ i ∈ Finset.range m, d i * wv w (a i) := by
  simp only [sub_mul, Finset.sum_sub_distrib, sum_ind, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [sum_ind]
theorem feas_iff (I : Inp) (ℓ : List ℚ) (w : Fin (nVar I) → ℚ) :
    (∀ r ∈ lpRows I ℓ, (fun j : Fin (nVar I) => getV r.1 j) ⬝ᵥ w ≤ r.2) ↔
      (0 ≤ wv w 0) ∧
      (∀ i < I.C.length, ∀ e < I.nE, wv w (pvar I i (I.edge e).hd) - wv w (pvar I i (I.edge e).tl) -
          (I.edge e).g * wv w 0 ≤ ecost (I.edge e) (getV ℓ e)) ∧
      (∀ i < I.C.length, wv w (pvar I i (I.C.getD i default).src) = 0) ∧
      (I.B * wv w 0 - ∑ i ∈ Finset.range I.C.length,
          (I.C.getD i default).dem * wv w (pvar I i (I.C.getD i default).snk) ≤
        -∑ e ∈ Finset.range I.nE, ecost (I.edge e) (getV ℓ e) * getV ℓ e) := by
  simp only [lpRows, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_flatMap,
    List.forall_mem_map, List.mem_range, List.not_mem_nil, false_imp_iff, implies_true, and_true,
    dot_mkV, sum_ind, rowE_dot, sum_range_eq, rowL_dot]
  constructor
  · rintro ⟨⟨⟨h0, hE⟩, hS⟩, hL⟩
    refine ⟨by linarith, hE, fun i hi => ?_, hL⟩
    have := hS i hi
    linarith [this.1, this.2]
  · rintro ⟨h0, hE, hS, hL⟩
    refine ⟨⟨⟨by linarith, hE⟩, fun i hi => ?_⟩, hL⟩
    rw [hS i hi]; simp
theorem rows_len (I : Inp) (ℓ : List ℚ) : ∀ r ∈ lpRows I ℓ, r.1.length = nVar I := by
  simp only [lpRows, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_flatMap,
    List.forall_mem_map, List.mem_range, List.not_mem_nil, false_imp_iff, implies_true, and_true,
    length_mkV]
theorem obj_dot (I : Inp) (w : Fin (nVar I) → ℚ) :
    (fun j : Fin (nVar I) => getV (lpObj I) j) ⬝ᵥ w = -wv w 0 := by
  rw [lpObj, dot_mkV, sum_ind]; ring
noncomputable def Wst (D : RatNetwork) (q : ℚ) (wQ : Fin D.nE → ℚ) (j : ℕ) : ℚ :=
  if j = 0 then q else
    if h : (j - 1) / D.nV < D.nI ∧ (j - 1) % D.nV < D.nV then
      dpot D.toPANetwork wQ ⟨(j - 1) / D.nV, h.1⟩ ⟨(j - 1) % D.nV, h.2⟩
    else 0
theorem pvar_lt (D : RatNetwork) (B : ℚ) (i v : ℕ) (hi : i < D.nI) (hv : v < D.nV) :
    pvar (toInp D B) i v < nVar (toInp D B) := by
  simp only [pvar, nVar, toInp_C_length, toInp_nV]
  have : i * D.nV + v < D.nI * D.nV := by
    calc i * D.nV + v < i * D.nV + D.nV := by omega
      _ = (i + 1) * D.nV := by ring
      _ ≤ D.nI * D.nV := Nat.mul_le_mul_right _ hi
  omega
theorem Wst_pvar (D : RatNetwork) (B q : ℚ) (wQ : Fin D.nE → ℚ) (i v : ℕ) (hi : i < D.nI)
    (hv : v < D.nV) : Wst D q wQ (pvar (toInp D B) i v) = dpot D.toPANetwork wQ ⟨i, hi⟩ ⟨v, hv⟩ := by
  have h1 : (1 + i * D.nV + v - 1) / D.nV = i := by
    rw [show 1 + i * D.nV + v - 1 = v + D.nV * i by ring_nf; omega, Nat.add_mul_div_left _ _ (by omega),
      Nat.div_eq_of_lt hv, zero_add]
  have h2 : (1 + i * D.nV + v - 1) % D.nV = v := by
    rw [show 1 + i * D.nV + v - 1 = v + D.nV * i by ring_nf; omega, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hv]
  rw [show pvar (toInp D B) i v = 1 + i * D.nV + v from rfl]
  unfold Wst
  split_ifs with h0 h
  · omega
  · congr 1 <;> apply Fin.ext <;> simp [h1, h2]
  · exact absurd (by rw [h1, h2]; exact ⟨hi, hv⟩) h
theorem wv_of_lt {k : ℕ} (W : ℕ → ℚ) (j : ℕ) (hj : j < k) : wv (fun i : Fin k => W i) j = W j := by
  simp [wv, hj]
theorem range_fin {M : Type} [AddCommMonoid M] (n : ℕ) (F : ℕ → M) (G : Fin n → M)
    (h : ∀ i : Fin n, F i = G i) : ∑ i ∈ Finset.range n, F i = ∑ i : Fin n, G i := by
  rw [← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun i _ => h i
theorem nVar_pos (I : Inp) : 0 < nVar I := by simp [nVar]
theorem main (D : RatNetwork) (B : ℚ) (hD : D.toPANetwork.WellFormed) (hB : 0 ≤ B)
    (hfeas : ∃ x ∈ (D.toPANetwork.toInst hD).feasible, D.toPANetwork.Gx x ≤ B)
    (q : ℝ) (hq : MinPrice D B hD q) (x : D.toPANetwork.PFlow)
    (hx : x ∈ D.toPANetwork.WEq hD q) (hG : D.toPANetwork.Gx x ≤ B)
    (ℓ : List ℚ) (hlen : ℓ.length = D.nE)
    (hℓ : ∀ e : Fin D.nE, ((getV ℓ e : ℚ) : ℝ) = D.toPANetwork.load x e) :
    ((lpLambda (toInp D B) ℓ : ℚ) : ℝ) = q := by
  classical
  obtain ⟨q', hq'⟩ := minimal_price_rational D B hD hB hfeas
  have hqq : q = q' := IsLeast.unique hq hq'
  subst hqq
  have hq0 : (0 : ℝ) ≤ q' := hq.1.1
  have hxf : x ∈ (D.toPANetwork.toInst hD).feasible := ((mem_WEq _ hD x _).1 hx).1
  have hc : (q' : ℝ) * D.toPANetwork.Gx x = q' * B := by
    rcases hq0.lt_or_eq with h | h
    · rw [minprice_compl D B hD hB _ hq h x hx]
    · rw [← h]; simp
  have hload : ∀ e, 0 ≤ D.toPANetwork.load x e := fun e =>
    Finset.sum_nonneg fun ip _ => by split_ifs <;> [exact hxf.1 ip; exact le_rfl]
  set wQ : Fin D.nE → ℚ := fun e => ecost ((toInp D B).edge e) (getV ℓ e) + q' * D.ext e with hwQdef
  have hwQ : ∀ e, (wQ e : ℝ) = D.toPANetwork.travelCost e (D.toPANetwork.load x e) +
      q' * D.toPANetwork.ext e := by
    intro e
    simp only [wQ]
    push_cast
    rw [ecost_cast, hℓ e]
    rfl
  have hwQ0 : ∀ e, 0 ≤ wQ e := by
    intro e
    have h1 : (0 : ℝ) ≤ wQ e := by
      rw [hwQ]
      have := hD.2.2.2.2.2.2.2.2 e _ (hload e)
      have := hD.2.2.2.2.2.1 e
      positivity
    exact_mod_cast h1
  have hm : (toInp D B).C.length = D.nI := toInp_C_length D B
  have hnE : (toInp D B).nE = D.nE := toInp_nE D B
  have hfld : ∀ e (he : e < D.nE), ((toInp D B).edge e).g = D.ext ⟨e, he⟩ ∧
      ((toInp D B).edge e).hd = D.head ⟨e, he⟩ ∧ ((toInp D B).edge e).tl = D.tail ⟨e, he⟩ := by
    intro e he
    rw [toInp_edge' D B e he]
    exact ⟨rfl, rfl, rfl⟩
  have hcm : ∀ i (hi : i < D.nI), ((toInp D B).C.getD i default).src = D.src ⟨i, hi⟩ ∧
      ((toInp D B).C.getD i default).snk = D.snk ⟨i, hi⟩ ∧
      ((toInp D B).C.getD i default).dem = D.dem ⟨i, hi⟩ := by
    intro i hi
    rw [toInp_comm D B i hi]
    exact ⟨rfl, rfl, rfl⟩
  have hcostsum : ((∑ e ∈ Finset.range (toInp D B).nE,
      ecost ((toInp D B).edge e) (getV ℓ e) * getV ℓ e : ℚ) : ℝ) =
      ∑ e : Fin D.nE, D.toPANetwork.travelCost e (D.toPANetwork.load x e) * D.toPANetwork.load x e := by
    rw [hnE, Rat.cast_sum]
    refine range_fin _ _ _ fun e => ?_
    push_cast
    rw [ecost_cast, hℓ e]
  obtain ⟨fvtx, fimp, -, -, -, hspec⟩ := Classical.choose_spec IntConeFPT.lp_oracle_toolkit
  set k := nVar (toInp D B) with hk
  set L : List ((Fin k → ℚ) × ℚ) :=
    (lpRows (toInp D B) ℓ).map (fun r => ((fun j : Fin k => getV r.1 j), r.2)) with hL
  set c : Fin k → ℚ := fun j => getV (lpObj (toInp D B)) j with hcdef
  have hrows : L.map (fun r => (List.ofFn r.1, r.2)) = lpRows (toInp D B) ℓ := by
    rw [hL, List.map_map]
    conv_rhs => rw [← List.map_id (lpRows (toInp D B) ℓ)]
    refine List.map_congr_left fun r hr => ?_
    simp only [Function.comp_apply, id]
    rw [ofFn_getV _ (rows_len _ ℓ r hr)]
  have hobj : List.ofFn c = lpObj (toInp D B) := ofFn_getV _ (length_mkV _ _)
  have hok := (hspec k L c).1
  simp only [hrows, hobj] at hok
  change (_ = 0 → _) ∧ (_ = 1 → _) ∧ (2 ≤ (fopt (lpRows (toInp D B) ℓ, lpObj (toInp D B))).1 → _) at hok
  set o := fopt (lpRows (toInp D B) ℓ, lpObj (toInp D B)) with ho
  have ho' : Classical.choose IntConeFPT.lp_oracle_toolkit (lpRows (toInp D B) ℓ, lpObj (toInp D B)) = o :=
    rfl
  simp only [ho'] at hok
  obtain ⟨hok0, hok1, hok2⟩ := hok
  have hmem : ∀ w : Fin k → ℚ, w ∈ {w : Fin k → ℚ | ∀ r ∈ L, r.1 ⬝ᵥ w ≤ r.2} ↔
      ((0 ≤ wv w 0) ∧
      (∀ i < (toInp D B).C.length, ∀ e < (toInp D B).nE,
        wv w (pvar (toInp D B) i ((toInp D B).edge e).hd) -
          wv w (pvar (toInp D B) i ((toInp D B).edge e).tl) -
          ((toInp D B).edge e).g * wv w 0 ≤ ecost ((toInp D B).edge e) (getV ℓ e)) ∧
      (∀ i < (toInp D B).C.length, wv w (pvar (toInp D B) i ((toInp D B).C.getD i default).src) = 0) ∧
      ((toInp D B).B * wv w 0 - ∑ i ∈ Finset.range (toInp D B).C.length,
          ((toInp D B).C.getD i default).dem * wv w (pvar (toInp D B) i ((toInp D B).C.getD i default).snk) ≤
        -∑ e ∈ Finset.range (toInp D B).nE, ecost ((toInp D B).edge e) (getV ℓ e) * getV ℓ e)) := by
    intro w
    simp only [Set.mem_setOf_eq, hL, List.forall_mem_map]
    exact feas_iff _ ℓ w
  have hcdot : ∀ w : Fin k → ℚ, c ⬝ᵥ w = -wv w 0 := obj_dot _
  set wst : Fin k → ℚ := fun j => Wst D q' wQ j with hwstdef
  have hwst0 : wv wst 0 = q' := by
    rw [hwstdef, wv_of_lt _ _ (nVar_pos _)]; simp [Wst]
  have hwstp : ∀ (i : Fin D.nI) (v : Fin D.nV),
      wv wst (pvar (toInp D B) i v) = dpot D.toPANetwork wQ i v := by
    intro i v
    rw [hwstdef, wv_of_lt _ _ (pvar_lt D B i v i.2 v.2), Wst_pvar D B q' wQ i v i.2 v.2]
    rfl
  have hNdem : ∀ i, D.toPANetwork.dem i = (D.dem i : ℝ) := fun i => rfl
  have hNext : ∀ e, D.toPANetwork.ext e = (D.ext e : ℝ) := fun e => rfl
  have hNsnk : ∀ i, D.toPANetwork.snk i = D.snk i := fun i => rfl
  have hsumdem : ∀ w : Fin k → ℚ, ∑ i ∈ Finset.range (toInp D B).C.length,
      ((toInp D B).C.getD i default).dem * wv w (pvar (toInp D B) i ((toInp D B).C.getD i default).snk) =
      ∑ i : Fin D.nI, D.dem i * wv w (pvar (toInp D B) i (D.snk i)) := by
    intro w
    rw [hm]
    refine range_fin _ _ _ fun i => ?_
    rw [(hcm i i.2).2.2, (hcm i i.2).2.1]
  have hfeas_st : wst ∈ {w : Fin k → ℚ | ∀ r ∈ L, r.1 ⬝ᵥ w ≤ r.2} := by
    rw [hmem]
    refine ⟨by rw [hwst0]; exact_mod_cast hq0, ?_, ?_, ?_⟩
    · intro i hi e he
      rw [hm] at hi
      rw [hnE] at he
      obtain ⟨hg, hhd, htl⟩ := hfld e he
      rw [hg, hhd, htl, hwst0, hwstp ⟨i, hi⟩ (D.head ⟨e, he⟩), hwstp ⟨i, hi⟩ (D.tail ⟨e, he⟩)]
      have := dpot_edge D.toPANetwork wQ hwQ0 ⟨i, hi⟩ ⟨e, he⟩
      have h' : dpot D.toPANetwork wQ ⟨i, hi⟩ (D.head ⟨e, he⟩) ≤
          dpot D.toPANetwork wQ ⟨i, hi⟩ (D.tail ⟨e, he⟩) +
            (ecost ((toInp D B).edge e) (getV ℓ e) + q' * D.ext ⟨e, he⟩) := this
      show dpot D.toPANetwork wQ ⟨i, hi⟩ (D.head ⟨e, he⟩) - dpot D.toPANetwork wQ ⟨i, hi⟩ (D.tail ⟨e, he⟩) -
          D.ext ⟨e, he⟩ * q' ≤ ecost ((toInp D B).edge e) (getV ℓ e)
      linarith
    · intro i hi
      rw [hm] at hi
      rw [(hcm i hi).1, hwstp ⟨i, hi⟩ (D.src ⟨i, hi⟩)]
      exact dpot_src D.toPANetwork wQ hwQ0 ⟨i, hi⟩
    · rw [hsumdem, hwst0]
      have key := dual_point D.toPANetwork hD B q' x hx hc wQ hwQ
      have hreal : (((toInp D B).B * q' - ∑ i : Fin D.nI, D.dem i * wv wst (pvar (toInp D B) i (D.snk i)) : ℚ) : ℝ) ≤
          ((-∑ e ∈ Finset.range (toInp D B).nE, ecost ((toInp D B).edge e) (getV ℓ e) * getV ℓ e : ℚ) : ℝ) := by
        rw [Rat.cast_neg, hcostsum, Rat.cast_sub, Rat.cast_mul, Rat.cast_sum]
        simp only [Rat.cast_mul, hwstp]
        have hB' : (((toInp D B).B : ℚ) : ℝ) = (B : ℝ) := rfl
        rw [hB']
        show (B:ℝ) * q' - ∑ i : Fin D.nI, ((D.dem i : ℚ) : ℝ) * ((dpot D.toPANetwork wQ i (D.snk i) : ℚ) : ℝ) ≤
          -∑ e, D.toPANetwork.travelCost e (D.toPANetwork.load x e) * D.toPANetwork.load x e
        have key' : (B:ℝ) * q' + ∑ e, D.toPANetwork.travelCost e (D.toPANetwork.load x e) * D.toPANetwork.load x e =
            ∑ i : Fin D.nI, ((D.dem i : ℚ) : ℝ) * ((dpot D.toPANetwork wQ i (D.snk i) : ℚ) : ℝ) := key
        linarith
      exact_mod_cast hreal
  have h2 : 2 ≤ o.1 := by
    by_contra hlt
    rcases (show o.1 = 0 ∨ o.1 = 1 by omega) with h | h
    · exact hok0 h wst hfeas_st
    · obtain ⟨w, hw, hlt'⟩ := hok1 h 0
      rw [hcdot] at hlt'
      have := ((hmem w).1 hw).1
      linarith
  obtain ⟨hopt, hmax⟩ := hok2 h2
  set wo : Fin k → ℚ := fun j => o.2.getD j 0 with hwodef
  have hres : lpLambda (toInp D B) ℓ = wv wo 0 := by
    rw [hwodef, wv_of_lt (fun j => o.2.getD j 0) 0 (nVar_pos _)]
    rfl
  have hup : wv wo 0 ≤ q' := by
    have := hmax wst hfeas_st
    rw [hcdot, hcdot, hwst0] at this
    linarith
  obtain ⟨P0, PE, PS, PL⟩ := (hmem wo).1 hopt
  have hWE : x ∈ D.toPANetwork.WEq hD (wv wo 0 : ℝ) := by
    refine we_of_dual D.toPANetwork hD B x hxf hG _ (by exact_mod_cast P0)
      (fun i v => (wv wo (pvar (toInp D B) i v) : ℝ)) ?_ ?_ ?_
    · intro i
      have := PS i (by rw [hm]; exact i.2)
      rw [(hcm i i.2).1] at this
      have h' : wv wo (pvar (toInp D B) i (D.src i)) = 0 := this
      show ((wv wo (pvar (toInp D B) i (D.src i)) : ℚ) : ℝ) = 0
      rw [h']; simp
    · intro i e
      have := PE i (by rw [hm]; exact i.2) e (by rw [hnE]; exact e.2)
      obtain ⟨hg, hhd, htl⟩ := hfld e e.2
      rw [hg, hhd, htl] at this
      have h1 : wv wo (pvar (toInp D B) i (D.head e)) - wv wo (pvar (toInp D B) i (D.tail e)) -
          D.ext e * wv wo 0 ≤ ecost ((toInp D B).edge e) (getV ℓ e) := this
      have h := (Rat.cast_le (K := ℝ)).2 h1
      push_cast at h
      have hce : ((ecost ((toInp D B).edge e) (getV ℓ e) : ℚ) : ℝ) =
          D.toPANetwork.travelCost e (D.toPANetwork.load x e) := by
        rw [← hℓ e]; exact ecost_cast D B e _
      show ((wv wo (pvar (toInp D B) i (D.head e)) : ℚ) : ℝ) -
          ((wv wo (pvar (toInp D B) i (D.tail e)) : ℚ) : ℝ) ≤
          D.toPANetwork.travelCost e (D.toPANetwork.load x e) + ((wv wo 0 : ℚ) : ℝ) * ((D.ext e : ℚ) : ℝ)
      linarith
    · rw [hsumdem] at PL
      have h := (Rat.cast_le (K := ℝ)).2 PL
      rw [Rat.cast_neg, hcostsum, Rat.cast_sub, Rat.cast_mul, Rat.cast_sum] at h
      simp only [Rat.cast_mul] at h
      have hB' : (((toInp D B).B : ℚ) : ℝ) = (B : ℝ) := rfl
      rw [hB'] at h
      show (B : ℝ) * ((wv wo 0 : ℚ) : ℝ) +
          ∑ e, D.toPANetwork.travelCost e (D.toPANetwork.load x e) * D.toPANetwork.load x e ≤
          ∑ i : Fin D.nI, ((D.dem i : ℚ) : ℝ) * ((wv wo (pvar (toInp D B) i (D.snk i)) : ℚ) : ℝ)
      have h' : (B : ℝ) * ((wv wo 0 : ℚ) : ℝ) -
          ∑ i : Fin D.nI, ((D.dem i : ℚ) : ℝ) * ((wv wo (pvar (toInp D B) i (D.snk i)) : ℚ) : ℝ) ≤
          -∑ e, D.toPANetwork.travelCost e (D.toPANetwork.load x e) * D.toPANetwork.load x e := h
      linarith
  have hlow : (q' : ℝ) ≤ (wv wo 0 : ℝ) := hq.2 ⟨by exact_mod_cast P0, x, hWE, hG⟩
  rw [hres]
  exact le_antisymm (by exact_mod_cast hup) hlow
end LP
open CarbonPricingTraffic
theorem lp_correct (D : RatNetwork) (B : ℚ) (hD : D.toPANetwork.WellFormed) (hB : 0 ≤ B)
    (hfeas : ∃ x ∈ (D.toPANetwork.toInst hD).feasible, D.toPANetwork.Gx x ≤ B)
    (q : ℝ) (hq : MinPrice D B hD q) (x : D.toPANetwork.PFlow)
    (hx : x ∈ D.toPANetwork.WEq hD q) (hG : D.toPANetwork.Gx x ≤ B)
    (ℓ : List ℚ) (hlen : ℓ.length = D.nE)
    (hℓ : ∀ e : Fin D.nE, ((getV ℓ e : ℚ) : ℝ) = D.toPANetwork.load x e) :
    ((lpLambda (toInp D B) ℓ : ℚ) : ℝ) = q :=
  LP.main D B hD hB hfeas q hq x hx hG ℓ hlen hℓ
end CPT2
end

section
namespace CPT2
open CarbonPricingTraffic
namespace RELABEL
variable (D : RatNetwork) (B : ℚ)
theorem mem_tail (e : Fin D.nE) : (D.tail e : ℕ) ∈ vertsOf (toInp D B) := by
  simp only [vertsOf, toInp, Inp.E, Inp.C, List.mem_append, List.mem_flatMap, List.mem_ofFn]
  exact Or.inl ⟨_, ⟨e, rfl⟩, by simp [Edge.tl]⟩
theorem mem_head (e : Fin D.nE) : (D.head e : ℕ) ∈ vertsOf (toInp D B) := by
  simp only [vertsOf, toInp, Inp.E, Inp.C, List.mem_append, List.mem_flatMap, List.mem_ofFn]
  exact Or.inl ⟨_, ⟨e, rfl⟩, by simp [Edge.hd]⟩
theorem mem_src (i : Fin D.nI) : (D.src i : ℕ) ∈ vertsOf (toInp D B) := by
  simp only [vertsOf, toInp, Inp.E, Inp.C, List.mem_append, List.mem_flatMap, List.mem_ofFn]
  exact Or.inr ⟨_, ⟨i, rfl⟩, by simp [Comm.src]⟩
theorem mem_snk (i : Fin D.nI) : (D.snk i : ℕ) ∈ vertsOf (toInp D B) := by
  simp only [vertsOf, toInp, Inp.E, Inp.C, List.mem_append, List.mem_flatMap, List.mem_ofFn]
  exact Or.inr ⟨_, ⟨i, rfl⟩, by simp [Comm.snk]⟩
theorem cid_lt {v : ℕ} (h : v ∈ vertsOf (toInp D B)) :
    cid (toInp D B) v < (vertsOf (toInp D B)).length :=
  List.idxOf_lt_length_of_mem h
theorem cid_inj {v w : ℕ} (h : v ∈ vertsOf (toInp D B)) (hvw : cid (toInp D B) v = cid (toInp D B) w) :
    v = w := (List.idxOf_inj h).1 hvw
def relD : RatNetwork where
  nV := (vertsOf (toInp D B)).length
  nE := D.nE
  nI := D.nI
  K := D.K
  tail e := ⟨cid (toInp D B) (D.tail e), cid_lt D B (mem_tail D B e)⟩
  head e := ⟨cid (toInp D B) (D.head e), cid_lt D B (mem_head D B e)⟩
  src i := ⟨cid (toInp D B) (D.src i), cid_lt D B (mem_src D B i)⟩
  snk i := ⟨cid (toInp D B) (D.snk i), cid_lt D B (mem_snk D B i)⟩
  dem := D.dem
  bp := D.bp
  slope := D.slope
  offset := D.offset
  ext := D.ext
theorem compress_eq : compress (toInp D B) = toInp (relD D B) B := by
  simp only [compress, toInp, relD, Inp.E, Inp.C, Inp.B, List.map_ofFn]
  rfl
abbrev NN := D.toPANetwork
abbrev NR := (relD D B).toPANetwork
theorem isWalk_iff (l : List (Fin D.nE)) : ∀ (v : Fin (NN D).nV) (v' : Fin (NR D B).nV)
    (w : Fin (NN D).nV) (w' : Fin (NR D B).nV), (v' : ℕ) = cid (toInp D B) v →
    (w' : ℕ) = cid (toInp D B) w → (w : ℕ) ∈ vertsOf (toInp D B) →
    ((NN D).IsWalk v l w ↔ (NR D B).IsWalk v' l w') := by
  induction l with
  | nil =>
    intro v v' w w' hv hw hwm
    simp only [PANetwork.IsWalk]
    constructor
    · rintro rfl; exact Fin.ext (by rw [hv, hw])
    · intro h
      have : cid (toInp D B) w = cid (toInp D B) v := by rw [← hv, ← hw, h]
      exact (Fin.ext (cid_inj D B hwm this)).symm
  | cons e l ih =>
    intro v v' w w' hv hw hwm
    simp only [PANetwork.IsWalk]
    have hh := ih ((NN D).head e) ((NR D B).head e) w w' rfl hw hwm
    rw [hh]
    have ht : (NN D).tail e = v ↔ (NR D B).tail e = v' := by
      constructor
      · rintro rfl; exact Fin.ext (by rw [hv]; rfl)
      · intro h
        have : cid (toInp D B) (D.tail e) = cid (toInp D B) v := by
          rw [← hv, ← h]; rfl
        exact Fin.ext (cid_inj D B (mem_tail D B e) this)
    rw [ht]
theorem walkNodes_map (l : List (Fin D.nE)) : ∀ (v : Fin (NN D).nV) (v' : Fin (NR D B).nV),
    (v' : ℕ) = cid (toInp D B) v →
    ((NR D B).walkNodes v' l).map Fin.val =
      ((NN D).walkNodes v l).map (fun u : Fin (NN D).nV => cid (toInp D B) u.val) := by
  induction l with
  | nil => intro v v' hv; simp only [PANetwork.walkNodes, List.map_cons, List.map_nil, hv]
  | cons e l ih =>
    intro v v' hv
    simp only [PANetwork.walkNodes, List.map_cons, hv]
    rw [ih ((NN D).head e) ((NR D B).head e) rfl]
theorem walkNodes_mem (l : List (Fin D.nE)) : ∀ (v : Fin (NN D).nV), (v : ℕ) ∈ vertsOf (toInp D B) →
    ∀ u ∈ (NN D).walkNodes v l, (u : ℕ) ∈ vertsOf (toInp D B) := by
  induction l with
  | nil =>
    intro v hv u hu
    simp only [PANetwork.walkNodes, List.mem_singleton] at hu
    rw [hu]; exact hv
  | cons e l ih =>
    intro v hv u hu
    simp only [PANetwork.walkNodes, List.mem_cons] at hu
    rcases hu with rfl | hu
    · exact hv
    · exact ih ((NN D).head e) (mem_head D B e) u hu
theorem nodup_iff (l : List (Fin D.nE)) (v : Fin (NN D).nV) (v' : Fin (NR D B).nV)
    (hv : (v' : ℕ) = cid (toInp D B) v) (hvm : (v : ℕ) ∈ vertsOf (toInp D B)) :
    ((NN D).walkNodes v l).Nodup ↔ ((NR D B).walkNodes v' l).Nodup := by
  rw [show ((NR D B).walkNodes v' l).Nodup ↔ (((NR D B).walkNodes v' l).map Fin.val).Nodup from
    (List.nodup_map_iff Fin.val_injective).symm, walkNodes_map D B l v v' hv]
  constructor
  · intro h
    refine h.map_on (fun x hx y hy hxy => Fin.ext (cid_inj D B (walkNodes_mem D B l v hvm x hx) hxy))
  · intro h; exact h.of_map _
def spEquiv (i : Fin D.nI) : (NN D).SPath i ≃ (NR D B).SPath i where
  toFun p := ⟨p.1, p.2.1,
    (isWalk_iff D B p.1 _ _ _ _ rfl rfl (mem_snk D B i)).1 p.2.2.1,
    (nodup_iff D B p.1 _ _ rfl (mem_src D B i)).1 p.2.2.2⟩
  invFun p := ⟨p.1, p.2.1,
    (isWalk_iff D B p.1 _ _ _ _ rfl rfl (mem_snk D B i)).2 p.2.2.1,
    (nodup_iff D B p.1 _ _ rfl (mem_src D B i)).2 p.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
def sig : (Σ i : Fin (NN D).nI, (NN D).SPath i) ≃ (Σ i : Fin (NR D B).nI, (NR D B).SPath i) :=
  Equiv.sigmaCongrRight (spEquiv D B)
theorem mem_feas (N : PANetwork) (hN : N.WellFormed) (x : N.PFlow) :
    x ∈ (N.toInst hN).feasible ↔ (∀ ip : Σ i : Fin N.nI, N.SPath i, 0 ≤ x ip) ∧
      ∀ i : Fin N.nI, ∑ p : N.SPath i, x ⟨i, p⟩ = N.dem i := Iff.rfl
theorem mem_WEq (N : PANetwork) (hN : N.WellFormed) (t : ℝ) (x : N.PFlow) :
    x ∈ N.WEq hN t ↔ x ∈ (N.toInst hN).feasible ∧ ∀ (i : Fin N.nI) (p q : N.SPath i),
      0 < x ⟨i, p⟩ → N.tau x ⟨i, p⟩ + t * N.pathExt ⟨i, p⟩ ≤ N.tau x ⟨i, q⟩ + t * N.pathExt ⟨i, q⟩ := by
  simp only [PANetwork.WEq, Inst.WE1, Inst.WE, Inst.IsWardrop, Inst.pricedCost, Inst.single,
    Finset.univ_unique, Finset.sum_singleton]
  rfl
section transfer
variable {D B}
variable (x : (NN D).PFlow) (x' : (NR D B).PFlow) (hx : ∀ ip, x' (sig D B ip) = x ip)
include hx
theorem load_eq (e : Fin D.nE) : (NR D B).load x' e = (NN D).load x e := by
  unfold PANetwork.load
  exact (Fintype.sum_equiv (sig D B) _ _ (fun ip => by rw [hx]; rfl)).symm
theorem tau_eq (ip : Σ i : Fin D.nI, (NN D).SPath i) :
    (NR D B).tau x' (sig D B ip) = (NN D).tau x ip := by
  unfold PANetwork.tau
  show ((ip.2.1).map (fun e => (NR D B).travelCost e ((NR D B).load x' e))).sum = _
  congr 1
  apply List.map_congr_left
  intro e _
  exact congrArg ((NN D).travelCost e) (load_eq x x' hx e)
theorem Gx_eq : (NR D B).Gx x' = (NN D).Gx x := by
  unfold PANetwork.Gx
  exact (Fintype.sum_equiv (sig D B) _ _ (fun ip => by rw [hx]; rfl)).symm
theorem feas_iff (hN : (NN D).WellFormed) (hN' : (NR D B).WellFormed) :
    x ∈ ((NN D).toInst hN).feasible ↔ x' ∈ ((NR D B).toInst hN').feasible := by
  rw [mem_feas, mem_feas]
  have hs : ∀ i : Fin D.nI, ∑ p : (NR D B).SPath i, x' ⟨i, p⟩ = ∑ p : (NN D).SPath i, x ⟨i, p⟩ :=
    fun i => (Fintype.sum_equiv (spEquiv D B i) _ _ (fun p => (hx ⟨i, p⟩).symm)).symm
  constructor
  · rintro ⟨h0, h1⟩
    refine ⟨fun ip' => ?_, fun i => (hs i).trans (h1 i)⟩
    obtain ⟨ip, rfl⟩ := (sig D B).surjective ip'
    rw [hx]; exact h0 ip
  · rintro ⟨h0, h1⟩
    refine ⟨fun ip => ?_, fun i => (hs i).symm.trans (h1 i)⟩
    have h := h0 (sig D B ip)
    rw [hx] at h; exact h
theorem WEq_iff (hN : (NN D).WellFormed) (hN' : (NR D B).WellFormed) (t : ℝ) :
    x ∈ (NN D).WEq hN t ↔ x' ∈ (NR D B).WEq hN' t := by
  rw [mem_WEq, mem_WEq, feas_iff x x' hx hN hN']
  apply and_congr Iff.rfl
  have key : ∀ (i : Fin D.nI) (p : (NN D).SPath i),
      (NR D B).tau x' ⟨i, spEquiv D B i p⟩ = (NN D).tau x ⟨i, p⟩ ∧
      (NR D B).pathExt ⟨i, spEquiv D B i p⟩ = (NN D).pathExt ⟨i, p⟩ ∧
      x' ⟨i, spEquiv D B i p⟩ = x ⟨i, p⟩ :=
    fun i p => ⟨tau_eq x x' hx ⟨i, p⟩, rfl, hx ⟨i, p⟩⟩
  constructor
  · intro h i p' q' hp
    obtain ⟨p, rfl⟩ := (spEquiv D B i).surjective p'
    obtain ⟨q, rfl⟩ := (spEquiv D B i).surjective q'
    obtain ⟨a1, a2, a3⟩ := key i p
    obtain ⟨b1, b2, -⟩ := key i q
    have hp0 : 0 < x ⟨i, p⟩ := a3 ▸ hp
    have := h i p q hp0
    rw [a1, a2, b1, b2]; exact this
  · intro h i p q hp
    obtain ⟨a1, a2, a3⟩ := key i p
    obtain ⟨b1, b2, -⟩ := key i q
    have hp0 : 0 < x' ⟨i, spEquiv D B i p⟩ := a3.symm ▸ hp
    have := h i (spEquiv D B i p) (spEquiv D B i q) hp0
    rw [a1, a2, b1, b2] at this; exact this
end transfer
theorem wf (hD : (NN D).WellFormed) : (NR D B).WellFormed :=
  ⟨hD.1, fun i => ⟨spEquiv D B i (Classical.choice (hD.2.1 i))⟩, hD.2.2⟩
end RELABEL
open RELABEL in
theorem relabel (D : RatNetwork) (B : ℚ) (hD : D.toPANetwork.WellFormed) :
    ∃ (D' : RatNetwork) (hD' : D'.toPANetwork.WellFormed),
      compress (toInp D B) = toInp D' B ∧
      ((∃ x ∈ (D.toPANetwork.toInst hD).feasible, D.toPANetwork.Gx x ≤ B) →
        ∃ x ∈ (D'.toPANetwork.toInst hD').feasible, D'.toPANetwork.Gx x ≤ B) ∧
      ∀ q : ℝ, MinPrice D B hD q → MinPrice D' B hD' q := by
  refine ⟨relD D B, wf D B hD, compress_eq D B, ?_, ?_⟩
  · rintro ⟨x, hx, hG⟩
    let x' : (NR D B).PFlow := fun ip => x ((sig D B).symm ip)
    have hxx : ∀ ip, x' (sig D B ip) = x ip := fun ip => by simp [x']
    exact ⟨x', (feas_iff x x' hxx hD (wf D B hD)).1 hx, (Gx_eq x x' hxx).trans_le hG⟩
  · intro q hq
    have hset : {s : ℝ | 0 ≤ s ∧ ∃ x ∈ D.toPANetwork.WEq hD s, D.toPANetwork.Gx x ≤ B} =
        {s : ℝ | 0 ≤ s ∧ ∃ x ∈ (relD D B).toPANetwork.WEq (wf D B hD) s,
          (relD D B).toPANetwork.Gx x ≤ B} := by
      ext s
      show _ ↔ _
      apply and_congr Iff.rfl
      constructor
      · rintro ⟨x, hx, hG⟩
        let x' : (NR D B).PFlow := fun ip => x ((sig D B).symm ip)
        have hxx : ∀ ip, x' (sig D B ip) = x ip := fun ip => by simp [x']
        exact ⟨x', (WEq_iff x x' hxx hD (wf D B hD) s).1 hx, (Gx_eq x x' hxx).trans_le hG⟩
      · rintro ⟨x', hx', hG⟩
        let x : (NN D).PFlow := fun ip => x' (sig D B ip)
        have hxx : ∀ ip, x' (sig D B ip) = x ip := fun ip => rfl
        exact ⟨x, (WEq_iff x x' hxx hD (wf D B hD) s).2 hx', (Gx_eq x x' hxx).symm.trans_le hG⟩
    unfold MinPrice at hq ⊢
    rw [← hset]; exact hq
end CPT2
end

section
namespace CPT2.MAIN
open CarbonPricingTraffic CPT2 Matrix
theorem toInp_nE (D : RatNetwork) (B : ℚ) : (toInp D B).nE = D.nE := by
  simp [Inp.nE, Inp.E, toInp]
theorem toInp_dim (D : RatNetwork) (B : ℚ) : (toInp D B).dim = D.nE + 2 := by
  simp [Inp.dim, toInp_nE]
theorem foldl_max_ge (l : List ℚ) (a : ℚ) : a ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => simp
  | cons b l ih => exact (le_max_left a b).trans (ih _)
theorem foldl_min_le (l : List ℚ) (a : ℚ) : l.foldl min a ≤ a := by
  induction l generalizing a with
  | nil => simp
  | cons b l ih => exact (ih _).trans (min_le_left a b)
theorem cY_ge_one (I : Inp) : 1 ≤ cY I := by
  unfold cY; have := foldl_max_ge (I.E.map (fun e => ecost e (dsum I))) 0; linarith
theorem edge_eq (D : RatNetwork) (B : ℚ) (e : Fin D.nE) :
    (toInp D B).edge e = (((D.tail e : ℕ), (D.head e : ℕ), List.ofFn (D.bp e),
      List.ofFn (D.slope e), List.ofFn (D.offset e), D.ext e) : Edge) := by
  simp [Inp.edge, Inp.E, toInp]
theorem ecost_toInp (D : RatNetwork) (B : ℚ) (e : Fin D.nE) (z : ℚ) :
    ((ecost ((toInp D B).edge e) z : ℚ) : ℝ) = D.toPANetwork.travelCost e z := by
  obtain ⟨h1, h2, h3, -⟩ := toInp_edge D B e
  rw [ecost, ecostG_cast, h1, h2, h3]
  exact (travelCost_eq _ _ _).symm
theorem einv_toInp (D : RatNetwork) (B : ℚ) (e : Fin D.nE) (y : ℚ) :
    ((einv ((toInp D B).edge e) y : ℚ) : ℝ) = cinv D.toPANetwork e y := by
  obtain ⟨h1, h2, h3, -⟩ := toInp_edge D B e
  rw [einv, einvG_cast, h1, h2, h3]
  rfl
theorem sum_E_toInp (D : RatNetwork) (B : ℚ) (g : Edge → ℚ) :
    ((toInp D B).E.map g).sum = ∑ e : Fin D.nE, g ((toInp D B).edge e) := by
  simp only [Inp.E, toInp, List.map_ofFn, List.sum_ofFn]
  refine Finset.sum_congr rfl fun e _ => ?_
  exact congrArg g (edge_eq D B e).symm
theorem dsum_nonneg (D : RatNetwork) (B : ℚ) (hD : D.toPANetwork.WellFormed) :
    0 ≤ dsum (toInp D B) := by
  unfold dsum
  simp only [Inp.C, toInp, List.map_ofFn, List.sum_ofFn]
  refine Finset.sum_nonneg fun i _ => ?_
  have := hD.1 i
  simp only [RatNetwork.toPANetwork] at this
  exact le_of_lt (by exact_mod_cast this)
theorem cM_ge_one (D : RatNetwork) (B : ℚ) (hD : D.toPANetwork.WellFormed) :
    1 ≤ cM (toInp D B) := by
  unfold cM
  have hs : 0 ≤ ((toInp D B).E.map (fun e => ecost e (dsum (toInp D B)))).sum := by
    rw [sum_E_toInp]
    refine Finset.sum_nonneg fun e _ => ?_
    have h := hD.2.2.2.2.2.2.2.2 e (dsum (toInp D B)) (by exact_mod_cast dsum_nonneg D B hD)
    rw [← ecost_toInp D B e] at h
    exact_mod_cast h
  have hQ : (0 : ℚ) ≤ (cQ (toInp D B) : ℚ) := Nat.cast_nonneg _
  nlinarith
theorem crad_ge (D : RatNetwork) (B : ℚ) (hD : D.toPANetwork.WellFormed) :
    (1 : ℚ) / 2 ≤ crad (toInp D B) := by
  unfold crad
  have := cY_ge_one (toInp D B); have := cM_ge_one D B hD
  have : (1 : ℚ) ≤ min (cY (toInp D B)) (cM (toInp D B)) := le_min (by linarith) (by linarith)
  linarith
theorem two_pow_cj (I : Inp) :
    32 * (cR I : ℚ) ^ 2 * (cDelta I : ℚ) ^ 4 / (crad I * cm0 I) + 8 * (cR I : ℚ) ^ 2 / crad I <
      2 ^ cj I := by
  set X := 32 * (cR I : ℚ) ^ 2 * (cDelta I : ℚ) ^ 4 / (crad I * cm0 I) + 8 * (cR I : ℚ) ^ 2 / crad I
  have h1 : X ≤ ((⌈X⌉).toNat : ℚ) := by
    have := Int.le_ceil X
    have h2 : ((⌈X⌉).toNat : ℤ) ≥ ⌈X⌉ := Int.self_le_toNat _
    have : (⌈X⌉ : ℚ) ≤ (((⌈X⌉).toNat : ℤ) : ℚ) := by exact_mod_cast h2
    push_cast at this; linarith
  have h2 : (⌈X⌉).toNat < 2 ^ (Nat.size (⌈X⌉).toNat) := Nat.lt_size_self _
  have h3 : ((⌈X⌉).toNat : ℚ) < 2 ^ (Nat.size (⌈X⌉).toNat) := by exact_mod_cast h2
  have h4 : (2 : ℚ) ^ (Nat.size (⌈X⌉).toNat) ≤ 2 ^ cj I := by
    unfold cj
    exact pow_le_pow_right₀ (by norm_num) (Nat.le_succ _)
  linarith
theorem num1 (R r m Δ : ℝ) (j : ℕ) (hr2 : 1 / 2 ≤ r) (hR : 1 ≤ R) (hm : 0 < m)
    (hm1 : m ≤ 1) (hΔ : 1 ≤ Δ) (hX : 32 * R ^ 2 * Δ ^ 4 / (r * m) + 8 * R ^ 2 / r < 2 ^ j) :
    8 * R ^ 2 / r < 2 ^ j ∧ 8 * R ^ 2 / r ^ 2 < 2 ^ j ∧
      2 * R ^ 2 / (r * Real.exp j) < m / (16 * Δ ^ 4) := by
  have hr : 0 < r := by linarith
  have hΔ4 : 1 ≤ Δ ^ 4 := one_le_pow₀ hΔ
  have hR2 : 1 ≤ R ^ 2 := one_le_pow₀ hR
  have hA : 32 * R ^ 2 / r ≤ 32 * R ^ 2 * Δ ^ 4 / (r * m) := by
    rw [div_le_div_iff₀ hr (by positivity)]
    have h1 : r * m ≤ r := by nlinarith
    have h0 : 0 ≤ 32 * R ^ 2 := by positivity
    have e1 := mul_le_mul_of_nonneg_left h1 h0
    have hP : 0 ≤ 32 * R ^ 2 * r := by positivity
    have e2 := mul_le_mul_of_nonneg_left hΔ4 hP
    nlinarith
  have hB8 : 0 ≤ 8 * R ^ 2 / r := by positivity
  have hB32 : 0 ≤ 32 * R ^ 2 / r := by positivity
  refine ⟨by linarith, ?_, ?_⟩
  · have : 8 * R ^ 2 / r ^ 2 ≤ 32 * R ^ 2 / r := by
      rw [div_le_div_iff₀ (by positivity) hr]
      have h4 : 0 ≤ R ^ 2 * (8 * r * (4 * r - 1)) := mul_nonneg (sq_nonneg R) (by nlinarith)
      nlinarith
    have : 8 * R ^ 2 / r ≤ 32 * R ^ 2 / r := by
      apply div_le_div_of_nonneg_right _ hr.le; nlinarith
    linarith
  · have hexp : (2 : ℝ) ^ j ≤ Real.exp j := by
      have h := Real.add_one_le_exp (1 : ℝ)
      calc (2 : ℝ) ^ j ≤ (Real.exp 1) ^ j := pow_le_pow_left₀ (by norm_num) (by linarith) _
        _ = Real.exp j := by rw [← Real.exp_nat_mul]; ring_nf
    have h1 : 32 * R ^ 2 * Δ ^ 4 / (r * m) < Real.exp j := by linarith
    rw [div_lt_iff₀ (by positivity)] at h1
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have hE : 0 < Real.exp j := Real.exp_pos _
    nlinarith [mul_pos hr hE]
theorem num2 (a ε m Δ : ℝ) (hm : 0 < m) (hΔ : 1 ≤ Δ) (hε : ε < m / (16 * Δ ^ 4))
    (ha : m / 2 * a ^ 2 ≤ ε) : |a| < 1 / (2 * Δ ^ 2) := by
  have hΔ4 : 0 < Δ ^ 4 := by positivity
  have h1 : a ^ 2 < 1 / (8 * Δ ^ 4) := by
    rw [lt_div_iff₀ (by positivity)] at hε
    rw [lt_div_iff₀ (by positivity)]
    nlinarith
  have h2 : 1 / (8 * Δ ^ 4) ≤ (1 / (2 * Δ ^ 2)) ^ 2 := by
    rw [div_pow, one_pow, mul_pow, ← pow_mul]
    apply one_div_le_one_div_of_le (by positivity)
    norm_num; nlinarith
  have h3 : a ^ 2 < (1 / (2 * Δ ^ 2)) ^ 2 := lt_of_lt_of_le h1 h2
  exact abs_lt_of_sq_lt_sq h3 (by positivity)
theorem cW_spec (I : Inp) :
    (((ca0 I).map (fun v => |v|)).sum : ℚ) + (cR I : ℚ) ^ 2 * 2 ^ cN I + 1 ≤ cW I := by
  unfold cW
  push_cast
  have h1 := Int.le_ceil (((ca0 I).map (fun v => |v|)).sum)
  have h2 : (⌈((ca0 I).map (fun v => |v|)).sum⌉ : ℤ) ≤
      ((⌈((ca0 I).map (fun v => |v|)).sum⌉).toNat : ℤ) := Int.self_le_toNat _
  have h3 : ((⌈((ca0 I).map (fun v => |v|)).sum⌉ : ℤ) : ℚ) ≤
      (((⌈((ca0 I).map (fun v => |v|)).sum⌉).toNat : ℤ) : ℚ) := by exact_mod_cast h2
  push_cast at h3
  linarith
theorem tI_eq (D : RatNetwork) :
    (⟨D.nE + 2 - 1, by omega⟩ : Fin (D.nE + 2)) = tI D.toPANetwork := by
  ext; simp [tI, RatNetwork.toPANetwork]
theorem approx (D : RatNetwork) (B : ℚ) (hD : D.toPANetwork.WellFormed) (hB : 0 ≤ B)
    (hfeas : ∃ x ∈ (D.toPANetwork.toInst hD).feasible, D.toPANetwork.Gx x ≤ B)
    (q : ℝ) (hq : MinPrice D B hD q) (x : D.toPANetwork.PFlow)
    (hx : x ∈ D.toPANetwork.WEq hD q) (hG : D.toPANetwork.Gx x ≤ B) (e : Fin D.nE) :
    |((einv ((toInp D B).edge e) (getV (ellRun (toInp D B)) e) : ℚ) : ℝ) -
        D.toPANetwork.load x e| < 1 / (2 * (cDelta (toInp D B) : ℝ) ^ 2) := by
  obtain ⟨-, -, hr0, hrR, -, -⟩ := KD_body D B hD hB
  have hr2 : (1 : ℝ) / 2 ≤ (crad (toInp D B) : ℝ) := by
    rw [show (1 : ℝ) / 2 = ((1 / 2 : ℚ) : ℝ) by norm_num]; exact Rat.cast_le.mpr (crad_ge D B hD)
  have hR1 : 1 ≤ cR (toInp D B) := by
    have : (0 : ℝ) < (cR (toInp D B) : ℝ) := lt_of_lt_of_le hr0 hrR
    exact_mod_cast this
  have hm0 := cm0_spec D B hD
  have hm0pos : (0 : ℝ) < (cm0 (toInp D B) : ℝ) := by exact_mod_cast hm0.1
  have hm01 : (cm0 (toInp D B) : ℝ) ≤ 1 := by exact_mod_cast hm0.2.1
  have hΔ : (1 : ℝ) ≤ (cDelta (toInp D B) : ℝ) := by
    have : 1 ≤ cDelta (toInp D B) := Nat.one_le_two_pow
    exact_mod_cast this
  have hX := two_pow_cj (toInp D B)
  have hX' : 32 * (cR (toInp D B) : ℝ) ^ 2 * (cDelta (toInp D B) : ℝ) ^ 4 /
      ((crad (toInp D B) : ℝ) * (cm0 (toInp D B) : ℝ)) +
      8 * (cR (toInp D B) : ℝ) ^ 2 / (crad (toInp D B) : ℝ) < 2 ^ cj (toInp D B) := by
    exact_mod_cast hX
  obtain ⟨hj, hj', hε⟩ := num1 _ _ _ _ _ hr2 (Nat.one_le_cast.mpr hR1) hm0pos hm01 hΔ hX'
  have hrun : ellRun (toInp D B) = ellRunG (D.nE + 2) (cp (toInp D B)) (cN (toInp D B))
      (cW (toInp D B)) (cR (toInp D B)) (ca0 (toInp D B)) (oracle (toInp D B)) := by
    rw [ellRun, toInp_dim]
  have hN : cN (toInp D B) = 4 * (D.nE + 2) ^ 2 * cj (toInp D B) := by rw [cN, toInp_dim]
  have hlen0 : (ca0 (toInp D B)).length = D.nE + 2 := by simp [ca0, toInp_nE]
  obtain ⟨-, hmem, hbest⟩ := ell_main (D.nE + 2) (by omega) (oracle (toInp D B)) (KD D B)
    (ca0 (toInp D B)) hlen0 (crad (toInp D B)) (cR (toInp D B)) hR1 (KD_body D B hD hB)
    (cj (toInp D B)) hj hj' (cN (toInp D B)) (cp (toInp D B)) (cW (toInp D B)) hN rfl
    (cW_spec _)
    (fun z hz h => oracle_none D B hD hB z hz h)
    (fun z d hz h => oracle_some D B hD hB z d hz h)
  rw [← hrun] at hmem hbest
  obtain ⟨zs, hzs, hrec⟩ := KD_opt D B hD hB hfeas q hq x hx hG
  have hbz := hbest zs hzs
  rw [tI_eq] at hbz
  obtain ⟨hy, hμ0, -, -, ht⟩ := hmem
  have hrec' := hrec (fun e => toVec (D.nE + 2) (ellRun (toInp D B)) (yI D.toPANetwork e))
    (toVec (D.nE + 2) (ellRun (toInp D B)) (muI D.toPANetwork)) (fun e => (hy e).1) hμ0
  have hone := le_trans (Finset.single_le_sum (f := fun e => (cm0 (toInp D B) : ℝ) / 2 *
      (D.toPANetwork.load x e - cinv D.toPANetwork e
        (toVec (D.nE + 2) (ellRun (toInp D B)) (yI D.toPANetwork e))) ^ 2)
      (fun i _ => by positivity) (Finset.mem_univ e)) hrec'
  have hval : ((einv ((toInp D B).edge e) (getV (ellRun (toInp D B)) e) : ℚ) : ℝ) =
      cinv D.toPANetwork e (toVec (D.nE + 2) (ellRun (toInp D B)) (yI D.toPANetwork e)) := by
    rw [einv_toInp]; rfl
  rw [hval, abs_sub_comm]
  refine num2 _ _ _ _ hm0pos hΔ hε ?_
  have key : ∀ (A Zs Zt H ε : ℝ), A ≤ Zs - H → Zt ≤ H → Zs - ε ≤ Zt → A ≤ ε :=
    fun A Zs Zt H ε h1 h2 h3 => by linarith
  exact key _ _ _ _ _ hone ht hbz
theorem loadsHat_getV (D : RatNetwork) (B : ℚ) (e : Fin D.nE) :
    getV (loadsHat (toInp D B)) e = ProperEqExtensive.PPADRed.ratRound
      (einv ((toInp D B).edge e) (getV (ellRun (toInp D B)) e)) (cDelta (toInp D B)) := by
  have he : (e : ℕ) < (toInp D B).nE := by rw [toInp_nE]; exact e.2
  simp only [loadsHat, getV, mkV]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range he]
  rfl
theorem core0_correct (D : RatNetwork) (B : ℚ) (hD : D.toPANetwork.WellFormed) (hB : 0 ≤ B)
    (hfeas : ∃ x ∈ (D.toPANetwork.toInst hD).feasible, D.toPANetwork.Gx x ≤ B)
    (q : ℝ) (hq : MinPrice D B hD q) : ((core0 (toInp D B) : ℚ) : ℝ) = q := by
  obtain ⟨-, x, hx, hG⟩ := hq.1
  have hden := fun e => loads_den D B hD hB hfeas q hq x hx hG e
  choose r hr hrd using hden
  have hL : ∀ e : Fin D.nE, getV (loadsHat (toInp D B)) e = r e := by
    intro e
    rw [loadsHat_getV]
    apply ProperEqExtensive.PPADRed.ratRound_spec _ _ _ (hrd e)
    rw [hr e, abs_sub_comm]
    exact approx D B hD hB hfeas q hq x hx hG e
  have hlen : (loadsHat (toInp D B)).length = D.nE := by
    simp [loadsHat, mkV, toInp_nE]
  exact lp_correct D B hD hB hfeas q hq x hx hG _ hlen (fun e => by rw [hL e, hr e])
theorem core_correct (D : RatNetwork) (B : ℚ) (hD : D.toPANetwork.WellFormed) (hB : 0 ≤ B)
    (hfeas : ∃ x ∈ (D.toPANetwork.toInst hD).feasible, D.toPANetwork.Gx x ≤ B)
    (q : ℝ) (hq : MinPrice D B hD q) : ((core (toInp D B) : ℚ) : ℝ) = q := by
  obtain ⟨D', hD', hc, hf', hmp⟩ := relabel D B hD
  rw [core, hc]
  exact core0_correct D' B hD' hB (hf' hfeas) q (hmp q hq)
end CPT2.MAIN
end

open CarbonPricingTraffic
theorem solution (D : RatNetwork) (B : ℚ) (hD : D.toPANetwork.WellFormed) (hB : 0 ≤ B)
    (hfeas : ∃ x ∈ (D.toPANetwork.toInst hD).feasible, D.toPANetwork.Gx x ≤ B)
    (q : ℚ) (hq : IsLeast {s : ℝ | 0 ≤ s ∧ ∃ x ∈ D.toPANetwork.WEq hD s, D.toPANetwork.Gx x ≤ B} (q : ℝ)) :
    CPT2.core (CPT2.toInp D B) = q := by
  have h := CPT2.MAIN.core_correct D B hD hB hfeas q hq
  exact_mod_cast h
