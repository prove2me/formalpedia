-- Prove2me | solution 1 for QuasiStrictNE.lemma_2
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:46:57.872485+00:00
-- url     : https://prove2.me/submissions/e291ab1a-a1ac-490e-aa74-3e95128c8cfc

import Mathlib
import Definitions.hex_22.hex_c1.Def_QuasiStrictNE_Cm
import Definitions.hex_16.hex_00.Def_QuasiStrictNE_Cn
import Definitions.hex_c4.hex_31.Def_QuasiStrictNE_S1
import Definitions.hex_1f.hex_1b.Def_QuasiStrictNE_R2
import Definitions.hex_92.hex_de.Def_QuasiStrictNE_S2
import Definitions.hex_e2.hex_ec.Def_QuasiStrictNE_R1
import Definitions.hex_01.hex_e1.Def_QuasiStrictNE_Tprime

open QuasiStrictNE

-- The sum of positive parts is the maximum of the shifted prefix sums
-- when the list is in decreasing order.
private lemma prefix_le_parts (l : List ℝ) (t : ℝ) (n : ℕ) (hn : n ≤ l.length) :
    (l.take n).sum - n * t ≤ (l.map (fun z => max (z - t) 0)).sum := by
  induction l generalizing n with
  | nil =>
    have : n = 0 := by simpa using hn
    simp [this]
  | cons a l ih =>
    cases n with
    | zero =>
      have h := ih 0 (Nat.zero_le _)
      simp only [List.take_zero, List.sum_nil, Nat.cast_zero, zero_mul, sub_zero] at h ⊢
      rw [List.map_cons, List.sum_cons]
      exact add_nonneg (le_max_right _ _) h
    | succ n =>
      have h := ih n (by simpa using hn)
      rw [List.take_succ_cons, List.sum_cons, List.map_cons, List.sum_cons, Nat.cast_succ]
      linarith only [h, le_max_left (a - t) 0]

private lemma parts_eq_prefix (l : List ℝ) (t : ℝ) (hs : l.Pairwise (· ≥ ·)) :
    ∃ n ≤ l.length, (l.map (fun z => max (z - t) 0)).sum = (l.take n).sum - n * t := by
  induction l with
  | nil => exact ⟨0, le_rfl, by simp⟩
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.pairwise_cons.mp hs
    by_cases h : t ≤ a
    · obtain ⟨n, hn, he⟩ := ih hl
      refine ⟨n + 1, Nat.succ_le_succ hn, ?_⟩
      rw [List.map_cons, List.sum_cons, max_eq_left (sub_nonneg.mpr h), he,
        List.take_succ_cons, List.sum_cons, Nat.cast_succ]
      ring
    · refine ⟨0, Nat.zero_le _, ?_⟩
      simp only [List.take_zero, List.sum_nil, Nat.cast_zero, zero_mul, sub_zero]
      apply List.sum_eq_zero
      intro b hb
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hb
      apply max_eq_right
      apply sub_nonpos.mpr
      apply le_trans _ (le_of_not_ge h)
      rcases List.mem_cons.mp hz with rfl | hz
      · exact le_rfl
      · exact ha z hz

private lemma proj_mem {k : ℕ} (hk : 1 ≤ k) (z : Fin k → ℝ) :
    Proj k z ∈ stdSimplex ℝ (Fin k) := by
  let _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  let l := (Finset.univ.val.map z).sort (· ≥ ·)
  have hl : l.length = k := by simp [l]
  let f (a : Fin k) := ((l.take (a.val + 1)).sum - 1) / ((a.val : ℝ) + 1)
  let t := tk k z
  let g := fun v : ℝ => max (v - t) 0
  have hsum : (∑ i, Proj k z i) = (l.map g).sum := by
    rw [← Multiset.sum_coe]
    change _ = (Multiset.map g (↑l : Multiset ℝ)).sum
    dsimp only [l]
    rw [Multiset.sort_eq, Multiset.map_map]
    rfl
  refine ⟨fun i => le_max_right _ _, ?_⟩
  rw [hsum]
  apply le_antisymm
  · obtain ⟨n, hn, he⟩ := parts_eq_prefix l t (Multiset.pairwise_sort _ _)
    rw [he]
    cases n with
    | zero => simp
    | succ n =>
      let a : Fin k := ⟨n, by omega⟩
      have h : f a ≤ t := le_ciSup (Finite.bddAbove_range f) a
      change ((l.take (n + 1)).sum - 1) / ((n : ℝ) + 1) ≤ t at h
      have h' := (div_le_iff₀ (by positivity : (0 : ℝ) < n + 1)).mp h
      rw [Nat.cast_succ]
      linarith only [h']
  · obtain ⟨a, ha⟩ := exists_eq_ciSup_of_finite (f := f)
    change ((l.take (a.val + 1)).sum - 1) / ((a.val : ℝ) + 1) = t at ha
    have h := (div_eq_iff (by positivity : (a.val : ℝ) + 1 ≠ 0)).mp ha
    have h' := prefix_le_parts l t (a.val + 1) (by rw [hl]; exact a.isLt)
    rw [Nat.cast_succ] at h'
    dsimp only [g]
    linarith only [h, h']

private lemma eq_of_simplex_le {k : ℕ} {v w : Fin k → ℝ}
    (hv : v ∈ stdSimplex ℝ (Fin k)) (hw : w ∈ stdSimplex ℝ (Fin k))
    (h : ∀ i, v i ≤ w i) : v = w := by
  funext i
  exact (Finset.sum_eq_sum_iff_of_le (fun j _ => h j)).mp
    (hv.2.trans hw.2.symm) i (Finset.mem_univ _)

private lemma fixed_proj_eq {k : ℕ} {x s r : Fin k → ℝ}
    (hs : s ∈ stdSimplex ℝ (Fin k)) (hr : r ∈ stdSimplex ℝ (Fin k))
    (hz : ∀ i, x i = 0 → s i = 0) (h : Proj k (x + r - s) = x) :
    s = r := by
  let t := tk k (x + r - s)
  have he (i : Fin k) : max (x i + r i - s i - t) 0 = x i := congrFun h i
  rcases le_total t 0 with ht | ht
  · symm
    apply eq_of_simplex_le hr hs
    intro i
    have hi := (le_max_left _ _).trans (he i).le
    linarith only [hi, ht]
  · apply eq_of_simplex_le hs hr
    intro i
    rcases le_total 0 (x i + r i - s i - t) with hi | hi
    · have hi' := (max_eq_left hi).symm.trans (he i)
      linarith only [hi', ht]
    · rw [hz i ((he i).symm.trans (max_eq_right hi))]
      exact hr.1 i

-- A simplex cut out by further linear inequalities. The list of constraints
-- includes all the coordinates, so that every feasible point is nonnegative.
section Polytope

variable {d : ℕ} {ι : Type} [Fintype ι]
variable (L : ι → (Fin d → ℝ) →ₗ[ℝ] ℝ)

private def region : Set (Fin d → ℝ) :=
  {x | (∑ j, x j) = 1 ∧ ∀ i, 0 ≤ L i x}

private def faceAt (x : Fin d → ℝ) : Set (Fin d → ℝ) :=
  {y ∈ region L | ∀ i, L i x = 0 → L i y = 0}

private noncomputable def positiveAt (x : Fin d → ℝ) : Finset ι :=
  Finset.univ.filter (fun i => 0 < L i x)

private lemma faceAt_isFace {x : Fin d → ℝ} (hx : x ∈ region L) :
    ProxFlatIP.IsFace (region L) (faceAt L x) := by
  let I := Finset.univ.filter (fun i => L i x = 0)
  let f := ∑ i ∈ I, L i
  have hf (y : Fin d → ℝ) : f y = ∑ i ∈ I, L i y := LinearMap.sum_apply I L y
  have hn (y) (hy : y ∈ region L) : 0 ≤ f y := by
    rw [hf]
    exact Finset.sum_nonneg fun i _ => hy.2 i
  have hzero (y) (hy : y ∈ region L) : f y = 0 ↔ ∀ i, L i x = 0 → L i y = 0 := by
    rw [hf, Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hy.2 i)]
    simp [I]
  refine ⟨⟨x, hx, fun _ h => h⟩, fun _ => ⟨LinearMap.toContinuousLinearMap (-f), ?_⟩⟩
  ext y
  change (y ∈ region L ∧ ∀ i, L i x = 0 → L i y = 0) ↔
    (y ∈ region L ∧ ∀ z ∈ region L, -f z ≤ -f y)
  constructor
  · rintro ⟨hy, he⟩
    refine ⟨hy, fun z hz => neg_le_neg ?_⟩
    rw [(hzero y hy).mpr he]
    exact hn z hz
  · rintro ⟨hy, he⟩
    refine ⟨hy, (hzero y hy).mp ?_⟩
    have h := neg_le_neg_iff.mp (he x hx)
    rw [(hzero x hx).mpr (fun _ h => h)] at h
    exact le_antisymm h (hn y hy)

omit [Fintype ι] in
private lemma region_mem_simplex
    (hc : ∀ j, ∃ i, ∀ v, L i v = v j) {v : Fin d → ℝ} (hv : v ∈ region L) :
    v ∈ stdSimplex ℝ (Fin d) := by
  refine ⟨fun j => ?_, hv.1⟩
  obtain ⟨i, hi⟩ := hc j
  rw [← hi v]
  exact hv.2 i

-- Subtract the largest possible multiple of z without violating a constraint.
private lemma min_ratio (hc : ∀ j, ∃ i, ∀ v, L i v = v j)
    {x z : Fin d → ℝ} (hx : x ∈ region L) (hz : z ∈ faceAt L x) (hne : x ≠ z) :
    ∃ a : ℝ, 0 ≤ a ∧ a < 1 ∧ (∀ i, a * L i z ≤ L i x) ∧
      ∃ i, 0 < L i z ∧ a * L i z = L i x := by
  have hlt : ∃ j, x j < z j := by
    by_contra! h
    exact hne (eq_of_simplex_le (region_mem_simplex L hc hz.1)
      (region_mem_simplex L hc hx) h).symm
  obtain ⟨j, hj⟩ := hlt
  obtain ⟨k, hk⟩ := hc j
  rw [← hk x, ← hk z] at hj
  have hkz := (hx.2 k).trans_lt hj
  have hk' : k ∈ positiveAt L z := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkz⟩
  obtain ⟨i, hi, hmin⟩ := (positiveAt L z).exists_min_image
    (fun i => L i x / L i z) ⟨k, hk'⟩
  have hi' := (Finset.mem_filter.mp hi).2
  refine ⟨L i x / L i z, div_nonneg (hx.2 i) hi'.le,
    (hmin k hk').trans_lt ((div_lt_one hkz).mpr hj), ?_,
    i, hi', div_mul_cancel₀ _ hi'.ne'⟩
  intro b
  rcases (hz.1.2 b).eq_or_lt with hb | hb
  · rw [← hb, mul_zero]
    exact hx.2 b
  · exact (le_div_iff₀ hb).mp (hmin b (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩))

private lemma smaller_face (hc : ∀ j, ∃ i, ∀ v, L i v = v j)
    {x z : Fin d → ℝ} (hx : x ∈ region L) (hz : z ∈ faceAt L x) (hne : x ≠ z) :
    ∃ (y : Fin d → ℝ) (a : ℝ), 0 ≤ a ∧ a < 1 ∧ x = a • z + (1 - a) • y ∧
      y ∈ region L ∧ faceAt L y ⊆ faceAt L x ∧ z ∉ faceAt L y ∧
      (positiveAt L y).card < (positiveAt L x).card := by
  obtain ⟨a, ha, ha', hle, i, hi, he⟩ := min_ratio L hc hx hz hne
  let y := (1 - a)⁻¹ • (x - a • z)
  have hpos : 0 < 1 - a := sub_pos.mpr ha'
  have hy (b : ι) : L b y = (1 - a)⁻¹ * (L b x - a * L b z) := by
    simp only [y, map_smul, map_sub, smul_eq_mul]
  have hy0 (b : ι) (hb : L b x = 0) : L b y = 0 := by
    rw [hy, hb, hz.2 b hb, mul_zero, sub_zero, mul_zero]
  have hyi : L i y = 0 := by rw [hy, he, sub_self, mul_zero]
  refine ⟨y, a, ha, ha', ?_, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · dsimp only [y]
    rw [smul_inv_smul₀ hpos.ne', add_sub_cancel]
  · simp only [y, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, hx.1, hz.1.1, mul_one,
      inv_mul_cancel₀ hpos.ne']
  · intro b
    rw [hy]
    exact mul_nonneg (inv_nonneg.mpr hpos.le) (sub_nonneg.mpr (hle b))
  · exact fun _ hw => ⟨hw.1, fun b hb => hw.2 b (hy0 b hb)⟩
  · exact fun h => hi.ne' (h.2 i hyi)
  · apply Finset.card_lt_card
    have hsub : positiveAt L y ⊆ positiveAt L x := by
      intro b hb
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hx.2 b).lt_of_ne ?_⟩
      exact fun h => (Finset.mem_filter.mp hb).2.ne' (hy0 b h.symm)
    refine (Finset.ssubset_iff_of_subset hsub).mpr ⟨i, ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (hx.2 i).lt_of_ne (fun h => hi.ne' (hz.2 i h.symm))⟩
    · exact fun h => (Finset.mem_filter.mp h).2.ne' hyi

end Polytope

section Chains

variable {d : ℕ} {C : Set (Set (Fin d → ℝ))} {p : Set (Fin d → ℝ) → (Fin d → ℝ)}

private def representedUnder (C : Set (Set (Fin d → ℝ))) (p : Set (Fin d → ℝ) → (Fin d → ℝ))
    (F : Set (Fin d → ℝ)) (x : Fin d → ℝ) : Prop :=
  ∃ (σ : Finset (Set (Fin d → ℝ))) (w : Set (Fin d → ℝ) → ℝ), IsFaceChain C σ ∧
    (∀ G ∈ σ, 0 ≤ w G) ∧ ∑ G ∈ σ, w G = 1 ∧ x = ∑ G ∈ σ, w G • p G ∧
    ∀ G ∈ σ, G ⊆ F

private lemma represented_insert {F G : Set (Fin d → ℝ)} {y : Fin d → ℝ} {a : ℝ}
    (hF : F ∈ C) (hGF : G ⊆ F) (hFG : ¬ F ⊆ G)
    (ha : 0 ≤ a) (ha' : a < 1) (hy : representedUnder C p G y) :
    representedUnder C p F (a • p F + (1 - a) • y) := by
  classical
  obtain ⟨σ, w, hσ, hw, hs, he, hsub⟩ := hy
  have hnot : F ∉ σ := fun h => hFG (hsub F h)
  have htop (H) (hh : H ∈ σ) : H ⊆ F := (hsub H hh).trans hGF
  let v := fun H => if H = F then a else (1 - a) * w H
  have hv (H) (hh : H ∈ σ) : v H = (1 - a) * w H :=
    if_neg (show H ≠ F by rintro rfl; contradiction)
  have hvF : v F = a := if_pos rfl
  refine ⟨insert F σ, v, ⟨Finset.insert_nonempty _ _, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [Finset.coe_insert]
    exact Set.insert_subset hF hσ.2.1
  · rw [Finset.coe_insert]
    exact hσ.2.2.insert fun H hh _ => Or.inr (htop H hh)
  · intro H hh
    rcases Finset.mem_insert.mp hh with rfl | hh
    · exact hvF.symm ▸ ha
    · rw [hv H hh]
      exact mul_nonneg (sub_nonneg.mpr ha'.le) (hw H hh)
  · rw [Finset.sum_insert hnot, hvF, Finset.sum_congr rfl hv, ← Finset.mul_sum, hs, mul_one,
      add_sub_cancel]
  · rw [Finset.sum_insert hnot, hvF, he, Finset.smul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro H hh
    rw [hv H hh, mul_smul]
  · intro H hh
    rcases Finset.mem_insert.mp hh with rfl | hh
    · exact Set.Subset.rfl
    · exact htop H hh

private lemma region_covered {ι : Type} [Fintype ι] (L : ι → (Fin d → ℝ) →ₗ[ℝ] ℝ)
    (hc : ∀ j, ∃ i, ∀ v, L i v = v j)
    (hC : ∀ F, ProxFlatIP.IsFace (region L) F → F ∈ C)
    (hp : ∀ F ∈ C, p F ∈ intrinsicInterior ℝ F)
    {x : Fin d → ℝ} (hx : x ∈ region L) : representedUnder C p (faceAt L x) x := by
  classical
  generalize he : (positiveAt L x).card = n
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    have hF := hC _ (faceAt_isFace L hx)
    have hz : p (faceAt L x) ∈ faceAt L x := intrinsicInterior_subset (hp _ hF)
    by_cases h : x = p (faceAt L x)
    · refine ⟨{faceAt L x}, fun _ => 1, ⟨Finset.singleton_nonempty _, ?_, ?_⟩,
        fun _ _ => zero_le_one, by simp, ?_, ?_⟩
      · simpa using hF
      · simp
      · simpa using h
      · simp
    obtain ⟨y, a, ha, ha', hxy, hy, hsub, hn, hlt⟩ := smaller_face L hc hx hz h
    have hrep := ih _ (hlt.trans_eq he) hy rfl
    have hfull := represented_insert hF hsub (fun h => hn (h hz)) ha ha' hrep
    rw [← hxy] at hfull
    exact hfull

end Chains

section Game

variable {d e : ℕ}

-- Both players' best-response regions have the same description in terms
-- of the linear map from the opponent's strategy to the pure payoffs.
private noncomputable def best (v : Fin e → ℝ) : Finset (Fin e) :=
  Finset.univ.filter (fun i => ∀ j, v j ≤ v i)

private lemma best_nonempty (he : 1 ≤ e) (v : Fin e → ℝ) : (best v).Nonempty := by
  obtain ⟨i, hi, h⟩ := Finset.univ.exists_max_image v ⟨⟨0, he⟩, Finset.mem_univ _⟩
  exact ⟨i, Finset.mem_filter.mpr ⟨hi, fun j => h j (Finset.mem_univ _)⟩⟩

private lemma supp_nonempty {v : Fin d → ℝ} (hv : v ∈ stdSimplex ℝ (Fin d)) :
    (supp v).Nonempty := by
  have h : ∃ i, 0 < v i := by
    by_contra! h
    have hz : ∑ i, v i = 0 := Finset.sum_eq_zero fun i _ => le_antisymm (h i) (hv.1 i)
    exact zero_ne_one (hz.symm.trans hv.2)
  obtain ⟨i, hi⟩ := h
  exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩

variable (M : (Fin d → ℝ) →ₗ[ℝ] (Fin e → ℝ))

private def bestRegion (j : Fin e) : Set (Fin d → ℝ) :=
  {x | x ∈ stdSimplex ℝ (Fin d) ∧ j ∈ best (M x)}

private def faces : Set (Set (Fin d → ℝ)) :=
  {F | ∃ j, (bestRegion M j).Nonempty ∧ ProxFlatIP.IsFace (bestRegion M j) F}

private noncomputable def constraints (j : Fin e) :
    Fin d ⊕ Fin e → (Fin d → ℝ) →ₗ[ℝ] ℝ
  | .inl i => LinearMap.proj i
  | .inr k =>
    let coord : Fin e → (Fin e → ℝ) →ₗ[ℝ] ℝ := fun i => LinearMap.proj i
    (coord j - coord k).comp M

private lemma constraints_region (j : Fin e) :
    region (constraints M j) = bestRegion M j := by
  ext v
  constructor
  · rintro ⟨hs, h⟩
    refine ⟨⟨fun i => h (.inl i), hs⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    exact fun k => sub_nonneg.mp (h (.inr k))
  · rintro ⟨hv, hj⟩
    refine ⟨hv.2, ?_⟩
    rintro (i | k)
    · exact hv.1 i
    · exact sub_nonneg.mpr ((Finset.mem_filter.mp hj).2 k)

variable (p : Set (Fin d → ℝ) → (Fin d → ℝ))

private lemma game_covered (he : 1 ≤ e) (hp : ∀ F ∈ faces M, p F ∈ intrinsicInterior ℝ F)
    {x : Fin d → ℝ} (hx : x ∈ stdSimplex ℝ (Fin d)) :
    ∃ (σ : Finset (Set (Fin d → ℝ))) (w : Set (Fin d → ℝ) → ℝ), IsFaceChain (faces M) σ ∧
      (∀ F ∈ σ, 0 ≤ w F) ∧ ∑ F ∈ σ, w F = 1 ∧ x = ∑ F ∈ σ, w F • p F := by
  obtain ⟨j, hj⟩ := best_nonempty he (M x)
  have hxj : x ∈ bestRegion M j := ⟨hx, hj⟩
  have hc : ∀ F, ProxFlatIP.IsFace (region (constraints M j)) F → F ∈ faces M := by
    rw [constraints_region]
    exact fun _ hF => ⟨j, ⟨x, hxj⟩, hF⟩
  have hx' : x ∈ region (constraints M j) := by rwa [constraints_region]
  obtain ⟨σ, w, hσ, hw, hs, hsum, _⟩ := region_covered (constraints M j)
    (fun i => ⟨.inl i, fun _ => rfl⟩) hc hp hx'
  exact ⟨σ, w, hσ, hw, hs, hsum⟩

private lemma ell_mem {I : Finset (Fin e)} (hI : I.Nonempty) :
    ell e I ∈ stdSimplex ℝ (Fin e) := by
  have hc : (I.card : ℝ) ≠ 0 := by exact_mod_cast hI.card_pos.ne'
  refine ⟨fun i => ?_, ?_⟩
  · unfold ell
    split <;> positivity
  · unfold ell
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
      one_div, mul_inv_cancel₀ hc]

private lemma combo_mem {α : Type} {σ : Finset α} {w : α → ℝ}
    (hw : ∀ F ∈ σ, 0 ≤ w F) (hs : ∑ F ∈ σ, w F = 1) (I : α → Finset (Fin e))
    (hI : ∀ F ∈ σ, (I F).Nonempty) :
    (∑ F ∈ σ, w F • ell e (I F)) ∈ stdSimplex ℝ (Fin e) := by
  refine ⟨fun i => ?_, ?_⟩
  · rw [Finset.sum_apply]
    exact Finset.sum_nonneg fun F hF => mul_nonneg (hw F hF) ((ell_mem (hI F hF)).1 i)
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    refine Eq.trans (Finset.sum_congr rfl ?_) hs
    intro F hF
    rw [← Finset.mul_sum, (ell_mem (hI F hF)).2, mul_one]

private lemma combo_zero {σ : Finset (Set (Fin d → ℝ))} {w : Set (Fin d → ℝ) → ℝ}
    (hw : ∀ F ∈ σ, 0 ≤ w F) (hp : ∀ F ∈ σ, p F ∈ stdSimplex ℝ (Fin d))
    {x : Fin d → ℝ} (hx : x = ∑ F ∈ σ, w F • p F) (i : Fin d) (hi : x i = 0) :
    (∑ F ∈ σ, w F • ell d (supp (p F))) i = 0 := by
  rw [hx, Finset.sum_apply] at hi
  simp only [Pi.smul_apply, smul_eq_mul] at hi
  have hn (F) (hF : F ∈ σ) : 0 ≤ w F * p F i := mul_nonneg (hw F hF) ((hp F hF).1 i)
  rw [Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro F hF
  rcases mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg hn).mp hi F hF) with h | h
  · simp [h]
  · simp [ell, supp, h]

private lemma game_properties (he : 1 ≤ e) (hp : ∀ F ∈ faces M, p F ∈ intrinsicInterior ℝ F)
    {x : Fin d → ℝ} (hx : x ∈ stdSimplex ℝ (Fin d)) :
    let s := simplicialExt (faces M) p (fun F => ell d (supp (p F))) x
    let r := simplicialExt (faces M) p (fun F => ell e (best (M (p F)))) x
    s ∈ stdSimplex ℝ (Fin d) ∧ (∀ i, x i = 0 → s i = 0) ∧ r ∈ stdSimplex ℝ (Fin e) := by
  have h := game_covered M p he hp hx
  obtain ⟨hσ, hw, hs, hsum⟩ := h.choose_spec.choose_spec
  have hv (F) (hF : F ∈ h.choose) : p F ∈ stdSimplex ℝ (Fin d) := by
    have hF' : F ∈ faces M := hσ.2.1 hF
    have hmem := intrinsicInterior_subset (hp F hF')
    obtain ⟨j, _, hf⟩ := hF'
    exact (hf.2.subset hmem).1
  dsimp only
  unfold simplicialExt
  simp only [dif_pos h]
  exact ⟨combo_mem hw hs _ (fun F hF => supp_nonempty (hv F hF)),
    combo_zero p hw hv hsum, combo_mem hw hs _ (fun _ _ => best_nonempty he _)⟩

end Game

theorem solution {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (A B : Matrix (Fin m) (Fin n) ℝ)
    (p : Set (Fin m → ℝ) → (Fin m → ℝ)) (q : Set (Fin n → ℝ) → (Fin n → ℝ))
    (hp : ∀ F ∈ Cm B, p F ∈ intrinsicInterior ℝ F)
    (hq : ∀ G ∈ Cn A, q G ∈ intrinsicInterior ℝ G)
    (x : Fin m → ℝ) (y : Fin n → ℝ) (hfix : Tprime A B p q (x, y) = (x, y)) :
    S1 B p x = R1 A q y ∧ S2 A q y = R2 B p x := by
  have hx : Proj m (x + R1 A q y - S1 B p x) = x := congrArg Prod.fst hfix
  have hy : Proj n (y + R2 B p x - S2 A q y) = y := congrArg Prod.snd hfix
  have hx' : x ∈ stdSimplex ℝ (Fin m) := hx ▸ proj_mem hm _
  have hy' : y ∈ stdSimplex ℝ (Fin n) := hy ▸ proj_mem hn _
  obtain ⟨hs₁, hz₁, hr₂⟩ := game_properties B.vecMulLinear p hn hp hx'
  obtain ⟨hs₂, hz₂, hr₁⟩ := game_properties A.mulVecLin q hm hq hy'
  exact ⟨fixed_proj_eq hs₁ hr₁ hz₁ hx, fixed_proj_eq hs₂ hr₂ hz₂ hy⟩
