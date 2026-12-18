-- Prove2me | solution 1 for DemandTypeContracts.lemma_5_2_forward
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:24:25.300776+00:00
-- url     : https://prove2.me/submissions/e47addaf-2896-42c1-863c-0496bf2bf075

import Definitions.hex_db.hex_ee.Def_DemandTypeContracts_Model
import Mathlib

open scoped BigOperators

namespace DemandTypeContracts

/-- A finite family of positive reals has a positive common lower bound. -/
theorem exists_pos_lower_bound {ι : Type} [Fintype ι] (P : ι → Prop) (a : ι → ℝ)
    (h : ∀ i, P i → 0 < a i) : ∃ g : ℝ, 0 < g ∧ ∀ i, P i → g ≤ a i := by
  classical
  by_cases hs : (Finset.univ.filter P).Nonempty
  · refine ⟨(Finset.univ.filter P).inf' hs a, ?_, ?_⟩
    · obtain ⟨i, hi, hia⟩ := Finset.exists_mem_eq_inf' hs a
      rw [hia]
      exact h i (Finset.mem_filter.mp hi).2
    · intro i hi
      exact Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
  · refine ⟨1, one_pos, fun i hi => ?_⟩
    exact absurd ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩ hs

theorem exists_demanded {n : ℕ} (f : Valuation n) (p : Price n) :
    ∃ S, IsDemanded f p S := by
  obtain ⟨S, -, hS⟩ := Finset.exists_max_image Finset.univ (buyerUtility f p)
    Finset.univ_nonempty
  exact ⟨S, fun T => hS T (Finset.mem_univ _)⟩

theorem bundleCost_eq_sum_indicator {n : ℕ} (p : Price n) (S : Bundle n) :
    bundleCost p S = ∑ i, p i * ((indicator S i : ℤ) : ℝ) := by
  classical
  unfold bundleCost indicator
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => i ∈ S)]
  have h1 : ∑ i ∈ Finset.univ.filter (fun i => i ∈ S),
      p i * (((if i ∈ S then (1 : ℤ) else 0 : ℤ)) : ℝ) = ∑ i ∈ S, p i := by
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    simp [hi]
  have h2 : ∑ i ∈ Finset.univ.filter (fun i => i ∉ S),
      p i * (((if i ∈ S then (1 : ℤ) else 0 : ℤ)) : ℝ) = 0 := by
    refine Finset.sum_eq_zero (fun i hi => ?_)
    simp [(Finset.mem_filter.mp hi).2]
  rw [h1, h2, add_zero]

theorem bundleCost_sub_le {n : ℕ} (p q : Price n) (S : Bundle n) :
    |bundleCost q S - bundleCost p S| ≤ n * dist q p := by
  unfold bundleCost
  rw [← Finset.sum_sub_distrib]
  calc |∑ i ∈ S, (q i - p i)| ≤ ∑ i ∈ S, |q i - p i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ S, dist q p := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        rw [← Real.dist_eq]
        exact dist_le_pi_dist q p i
    _ = S.card * dist q p := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ n * dist q p := by
        apply mul_le_mul_of_nonneg_right _ dist_nonneg
        have := Finset.card_le_univ S
        simp only [Fintype.card_fin] at this
        exact_mod_cast this

theorem indicator_sub_ternary {n : ℕ} (S T : Bundle n) :
    IsTernary (fun i => indicator S i - indicator T i) := by
  intro i
  unfold indicator
  by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp [hS, hT]

theorem indicator_sub_ne_zero {n : ℕ} {S T : Bundle n} (h : S ≠ T) :
    (fun i => indicator S i - indicator T i : SignedVector n) ≠ 0 := by
  intro h0
  apply h
  ext i
  have := congrFun h0 i
  unfold indicator at this
  by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp_all

/-- Lemma D.2 (⇐): if exactly two bundles `S ≠ T` are demanded at `p`, then `χ_S - χ_T` is a
facet normal. -/
theorem facetNormal_of_demandSet_pair_aux {n : ℕ} (f : Valuation n) (p : Price n)
    (S T : Bundle n) (hST : S ≠ T) (hD : demandSet f p = {S, T}) :
    IsFacetNormal f (fun i => indicator S i - indicator T i) := by
  classical
  refine ⟨indicator_sub_ternary S T, indicator_sub_ne_zero hST, p, ?_⟩
  have hSd : IsDemanded f p S := by
    have : S ∈ demandSet f p := by rw [hD]; simp
    exact this
  have hTd : IsDemanded f p T := by
    have : T ∈ demandSet f p := by rw [hD]; simp
    exact this
  set m := buyerUtility f p S with hm
  have hTm : buyerUtility f p T = m := le_antisymm (hSd T) (hTd S)
  have hX : ∀ X, X ≠ S ∧ X ≠ T → 0 < m - buyerUtility f p X := by
    rintro X ⟨hXS, hXT⟩
    have hnot : ¬ IsDemanded f p X := by
      intro hXd
      have : X ∈ demandSet f p := hXd
      rw [hD] at this
      simp at this
      tauto
    unfold IsDemanded at hnot
    push_neg at hnot
    obtain ⟨Y, hY⟩ := hnot
    have := hSd Y
    linarith
  obtain ⟨g, hg, hgX⟩ := exists_pos_lower_bound _ _ hX
  refine ⟨g / (2 * (n + 1)), by positivity, fun q hq => ?_⟩
  have hn : (n : ℝ) * dist q p < g / 2 := by
    have h1 : (n : ℝ) * dist q p ≤ n * (g / (2 * (n + 1))) :=
      mul_le_mul_of_nonneg_left hq.le (Nat.cast_nonneg n)
    have h2 : (n : ℝ) * (g / (2 * (n + 1))) < g / 2 := by
      rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  have hcost : ∀ X, |bundleCost q X - bundleCost p X| < g / 2 := fun X =>
    lt_of_le_of_lt (bundleCost_sub_le p q X) hn
  -- every bundle other than S, T is strictly worse than S at q
  have hworse : ∀ X, X ≠ S ∧ X ≠ T → buyerUtility f q X < buyerUtility f q S := by
    intro X hXST
    have h1 := hgX X hXST
    have h2 := abs_lt.mp (hcost X)
    have h3 := abs_lt.mp (hcost S)
    unfold buyerUtility at *
    linarith [h2.1, h2.2, h3.1, h3.2]
  have hsub : demandSet f q ⊆ {S, T} := by
    intro X hX
    by_contra hXn
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hXn
    have := hworse X hXn
    have := hX S
    linarith
  -- the utility difference is the normal dot product
  have hdiff : buyerUtility f q S - buyerUtility f q T =
      -normalDot (q - p) (fun i => indicator S i - indicator T i) := by
    have hS := bundleCost_eq_sum_indicator q S
    have hT := bundleCost_eq_sum_indicator q T
    have hS' := bundleCost_eq_sum_indicator p S
    have hT' := bundleCost_eq_sum_indicator p T
    have hpm : buyerUtility f p S = buyerUtility f p T := by rw [hTm]
    unfold buyerUtility at hpm ⊢
    unfold normalDot
    have : ∑ i, (q - p) i * (((indicator S i - indicator T i : ℤ)) : ℝ) =
        (∑ i, q i * ((indicator S i : ℤ) : ℝ) - ∑ i, q i * ((indicator T i : ℤ) : ℝ)) -
        (∑ i, p i * ((indicator S i : ℤ) : ℝ) - ∑ i, p i * ((indicator T i : ℤ) : ℝ)) := by
      simp only [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp only [Pi.sub_apply, Int.cast_sub]
      ring
    rw [this, ← hS, ← hT, ← hS', ← hT']
    linarith
  unfold locus
  simp only [Set.mem_setOf_eq]
  constructor
  · intro h1
    -- both S and T are demanded at q
    have hfin : (demandSet f q).Finite := Set.toFinite _
    have hboth : demandSet f q = {S, T} := by
      apply Set.eq_of_subset_of_ncard_le hsub _ (Set.toFinite _)
      rw [Set.ncard_pair hST]
      omega
    have hSq : IsDemanded f q S := by
      have : S ∈ demandSet f q := by rw [hboth]; simp
      exact this
    have hTq : IsDemanded f q T := by
      have : T ∈ demandSet f q := by rw [hboth]; simp
      exact this
    have := le_antisymm (hSq T) (hTq S)
    linarith
  · intro h0
    have heq : buyerUtility f q S = buyerUtility f q T := by linarith
    obtain ⟨Y, hY⟩ := exists_demanded f q
    have hY' : Y = S ∨ Y = T := by
      have := hsub (show Y ∈ demandSet f q from hY)
      simpa using this
    have hSq : IsDemanded f q S := by
      rcases hY' with rfl | rfl
      · exact hY
      · intro Z; rw [heq]; exact hY Z
    have hTq : IsDemanded f q T := by
      intro Z; rw [← heq]; exact hSq Z
    have hboth : demandSet f q = {S, T} := by
      apply Set.Subset.antisymm hsub
      intro X hX
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hX
      rcases hX with rfl | rfl
      · exact hSq
      · exact hTq
    rw [hboth, Set.ncard_pair hST]
    norm_num

end DemandTypeContracts


/-! # Upper envelopes of finitely many lines

Lines `t ↦ t * a X - b X` indexed by a finite type. -/

namespace Env1D

variable {ι : Type} [Fintype ι]

/-- `S` is a maximizer at `t`. -/
def IsMax (a b : ι → ℝ) (t : ℝ) (S : ι) : Prop := ∀ T, t * a T - b T ≤ t * a S - b S

/-- `t` is a kink: two maximizers with different slopes. -/
def IsKink (a b : ι → ℝ) (t : ℝ) : Prop :=
  ∃ S T, IsMax a b t S ∧ IsMax a b t T ∧ a S ≠ a T

theorem exists_max [Nonempty ι] (a b : ι → ℝ) (t : ℝ) : ∃ S, IsMax a b t S := by
  obtain ⟨S, -, hS⟩ := Finset.exists_max_image Finset.univ (fun X => t * a X - b X)
    Finset.univ_nonempty
  exact ⟨S, fun T => hS T (Finset.mem_univ _)⟩

/-- a maximizer of maximal slope -/
theorem exists_max_maxslope [Nonempty ι] (a b : ι → ℝ) (t : ℝ) :
    ∃ S, IsMax a b t S ∧ ∀ X, IsMax a b t X → a X ≤ a S := by
  classical
  obtain ⟨S0, hS0⟩ := exists_max a b t
  have hne : (Finset.univ.filter (fun X => IsMax a b t X)).Nonempty :=
    ⟨S0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS0⟩⟩
  obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image _ a hne
  exact ⟨S, (Finset.mem_filter.mp hS).2,
    fun X hX => hmax X (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hX⟩)⟩

/-- a maximizer of minimal slope -/
theorem exists_max_minslope [Nonempty ι] (a b : ι → ℝ) (t : ℝ) :
    ∃ S, IsMax a b t S ∧ ∀ X, IsMax a b t X → a S ≤ a X := by
  classical
  obtain ⟨S0, hS0⟩ := exists_max a b t
  have hne : (Finset.univ.filter (fun X => IsMax a b t X)).Nonempty :=
    ⟨S0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS0⟩⟩
  obtain ⟨S, hS, hmin⟩ := Finset.exists_min_image _ a hne
  exact ⟨S, (Finset.mem_filter.mp hS).2,
    fun X hX => hmin X (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hX⟩)⟩

theorem slope_mono {a b : ι → ℝ} {t1 t2 : ℝ} {S T : ι} (hS : IsMax a b t1 S)
    (hT : IsMax a b t2 T) (h12 : t1 < t2) : a S ≤ a T := by
  have h1 := hS T
  have h2 := hT S
  nlinarith

theorem same_line {a b : ι → ℝ} {t1 t2 : ℝ} {S T : ι} (hS : IsMax a b t1 S)
    (hT : IsMax a b t2 T) (hab : a S = a T) : b S = b T := by
  have h1 := hS T
  have h2 := hT S
  rw [hab] at h1 h2
  linarith

/-- If `X` has the same value as a maximizer, it is a maximizer. -/
theorem isMax_of_eq {a b : ι → ℝ} {t : ℝ} {S X : ι} (hS : IsMax a b t S)
    (h : t * a X - b X = t * a S - b S) : IsMax a b t X := by
  intro T; rw [h]; exact hS T

/-- Strict kink lemma: if `S` is the maximal-slope maximizer at `t1`, `T` the minimal-slope
maximizer at `t2 > t1`, and `a S < a T`, then there is a kink strictly between. -/
theorem exists_kink_between [Nonempty ι] (a b : ι → ℝ) :
    ∀ (k : ℕ) (t1 t2 : ℝ) (S T : ι),
      (Finset.univ.filter (fun X => a S < a X ∧ a X < a T)).card ≤ k →
      IsMax a b t1 S → (∀ X, IsMax a b t1 X → a X ≤ a S) →
      IsMax a b t2 T → (∀ X, IsMax a b t2 X → a T ≤ a X) →
      t1 < t2 → a S < a T → ∃ t, t1 < t ∧ t < t2 ∧ IsKink a b t := by
  classical
  intro k
  induction k with
  | zero =>
    intro t1 t2 S T hk hS hSmax hT hTmin h12 hST
    -- the crossing point
    set γ := (b T - b S) / (a T - a S) with hγ
    have hpos : 0 < a T - a S := by linarith
    have hcross : γ * a S - b S = γ * a T - b T := by
      rw [hγ]; field_simp; ring
    have h1 : t1 ≤ γ := by
      rw [hγ, le_div_iff₀ hpos]; have := hS T; linarith
    have h2 : γ ≤ t2 := by
      rw [hγ, div_le_iff₀ hpos]; have := hT S; linarith
    have h1' : t1 < γ := by
      rcases h1.lt_or_eq with h | h
      · exact h
      · exfalso
        have hTm : IsMax a b t1 T := isMax_of_eq hS (by rw [h]; linarith)
        have := hSmax T hTm; linarith
    have h2' : γ < t2 := by
      rcases h2.lt_or_eq with h | h
      · exact h
      · exfalso
        have hSm : IsMax a b t2 S := isMax_of_eq hT (by rw [← h]; linarith)
        have := hTmin S hSm; linarith
    obtain ⟨X, hX⟩ := exists_max a b γ
    have hXS : a S ≤ a X := slope_mono hS hX h1'
    have hXT : a X ≤ a T := slope_mono hX hT h2'
    rcases hXS.lt_or_eq with hXS' | hXS'
    · rcases hXT.lt_or_eq with hXT' | hXT'
      · exfalso
        have : X ∈ Finset.univ.filter (fun X => a S < a X ∧ a X < a T) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hXS', hXT'⟩
        have := Finset.card_pos.mpr ⟨X, this⟩
        omega
      · -- X has T's slope
        have hb := same_line hX hT hXT'
        have hTm : IsMax a b γ T := isMax_of_eq hX (by rw [hXT', hb])
        have hSm : IsMax a b γ S := isMax_of_eq hTm (by linarith)
        exact ⟨γ, h1', h2', S, T, hSm, hTm, ne_of_lt hST⟩
    · have hb := same_line hS hX hXS'
      have hSm : IsMax a b γ S := isMax_of_eq hX (by rw [hXS', hb])
      have hTm : IsMax a b γ T := isMax_of_eq hSm (by linarith)
      exact ⟨γ, h1', h2', S, T, hSm, hTm, ne_of_lt hST⟩
  | succ k ih =>
    intro t1 t2 S T hk hS hSmax hT hTmin h12 hST
    set γ := (b T - b S) / (a T - a S) with hγ
    have hpos : 0 < a T - a S := by linarith
    have hcross : γ * a S - b S = γ * a T - b T := by
      rw [hγ]; field_simp; ring
    have h1 : t1 ≤ γ := by
      rw [hγ, le_div_iff₀ hpos]; have := hS T; linarith
    have h2 : γ ≤ t2 := by
      rw [hγ, div_le_iff₀ hpos]; have := hT S; linarith
    have h1' : t1 < γ := by
      rcases h1.lt_or_eq with h | h
      · exact h
      · exfalso
        have hTm : IsMax a b t1 T := isMax_of_eq hS (by rw [h]; linarith)
        have := hSmax T hTm; linarith
    have h2' : γ < t2 := by
      rcases h2.lt_or_eq with h | h
      · exact h
      · exfalso
        have hSm : IsMax a b t2 S := isMax_of_eq hT (by rw [← h]; linarith)
        have := hTmin S hSm; linarith
    obtain ⟨X, hX⟩ := exists_max a b γ
    have hXS : a S ≤ a X := slope_mono hS hX h1'
    have hXT : a X ≤ a T := slope_mono hX hT h2'
    rcases hXS.lt_or_eq with hXS' | hXS'
    · rcases hXT.lt_or_eq with hXT' | hXT'
      · by_cases hkink : IsKink a b γ
        · exact ⟨γ, h1', h2', hkink⟩
        · -- all maximizers at γ have slope a X
          have hXmin : ∀ Y, IsMax a b γ Y → a X ≤ a Y := by
            intro Y hY
            by_contra hlt
            exact hkink ⟨X, Y, hX, hY, by intro h; rw [h] at hlt; exact hlt le_rfl⟩
          have hsub : Finset.univ.filter (fun Y => a S < a Y ∧ a Y < a X) ⊂
              Finset.univ.filter (fun Y => a S < a Y ∧ a Y < a T) := by
            rw [Finset.ssubset_iff_of_subset]
            · exact ⟨X, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hXS', hXT'⟩,
                fun h => by have := (Finset.mem_filter.mp h).2.2; linarith⟩
            · intro Y hY
              obtain ⟨-, h1, h2⟩ := Finset.mem_filter.mp hY
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, by linarith⟩
          have hcard := Finset.card_lt_card hsub
          obtain ⟨t, ht1, ht2, hk'⟩ :=
            ih t1 γ S X (by omega) hS hSmax hX hXmin h1' hXS'
          exact ⟨t, ht1, by linarith, hk'⟩
      · have hb := same_line hX hT hXT'
        have hTm : IsMax a b γ T := isMax_of_eq hX (by rw [hXT', hb])
        have hSm : IsMax a b γ S := isMax_of_eq hTm (by linarith)
        exact ⟨γ, h1', h2', S, T, hSm, hTm, ne_of_lt hST⟩
    · have hb := same_line hS hX hXS'
      have hSm : IsMax a b γ S := isMax_of_eq hX (by rw [hXS', hb])
      have hTm : IsMax a b γ T := isMax_of_eq hSm (by linarith)
      exact ⟨γ, h1', h2', S, T, hSm, hTm, ne_of_lt hST⟩

theorem exists_kink_between' [Nonempty ι] (a b : ι → ℝ) (t1 t2 : ℝ) (S T : ι)
    (hS : IsMax a b t1 S) (hSmax : ∀ X, IsMax a b t1 X → a X ≤ a S)
    (hT : IsMax a b t2 T) (hTmin : ∀ X, IsMax a b t2 X → a T ≤ a X)
    (h12 : t1 < t2) (hST : a S < a T) : ∃ t, t1 < t ∧ t < t2 ∧ IsKink a b t :=
  exists_kink_between a b _ t1 t2 S T le_rfl hS hSmax hT hTmin h12 hST

/-- Kinks are finite. -/
theorem kinks_finite (a b : ι → ℝ) : {t | IsKink a b t}.Finite := by
  classical
  apply Set.Finite.subset (Set.finite_range (fun p : ι × ι => (b p.1 - b p.2) / (a p.1 - a p.2)))
  rintro t ⟨S, T, hS, hT, hne⟩
  refine ⟨(S, T), ?_⟩
  have h1 := hS T
  have h2 := hT S
  have heq : t * a S - b S = t * a T - b T := le_antisymm h2 h1
  have hd : a S - a T ≠ 0 := sub_ne_zero.mpr hne
  simp only
  field_simp
  linarith

/-- Positive lower bound over a finset. -/
theorem finset_pos_lb {α : Type} (s : Finset α) (g : α → ℝ) (h : ∀ x ∈ s, 0 < g x) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ s, ε ≤ g x := by
  by_cases hs : s.Nonempty
  · obtain ⟨x, hx, hmin⟩ := Finset.exists_min_image s g hs
    exact ⟨g x, h x hx, fun y hy => hmin y hy⟩
  · refine ⟨1, one_pos, fun x hx => absurd ⟨x, hx⟩ hs⟩

/-- Persistence: kinks in `(0,1)` cannot disappear under a small perturbation of the
intercepts. -/
theorem kinks_persist [Nonempty ι] (a b : ι → ℝ) :
    ∃ η : ℝ, 0 < η ∧ ∀ b' : ι → ℝ, (∀ X, |b' X - b X| ≤ η) →
      {t | t ∈ Set.Ioo (0 : ℝ) 1 ∧ IsKink a b t}.ncard ≤
        {t | t ∈ Set.Ioo (0 : ℝ) 1 ∧ IsKink a b' t}.ncard := by
  classical
  set K := {t | t ∈ Set.Ioo (0 : ℝ) 1 ∧ IsKink a b t} with hK
  have hKfin : K.Finite := (kinks_finite a b).subset (fun t ht => ht.2)
  set Kf := hKfin.toFinset with hKf
  -- gaps
  have hgap : ∀ t ∈ Kf, ∃ A B, IsMax a b t A ∧ IsMax a b t B ∧ a A < a B := by
    intro t ht
    obtain ⟨-, S, T, hS, hT, hne⟩ := hKfin.mem_toFinset.mp ht
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨S, T, hS, hT, h⟩
    · exact ⟨T, S, hT, hS, h⟩
  choose! A B hA hB hAB using hgap
  obtain ⟨g, hg, hgle⟩ := finset_pos_lb Kf (fun t => a (B t) - a (A t))
    (fun t ht => by have := hAB t ht; linarith)
  -- separation
  obtain ⟨δ1, hδ1, hδ1le⟩ := finset_pos_lb (Kf ×ˢ Kf |>.filter (fun p => p.1 ≠ p.2))
    (fun p => |p.1 - p.2|) (fun p hp => by
      have := (Finset.mem_filter.mp hp).2
      exact abs_pos.mpr (sub_ne_zero.mpr this))
  obtain ⟨δ2, hδ2, hδ2le⟩ := finset_pos_lb Kf (fun t => min t (1 - t)) (fun t ht => by
      obtain ⟨⟨h0, h1⟩, -⟩ := hKfin.mem_toFinset.mp ht
      exact lt_min h0 (by linarith))
  set δ := min (δ1 / 3) (δ2 / 2) with hδ
  have hδpos : 0 < δ := lt_min (by linarith) (by linarith)
  refine ⟨δ * g / 8, by positivity, fun b' hb' => ?_⟩
  set K' := {t | t ∈ Set.Ioo (0 : ℝ) 1 ∧ IsKink a b' t} with hK'
  -- for each kink of `b` find a kink of `b'` nearby
  have hnear : ∀ t ∈ Kf, ∃ s, t - δ < s ∧ s < t + δ ∧ IsKink a b' s := by
    intro t ht
    obtain ⟨S1, hS1, hS1max⟩ := exists_max_maxslope a b' (t - δ)
    obtain ⟨S2, hS2, hS2min⟩ := exists_max_minslope a b' (t + δ)
    obtain ⟨M, hM⟩ := exists_max a b' t
    have hslope : a S1 < a S2 := by
      by_contra hle
      push Not at hle
      have e1 := hS1 (A t)
      have e2 := hS2 (B t)
      have e3 := hA t ht M
      have e4 := hM S1
      have e5 := hM S2
      have e6 := hA t ht (B t)
      have e7 := hB t ht (A t)
      have f1 := abs_le.mp (hb' (A t))
      have f2 := abs_le.mp (hb' (B t))
      have f3 := abs_le.mp (hb' M)
      have hg' := hgle t ht
      have : δ * g ≤ δ * (a (B t) - a (A t)) := mul_le_mul_of_nonneg_left hg' hδpos.le
      nlinarith
    obtain ⟨s, hs1, hs2, hs⟩ := exists_kink_between' a b' (t - δ) (t + δ) S1 S2 hS1 hS1max
      hS2 hS2min (by linarith) hslope
    exact ⟨s, hs1, hs2, hs⟩
  choose! φ hφ1 hφ2 hφ3 using hnear
  have hKeq : K = (Kf : Set ℝ) := by rw [hKf, Set.Finite.coe_toFinset]
  rw [hKeq, Set.ncard_coe_finset]
  have hK'fin : K'.Finite := (kinks_finite a b').subset (fun t ht => ht.2)
  rw [← Set.ncard_coe_finset Kf]
  apply Set.ncard_le_ncard_of_injOn φ _ _ hK'fin
  · intro t ht
    have ht' : t ∈ Kf := ht
    obtain ⟨⟨h0, h1⟩, -⟩ := hKfin.mem_toFinset.mp ht'
    have hle := hδ2le t ht'
    have hδ2' : δ ≤ δ2 / 2 := min_le_right _ _
    refine ⟨⟨?_, ?_⟩, hφ3 t ht'⟩
    · have := hφ1 t ht'; have := min_le_left t (1 - t); linarith
    · have := hφ2 t ht'; have := min_le_right t (1 - t); linarith
  · intro t ht s hs hts
    have ht' : t ∈ Kf := ht
    have hs' : s ∈ Kf := hs
    by_contra hne
    have := hδ1le (t, s) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ht', hs'⟩, hne⟩)
    have hδ1' : δ ≤ δ1 / 3 := min_le_left _ _
    have a1 := hφ1 t ht'; have a2 := hφ2 t ht'
    have a3 := hφ1 s hs'; have a4 := hφ2 s hs'
    rw [hts] at a1 a2
    simp only at this
    rcases abs_cases (t - s) with ⟨h, -⟩ | ⟨h, -⟩ <;> linarith

end Env1D

namespace Env1D

variable {ι : Type} [Fintype ι]

/-- First exit: if `S` is a maximizer at `t0` but not at `t1 > t0`, there is a last time
`τ ∈ [t0, t1)` where `S` is a maximizer, together with a steeper maximizer `X`. -/
theorem first_exit (a b : ι → ℝ) {t0 t1 : ℝ} {S : ι} (hS0 : IsMax a b t0 S)
    (hS1 : ¬ IsMax a b t1 S) (h01 : t0 < t1) :
    ∃ τ X, t0 ≤ τ ∧ τ < t1 ∧ IsMax a b τ S ∧ IsMax a b τ X ∧ a S < a X := by
  classical
  unfold IsMax at hS1
  push Not at hS1
  obtain ⟨Y, hY⟩ := hS1
  have hYS : a S < a Y := by
    have := hS0 Y
    nlinarith
  set Ω := Finset.univ.filter (fun X => a S < a X) with hΩ
  have hne : Ω.Nonempty := ⟨Y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hYS⟩⟩
  set τf : ι → ℝ := fun X => (b X - b S) / (a X - a S) with hτf
  obtain ⟨X, hXΩ, hXmin⟩ := Finset.exists_min_image Ω τf hne
  have hXS : a S < a X := (Finset.mem_filter.mp hXΩ).2
  have hiff : ∀ Z, a S < a Z → ∀ t, (t * a Z - b Z ≤ t * a S - b S ↔ t ≤ τf Z) := by
    intro Z hZ t
    have hpos : 0 < a Z - a S := by linarith
    rw [hτf]; simp only
    rw [le_div_iff₀ hpos]
    constructor <;> intro h <;> linarith
  refine ⟨τf X, X, ?_, ?_, ?_, ?_, hXS⟩
  · exact (hiff X hXS t0).mp (hS0 X)
  · have hYlt : τf Y < t1 := by
      by_contra h
      push Not at h
      have := (hiff Y hYS t1).mpr h
      linarith
    exact lt_of_le_of_lt (hXmin Y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hYS⟩)) hYlt
  · intro Z
    by_cases hZ : a S < a Z
    · exact (hiff Z hZ _).mpr (hXmin Z (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hZ⟩))
    · push Not at hZ
      have h0 := hS0 Z
      have ht0 : t0 ≤ τf X := (hiff X hXS t0).mp (hS0 X)
      nlinarith
  · have hle := (hiff X hXS (τf X)).mpr le_rfl
    have hge : τf X * a S - b S ≤ τf X * a X - b X := by
      have hpos : 0 < a X - a S := by linarith
      have : τf X * (a X - a S) = b X - b S := by
        rw [hτf]; simp only; field_simp
      linarith
    intro Z
    have hSmax : ∀ Z, τf X * a Z - b Z ≤ τf X * a S - b S := by
      intro Z
      by_cases hZ : a S < a Z
      · exact (hiff Z hZ _).mpr (hXmin Z (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hZ⟩))
      · push Not at hZ
        have h0 := hS0 Z
        have ht0 : t0 ≤ τf X := (hiff X hXS t0).mp (hS0 X)
        nlinarith
    linarith [hSmax Z]

/-- A maximizer of maximal slope stays a maximizer afterwards. -/
theorem max_after {a b : ι → ℝ} {τ t : ℝ} {X : ι} (hX : IsMax a b τ X)
    (hslope : ∀ Y, a Y ≤ a X) (hτt : τ ≤ t) : IsMax a b t X := by
  intro Y
  have h1 := hX Y
  have h2 := hslope Y
  nlinarith

end Env1D


/-! # Generic points on the moment curve `t ↦ (t, t², …, tⁿ)` -/

namespace GenericCurve

open Polynomial

/-- `k0 + Σ_i k_i t^(i+1)` -/
noncomputable def momentPoly {n : ℕ} (k0 : ℝ) (k : Fin n → ℝ) : ℝ[X] :=
  C k0 + ∑ i : Fin n, C (k i) * X ^ (i.val + 1)

theorem momentPoly_eval {n : ℕ} (k0 : ℝ) (k : Fin n → ℝ) (t : ℝ) :
    (momentPoly k0 k).eval t = k0 + ∑ i : Fin n, k i * t ^ (i.val + 1) := by
  simp [momentPoly, eval_finset_sum]

theorem momentPoly_coeff {n : ℕ} (k0 : ℝ) (k : Fin n → ℝ) (i : Fin n) :
    (momentPoly k0 k).coeff (i.val + 1) = k i := by
  classical
  simp only [momentPoly, coeff_add, coeff_C, finset_sum_coeff, coeff_C_mul, coeff_X_pow]
  rw [if_neg (Nat.succ_ne_zero _), zero_add]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    rw [if_neg]; · simp
    intro h
    apply hj
    exact Fin.ext (by omega)
  · intro h; exact absurd (Finset.mem_univ i) h

theorem finite_zeros {n : ℕ} (k0 : ℝ) (k : Fin n → ℝ) (hk : ∃ i, k i ≠ 0) :
    {t : ℝ | k0 + ∑ i : Fin n, k i * t ^ (i.val + 1) = 0}.Finite := by
  obtain ⟨i, hi⟩ := hk
  have hne : momentPoly k0 k ≠ 0 := by
    intro h
    have := momentPoly_coeff k0 k i
    rw [h, coeff_zero] at this
    exact hi this.symm
  apply (Polynomial.finite_setOf_isRoot hne).subset
  intro t ht
  simp only [Set.mem_setOf_eq] at ht ⊢
  rw [IsRoot, momentPoly_eval]
  exact ht

/-- Avoid finitely many finite sets in `(0, ε)`. -/
theorem exists_avoid {β : Type} [Fintype β] (Z : β → Set ℝ) (hZ : ∀ x, (Z x).Finite)
    (ε : ℝ) (hε : 0 < ε) : ∃ t, 0 < t ∧ t < ε ∧ ∀ x, t ∉ Z x := by
  have hfin : (⋃ x, Z x).Finite := Set.finite_iUnion hZ
  obtain ⟨t, ht, htn⟩ := (Set.Ioo_infinite hε).exists_notMem_finset hfin.toFinset
  refine ⟨t, ht.1, ht.2, fun x hx => htn ?_⟩
  rw [Set.Finite.mem_toFinset]
  exact Set.mem_iUnion.mpr ⟨x, hx⟩

end GenericCurve


open scoped BigOperators

namespace DemandTypeContracts

namespace L52

theorem cost_sum_ite {n : ℕ} (c : Price n) (X : Bundle n) :
    bundleCost c X = ∑ j, (if j ∈ X then (1 : ℝ) else 0) * c j := by
  classical
  unfold bundleCost
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => j ∈ X)]
  rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
  have : ∑ x ∈ Finset.univ.filter (fun j => j ∉ X),
      (if x ∈ X then (1 : ℝ) else 0) * c x = 0 :=
    Finset.sum_eq_zero (fun x hx => by simp [(Finset.mem_filter.mp hx).2])
  rw [this, add_zero]
  exact Finset.sum_congr rfl (fun x hx => by simp [hx])

theorem cost_add {n : ℕ} (c c' : Price n) (X : Bundle n) :
    bundleCost (fun j => c j + c' j) X = bundleCost c X + bundleCost c' X := by
  unfold bundleCost; rw [Finset.sum_add_distrib]

theorem cost_single {n : ℕ} (i : Fin n) (x : ℝ) (X : Bundle n) :
    bundleCost (fun j => if j = i then x else 0) X = if i ∈ X then x else 0 := by
  classical
  unfold bundleCost; rw [Finset.sum_ite_eq']

theorem cost_abs_le {n : ℕ} (c : Price n) (B : ℝ) (hB : 0 ≤ B) (hc : ∀ j, |c j| ≤ B)
    (X : Bundle n) : |bundleCost c X| ≤ n * B := by
  unfold bundleCost
  calc |∑ j ∈ X, c j| ≤ ∑ j ∈ X, |c j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ X, B := Finset.sum_le_sum (fun j _ => hc j)
    _ = X.card * B := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ n * B := by
        apply mul_le_mul_of_nonneg_right _ hB
        have := Finset.card_le_univ X
        simp only [Fintype.card_fin] at this
        exact_mod_cast this

end L52

open L52 Env1D in
/-- Lemma 5.2 (⇒): for `f` in the demand type of `V`, after a change of one price coordinate,
some demanded bundle is adjacent to a previously demanded bundle. -/
theorem adjacent_demand {n : ℕ} (V : Cover n) (f : Valuation n) (hf : facetNormals f ⊆ V)
    (p q : Price n) (hpq : DifferInAtMostOneCoordinate p q) (S : Bundle n)
    (hS : IsDemanded f p S) : ∃ T, IsDemanded f q T ∧ T ∈ adjacentBundles V S := by
  classical
  -- `n ≥ 1` (a coordinate exists)
  obtain ⟨i, hi⟩ := hpq
  set d := q i - p i with hd
  have hq : q = fun j => p j + (if j = i then d else 0) := by
    funext j
    by_cases hj : j = i
    · subst hj; simp [hd]
    · simp [hj, hi j hj]
  by_contra hcon
  push Not at hcon
  obtain ⟨Y, hY⟩ := exists_demanded f q
  have hgap : ∀ T, T ∈ adjacentBundles V S →
      0 < buyerUtility f q Y - buyerUtility f q T := by
    intro T hT
    have hnd : ¬ IsDemanded f q T := fun h => hcon T h hT
    unfold IsDemanded at hnd
    push Not at hnd
    obtain ⟨Z, hZ⟩ := hnd
    have := hY Z
    linarith
  obtain ⟨g, hg, hgT⟩ := exists_pos_lower_bound _ _ hgap
  have hn1 : (0 : ℝ) < n + 1 := by positivity
  set μ : ℝ := g / (8 * (n + 1)) with hμ
  have hμ0 : 0 < μ := by positivity
  have hnμ : 2 * n * μ ≤ g / 4 := by
    rw [hμ, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  set w : Price n := fun j => if j ∈ S then -1 else 1 with hw
  have hwabs : ∀ j, |w j| ≤ 1 := fun j => by simp only [hw]; split_ifs <;> norm_num
  have hWabs : ∀ X, |bundleCost w X| ≤ n := fun X => by
    have := cost_abs_le w 1 zero_le_one hwabs X; simpa using this
  -- W X - W S = |X \ S| + |S \ X|
  have hWdiff : ∀ X, X ≠ S → 1 ≤ bundleCost w X - bundleCost w S := by
    intro X hXS
    have e1 : bundleCost w X = ((X \ S).card : ℝ) - (X ∩ S).card := by
      unfold bundleCost
      rw [← Finset.sum_inter_add_sum_sdiff X S]
      have h1 : ∑ j ∈ X ∩ S, w j = ∑ _j ∈ X ∩ S, (-1 : ℝ) :=
        Finset.sum_congr rfl (fun j hj => by simp [hw, (Finset.mem_inter.mp hj).2])
      have h2 : ∑ j ∈ X \ S, w j = ∑ _j ∈ X \ S, (1 : ℝ) :=
        Finset.sum_congr rfl (fun j hj => by simp [hw, (Finset.mem_sdiff.mp hj).2])
      rw [h1, h2]; simp; ring
    have e2 : bundleCost w S = -((S ∩ X).card + (S \ X).card : ℝ) := by
      unfold bundleCost
      have : ∑ j ∈ S, w j = ∑ _j ∈ S, (-1 : ℝ) :=
        Finset.sum_congr rfl (fun j hj => by simp [hw, hj])
      rw [this]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_neg, mul_one]
      have := Finset.card_inter_add_card_sdiff S X
      rw [← this]; push_cast; ring
    rw [e1, e2, Finset.inter_comm S X]
    have hne : 1 ≤ (X \ S).card + (S \ X).card := by
      by_contra h
      push Not at h
      apply hXS
      have h1 : X \ S = ∅ := Finset.card_eq_zero.mp (by omega)
      have h2 : S \ X = ∅ := Finset.card_eq_zero.mp (by omega)
      exact Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp h1)
        (Finset.sdiff_eq_empty_iff_subset.mp h2)
    have : (1 : ℝ) ≤ (X \ S).card + (S \ X).card := by exact_mod_cast hne
    linarith
  set K : Bundle n → ℝ := fun X => buyerUtility f p X - μ * bundleCost w X with hK
  set Zs : ℝ → Bundle n → ℝ := fun s X => ∑ j : Fin n, (if j ∈ X then (1 : ℝ) else 0) *
    s ^ (j.val + 1) with hZs
  -- choose a generic `s`
  let Zb : Bundle n × Bundle n → Set ℝ := fun x =>
    {s | x.1 ≠ x.2 ∧ K x.1 - Zs s x.1 = K x.2 - Zs s x.2}
  have hZb : ∀ x, (Zb x).Finite := by
    rintro ⟨X1, X2⟩
    by_cases h12 : X1 = X2
    · apply Set.Finite.subset Set.finite_empty
      rintro s ⟨h, -⟩; exact absurd h12 h
    obtain ⟨j, hj⟩ : ∃ j, (j ∈ X1 ∧ j ∉ X2) ∨ (j ∈ X2 ∧ j ∉ X1) := by
      by_contra h
      push Not at h
      apply h12
      ext j
      exact ⟨fun hj => (h j).1 hj, fun hj => (h j).2 hj⟩
    apply Set.Finite.subset (GenericCurve.finite_zeros (K X1 - K X2)
      (fun j => -((if j ∈ X1 then (1 : ℝ) else 0) - (if j ∈ X2 then 1 else 0))) ⟨j, by
        rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]⟩)
    rintro s ⟨-, hs⟩
    simp only [Set.mem_setOf_eq]
    simp only [hZs] at hs
    simp only [neg_mul, sub_mul, Finset.sum_neg_distrib, Finset.sum_sub_distrib]
    linarith
  obtain ⟨s, hs0, hs1, hsZ⟩ := GenericCurve.exists_avoid Zb hZb (min 1 (μ / (4 * (n + 1))))
    (lt_min one_pos (by positivity))
  have hs1' : s ≤ 1 := le_trans hs1.le (min_le_left _ _)
  have hsμ : s ≤ μ / (4 * (n + 1)) := le_trans hs1.le (min_le_right _ _)
  have hns : 2 * n * s ≤ μ / 2 := by
    rw [le_div_iff₀ (by positivity)] at hsμ
    nlinarith
  have hZs0 : ∀ X, 0 ≤ Zs s X := fun X => Finset.sum_nonneg (fun j _ =>
    mul_nonneg (by split_ifs <;> norm_num) (pow_nonneg hs0.le _))
  have hZsle : ∀ X, Zs s X ≤ n * s := by
    intro X
    calc Zs s X ≤ ∑ _j : Fin n, s := Finset.sum_le_sum (fun j _ => by
          have hp : s ^ (j.val + 1) ≤ s := pow_le_of_le_one hs0.le hs1' (Nat.succ_ne_zero _)
          split_ifs <;> nlinarith [pow_nonneg hs0.le (j.val + 1)])
      _ = n * s := by simp
  set ζ : Price n := fun j => s ^ (j.val + 1) with hζ
  have hcostζ : ∀ X, bundleCost ζ X = Zs s X := fun X => by
    rw [cost_sum_ite]
  set b : Price n := fun j => p j + μ * w j + ζ j with hb
  have hub : ∀ X, buyerUtility f b X = K X - Zs s X := by
    intro X
    have : b = fun j => (fun j => p j + μ * w j) j + ζ j := rfl
    unfold buyerUtility
    rw [this, cost_add, cost_add, hcostζ]
    simp only [hK, buyerUtility]
    have : bundleCost (fun j => μ * w j) X = μ * bundleCost w X := by
      unfold bundleCost; rw [Finset.mul_sum]
    rw [this]; ring
  have hinj : ∀ X1 X2, buyerUtility f b X1 = buyerUtility f b X2 → X1 = X2 := by
    intro X1 X2 h
    by_contra hne
    apply hsZ (X1, X2)
    refine ⟨hne, ?_⟩
    rw [hub, hub] at h
    exact h
  -- the lines along the segment
  set E : Bundle n → ℝ := fun X => if i ∈ X then 1 else 0 with hE
  set a : Bundle n → ℝ := fun X => -(d * E X) with ha
  set bb : Bundle n → ℝ := fun X => -(buyerUtility f b X) with hbb
  set r : ℝ → Price n := fun t j => b j + t * (if j = i then d else 0) with hr
  have hur : ∀ t X, buyerUtility f (r t) X = t * a X - bb X := by
    intro t X
    have : r t = fun j => b j + (fun j => if j = i then t * d else 0) j := by
      funext j; simp only [hr]; split_ifs <;> ring
    unfold buyerUtility
    rw [this, cost_add, cost_single]
    simp only [ha, hbb, hE, buyerUtility]
    split_ifs <;> ring
  have hmaxiff : ∀ t X, Env1D.IsMax a bb t X ↔ IsDemanded f (r t) X := by
    intro t X
    unfold Env1D.IsMax IsDemanded
    simp only [hur]
  have hr1 : ∀ X, buyerUtility f (r 1) X =
      buyerUtility f q X - μ * bundleCost w X - Zs s X := by
    intro X
    rw [hur]
    simp only [ha, hbb, hE]
    rw [hub, hq]
    unfold buyerUtility
    rw [cost_add, cost_single]
    simp only [hK, buyerUtility]
    split_ifs <;> ring
  have hS0 : Env1D.IsMax a bb 0 S := by
    rw [hmaxiff]
    have hr0 : r 0 = b := by funext j; simp [hr]
    rw [hr0]
    intro X
    rw [hub, hub]
    simp only [hK]
    have h1 := hS X
    by_cases hXS : X = S
    · rw [hXS]
    have h2 := hWdiff X hXS
    have h3 := hZs0 X
    have h4 := hZsle S
    have : μ ≤ μ * (bundleCost w X - bundleCost w S) := by nlinarith
    nlinarith
  have hA1 : ∀ T, T ∈ adjacentBundles V S → ¬ Env1D.IsMax a bb 1 T := by
    intro T hT hTmax
    rw [hmaxiff] at hTmax
    have h1 := hTmax Y
    rw [hr1, hr1] at h1
    have h2 := hgT T hT
    have h3 := abs_le.mp (hWabs Y)
    have h4 := abs_le.mp (hWabs T)
    have h5 := hZsle Y
    have h6 := hZs0 T
    have hμg : μ ≤ g / 8 := by
      rw [hμ, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have h7 : μ * bundleCost w Y - μ * bundleCost w T ≤ 2 * n * μ := by nlinarith
    linarith
  have hS1 : ¬ Env1D.IsMax a bb 1 S := hA1 S (Or.inl rfl)
  obtain ⟨τ, X, hτ0, hτ1, hSτ, hXτ, hSX⟩ := first_exit a bb hS0 hS1 one_pos
  have hEbin : ∀ Z, E Z = 0 ∨ E Z = 1 := fun Z => by simp only [hE]; split_ifs <;> simp
  have hslope : ∀ Z, a Z ≤ a X := by
    intro Z
    simp only [ha] at hSX ⊢
    rcases hEbin S with h1 | h1 <;> rcases hEbin X with h2 | h2 <;>
      rcases hEbin Z with h3 | h3 <;> rw [h1, h2] at hSX <;> rw [h2, h3] <;>
      first | linarith | (simp at hSX)
  have hX1 : Env1D.IsMax a bb 1 X := max_after hXτ hslope hτ1.le
  have hXS : X ≠ S := by intro h; rw [h] at hSX; exact lt_irrefl _ hSX
  have hD : demandSet f (r τ) = {X, S} := by
    ext Z
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hZ
      have hZm : Env1D.IsMax a bb τ Z := (hmaxiff τ Z).mpr hZ
      have hESX : E S ≠ E X := by
        intro h; simp only [ha] at hSX; rw [h] at hSX; exact lt_irrefl _ hSX
      have v1 := le_antisymm (hZm S) (hSτ Z)
      have v2 := le_antisymm (hZm X) (hXτ Z)
      rcases hEbin Z with hz | hz <;> rcases hEbin S with hs | hs <;>
        rcases hEbin X with hx | hx
      all_goals first
        | (exact absurd (hs.trans hx.symm) hESX)
        | (right; apply hinj; simp only [ha, hbb] at v1; rw [hz, hs] at v1; linarith)
        | (left; apply hinj; simp only [ha, hbb] at v2; rw [hz, hx] at v2; linarith)
    · rintro (rfl | rfl)
      · exact (hmaxiff τ _).mp hXτ
      · exact (hmaxiff τ _).mp hSτ
  have hfacet := facetNormal_of_demandSet_pair_aux f (r τ) X S hXS hD
  have hXA : X ∈ adjacentBundles V S := Or.inr (hf hfacet)
  exact hA1 X hXA hX1

end DemandTypeContracts


open DemandTypeContracts in
theorem solution :
    ∀ {n : ℕ} (V : Cover n) (f : Valuation n), f ∈ demandType V →
      ∀ p q : Price n, DifferInAtMostOneCoordinate p q →
        ∀ S, IsDemanded f p S → ∃ T, IsDemanded f q T ∧ T ∈ adjacentBundles V S :=
  fun V f hf p q hpq S hS => adjacent_demand V f hf.2 p q hpq S hS
