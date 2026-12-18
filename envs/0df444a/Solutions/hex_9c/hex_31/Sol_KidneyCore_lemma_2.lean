-- Prove2me | solution 1 for KidneyCore.lemma_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:25:24.96169+00:00
-- url     : https://prove2.me/submissions/67c66231-21de-4926-a175-043c83e11d7b

import Theorems.hex_ca.hex_35.Thm_FuzzyGames_NTUCore_theorem_7_1
import Definitions.hex_e6.hex_a0.Def_KidneyCore_FractionalExchange
import Definitions.hex_c3.hex_dc.Def_KidneyCore_Augmentation

open KidneyCore FuzzyGames.NTUCore Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace KidneyCoreL2

theorem finite_cycles {V : Type*} [Fintype V] (G : CompatibilityGraph V) :
    Finite (DirectedCycle G) := by
  refine Finite.of_injective (β := Σ l : Fin (Fintype.card V + 1), (Fin l.1 → V))
    (fun c => ⟨⟨c.length, Nat.lt_succ_of_le (by
      simpa using Fintype.card_le_of_injective c.vertex c.vertex_injective)⟩, c.vertex⟩) ?_
  intro c₁ c₂ h
  obtain ⟨l₁, h₁, b₁, f₁, i₁, k₁⟩ := c₁
  obtain ⟨l₂, h₂, b₂, f₂, i₂, k₂⟩ := c₂
  simp only [Sigma.mk.injEq, Fin.mk.injEq] at h
  obtain ⟨rfl, h2⟩ := h
  simp only [heq_eq_eq] at h2
  subst h2
  rfl

noncomputable instance {V : Type*} [Fintype V] (G : CompatibilityGraph V) :
    Fintype (DirectedCycle G) :=
  haveI := finite_cycles G; Fintype.ofFinite _

variable {Org V : Type*} [Fintype Org] [Fintype V]

/-- Number of utility-bearing vertices of organization `o` on cycle `c`. -/
noncomputable def gam (E : Economy Org V) (c : DirectedCycle E.graph) (o : Org) : ℝ :=
  ∑ j, if E.owner (c.vertex j) = o ∧ E.utilityBearing (c.vertex j) then (1 : ℝ) else 0

noncomputable def cov {G : CompatibilityGraph V} (c : DirectedCycle G) (v : V) : ℝ :=
  if c.Covers v then 1 else 0

theorem gam_nonneg (E : Economy Org V) (c : DirectedCycle E.graph) (o : Org) : 0 ≤ gam E c o :=
  Finset.sum_nonneg fun j _ => by split_ifs <;> norm_num

theorem cov_nonneg {G : CompatibilityGraph V} (c : DirectedCycle G) (v : V) : 0 ≤ cov c v := by
  unfold cov; split_ifs <;> norm_num

variable {n : ℕ} (E : Economy Org V) (eo : Org ≃ Fin n)

/-- Weightings of cycles that are feasible and use only vertices of members of `A`. -/
def Wset (A : Finset (Fin n)) : Set (DirectedCycle E.graph → ℝ) :=
  {w | (∀ c, 0 ≤ w c) ∧ (∀ v, ∑ c, w c * cov c v ≤ 1) ∧
    (∀ c, (¬ ∀ j, eo (E.owner (c.vertex j)) ∈ A) → w c = 0)}

noncomputable def Uvec (w : DirectedCycle E.graph → ℝ) : Fin n → ℝ :=
  fun i => ∑ c, w c * gam E c (eo.symm i)

def Vset (A : Finset (Fin n)) : Set (Fin n → ℝ) :=
  {x | x ∈ Rtau (coal A) ∧ ∃ w ∈ Wset E eo A, ∀ i ∈ A, x i ≤ Uvec E eo w i}

theorem Wset_le_one {A : Finset (Fin n)} {w} (hw : w ∈ Wset E eo A) (c : DirectedCycle E.graph) :
    w c ≤ 1 := by
  have hc : 0 < c.length := by have := c.length_ge_two; omega
  have h := hw.2.1 (c.vertex ⟨0, hc⟩)
  have hcov : cov c (c.vertex ⟨0, hc⟩) = 1 := by unfold cov; rw [if_pos ⟨_, rfl⟩]
  have : w c * cov c (c.vertex ⟨0, hc⟩) ≤ ∑ c', w c' * cov c' (c.vertex ⟨0, hc⟩) :=
    Finset.single_le_sum (f := fun c' => w c' * cov c' (c.vertex ⟨0, hc⟩))
      (fun c' _ => mul_nonneg (hw.1 c') (cov_nonneg _ _)) (Finset.mem_univ c)
  rw [hcov, mul_one] at this
  linarith

theorem Wset_isCompact (A : Finset (Fin n)) : IsCompact (Wset E eo A) := by
  apply Metric.isCompact_of_isClosed_isBounded
  · have h1 : IsClosed {w : DirectedCycle E.graph → ℝ | ∀ c, 0 ≤ w c} := by
      simp only [Set.setOf_forall]
      exact isClosed_iInter fun c => isClosed_le continuous_const (continuous_apply c)
    have h2 : IsClosed {w : DirectedCycle E.graph → ℝ | ∀ v, ∑ c, w c * cov c v ≤ 1} := by
      simp only [Set.setOf_forall]
      refine isClosed_iInter fun v => isClosed_le ?_ continuous_const
      exact continuous_finset_sum _ fun c _ => (continuous_apply c).mul continuous_const
    have h3 : IsClosed {w : DirectedCycle E.graph → ℝ |
        ∀ c, (¬ ∀ j, eo (E.owner (c.vertex j)) ∈ A) → w c = 0} := by
      simp only [Set.setOf_forall]
      refine isClosed_iInter fun c => ?_
      by_cases hc : ∀ j, eo (E.owner (c.vertex j)) ∈ A
      · exact isClosed_iInter fun h => absurd hc h
      · exact isClosed_iInter fun _ => isClosed_eq (continuous_apply c) continuous_const
    have : Wset E eo A = _ := rfl
    rw [show Wset E eo A = ({w : DirectedCycle E.graph → ℝ | ∀ c, 0 ≤ w c} ∩
      {w | ∀ v, ∑ c, w c * cov c v ≤ 1}) ∩ {w | ∀ c,
        (¬ ∀ j, eo (E.owner (c.vertex j)) ∈ A) → w c = 0} by ext w; simp [Wset, and_assoc]]
    exact (h1.inter h2).inter h3
  · rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1, fun w hw => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun c => ?_
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [hw.1 c], Wset_le_one E eo hw c⟩


theorem Rtau_isClosed (τ : Fin n → ℝ) : IsClosed (Rtau τ) := by
  have : Rtau τ = ⋂ i, {c : Fin n → ℝ | τ i = 0 → c i = 0} := by ext c; simp [Rtau]
  rw [this]
  refine isClosed_iInter fun i => ?_
  by_cases h : τ i = 0
  · simp only [h, forall_const]; exact isClosed_eq (continuous_apply i) continuous_const
  · simp [h]

theorem zero_mem_Wset (A : Finset (Fin n)) : (0 : DirectedCycle E.graph → ℝ) ∈ Wset E eo A :=
  ⟨fun c => le_rfl, fun v => by simp, fun c _ => rfl⟩

theorem Uvec_nonneg {A : Finset (Fin n)} {w} (hw : w ∈ Wset E eo A) (i : Fin n) :
    0 ≤ Uvec E eo w i :=
  Finset.sum_nonneg fun c _ => mul_nonneg (hw.1 c) (gam_nonneg E c _)

theorem gam_eq (c : DirectedCycle E.graph) (o : Org) :
    gam E c o = ∑ v ∈ (Finset.univ.filter fun v => E.owner v = o ∧ E.utilityBearing v),
      cov c v := by
  unfold gam cov
  have h1 : ∀ j, (if E.owner (c.vertex j) = o ∧ E.utilityBearing (c.vertex j) then (1:ℝ) else 0) =
      ∑ v ∈ (Finset.univ.filter fun v => E.owner v = o ∧ E.utilityBearing v),
        if c.vertex j = v then (1 : ℝ) else 0 := by
    intro j
    rw [Finset.sum_ite_eq]
    simp
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hv : c.Covers v
  · obtain ⟨j0, rfl⟩ := hv
    rw [if_pos ⟨j0, rfl⟩, Finset.sum_eq_single j0]
    · simp
    · intro j _ hj; rw [if_neg]; exact fun h => hj (c.vertex_injective h)
    · simp
  · rw [if_neg hv]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [if_neg]; exact fun h => hv ⟨j, h⟩

theorem Uvec_le {A : Finset (Fin n)} {w} (hw : w ∈ Wset E eo A) (i : Fin n) :
    Uvec E eo w i ≤ Fintype.card V := by
  unfold Uvec
  simp_rw [gam_eq, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc _ ≤ ∑ v ∈ (Finset.univ.filter fun v => E.owner v = eo.symm i ∧ E.utilityBearing v),
        (1 : ℝ) := Finset.sum_le_sum fun v _ => hw.2.1 v
    _ ≤ ∑ v : V, (1 : ℝ) := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => zero_le_one)
    _ = Fintype.card V := by simp

theorem Vset_isNTU (𝒞 : CoalFamily n) : IsNTUGame 𝒞 (Vset E eo) := by
  refine ⟨fun A _ x hx => hx.1, fun A _ => ⟨0, by simp [Rtau], 0, zero_mem_Wset E eo A,
    fun i _ => by simp [Uvec]⟩, fun A _ => ?_, fun A _ => ?_, fun A _ => ?_, fun A _ => ?_⟩
  · -- closed
    have hK := Wset_isCompact E eo A
    have : CompactSpace (Wset E eo A) := isCompact_iff_compactSpace.1 hK
    let T : Set ((Fin n → ℝ) × Wset E eo A) :=
      {p | ∀ i ∈ A, p.1 i ≤ Uvec E eo p.2.1 i}
    have hT : IsClosed T := by
      simp only [T, Set.setOf_forall]
      refine isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_le ?_ ?_
      · exact (continuous_apply i).comp continuous_fst
      · unfold Uvec
        exact continuous_finset_sum _ fun c _ =>
          (((continuous_apply c).comp continuous_subtype_val).comp continuous_snd).mul
            continuous_const
    have hfst : IsClosed (Prod.fst '' T) := isClosedMap_fst_of_compactSpace _ hT
    have : Vset E eo A = Rtau (coal A) ∩ Prod.fst '' T := by
      ext x
      simp only [Vset, Set.mem_inter_iff, Set.mem_image, Set.mem_setOf_eq, T]
      constructor
      · rintro ⟨hx, w, hw, hle⟩; exact ⟨hx, ⟨x, ⟨w, hw⟩⟩, hle, rfl⟩
      · rintro ⟨hx, ⟨y, ⟨w, hw⟩⟩, hle, rfl⟩; exact ⟨hx, w, hw, hle⟩
    rw [this]
    exact (Rtau_isClosed _).inter hfst
  · -- convex
    rintro x ⟨hx, w, hw, hxw⟩ x' ⟨hx', w', hw', hxw'⟩ a b ha hb hab
    refine ⟨fun i hi => ?_, a • w + b • w', ⟨fun c => ?_, fun v => ?_, fun c hc => ?_⟩, fun i hi => ?_⟩
    · simp [hx i hi, hx' i hi]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg ha (hw.1 c)) (mul_nonneg hb (hw'.1 c))
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
        mul_assoc, ← Finset.mul_sum]
      nlinarith [hw.2.1 v, hw'.2.1 v]
    · simp [hw.2.2 c hc, hw'.2.2 c hc]
    · have e1 := hxw i hi
      have e2 := hxw' i hi
      simp only [Uvec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
        Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum] at e1 e2 ⊢
      nlinarith
  · -- comprehensive
    ext x
    constructor
    · rintro ⟨z, ⟨hz, w, hw, hzw⟩, r, ⟨hr, hr0⟩, rfl⟩
      refine ⟨fun i hi => by simp [hz i hi, hr i hi], w, hw, fun i hi => ?_⟩
      have := hzw i hi; have := hr0 i
      simp only [Pi.sub_apply]; linarith
    · intro hx
      exact ⟨x, hx, 0, ⟨fun i _ => rfl, fun i => le_rfl⟩, by simp⟩
  · -- bounded above
    refine ⟨fun i => if i ∈ A then (Fintype.card V : ℝ) else 0, fun i hi => ?_, fun x hx => ?_⟩
    · simp only [coal] at hi; split_ifs at hi ⊢ <;> simp_all
    · obtain ⟨hxR, w, hw, hxw⟩ := hx
      refine ⟨_, rfl, (fun i => if i ∈ A then (Fintype.card V : ℝ) else 0) - x,
        ⟨fun i hi => ?_, fun i => ?_⟩, by simp⟩
      · simp only [coal] at hi
        split_ifs at hi with h
        · simp at hi
        · simp [h, hxR i (by simp [coal, h])]
      · simp only [Pi.sub_apply]
        split_ifs with h
        · linarith [hxw i h, Uvec_le E eo hw i]
        · simp [hxR i (by simp [coal, h])]


theorem zero_mem_Vset (A : Finset (Fin n)) : (0 : Fin n → ℝ) ∈ Vset E eo A :=
  ⟨fun i _ => rfl, 0, zero_mem_Wset E eo A, fun i _ => by simp [Uvec]⟩

theorem load_zero_of_not_mem {A : Finset (Fin n)} {w} (hw : w ∈ Wset E eo A) (v : V)
    (hv : eo (E.owner v) ∉ A) : ∑ c, w c * cov c v = 0 := by
  refine Finset.sum_eq_zero fun c _ => ?_
  by_cases hc : ∀ j, eo (E.owner (c.vertex j)) ∈ A
  · unfold cov
    rw [if_neg]; · simp
    rintro ⟨j, rfl⟩; exact hv (hc j)
  · rw [hw.2.2 c hc, zero_mul]

theorem Vset_isBalanced (𝒞 : CoalFamily n) : IsBalanced 𝒞 (Vset E eo) := by
  unfold IsBalanced piV
  ext x
  simp only [Set.mem_iUnion, exists_prop]
  constructor
  · intro hx
    refine ⟨fun A => if A = Finset.univ then 1 else 0, ⟨fun A => by dsimp only; split_ifs <;> norm_num,
      fun A hA => by dsimp only; rw [if_neg]; rintro rfl; exact hA 𝒞.univ_mem, fun i => ?_⟩, ?_⟩
    · rw [Finset.sum_eq_single Finset.univ]
      · simp [coal]
      · intro b _ hb; rw [if_neg hb]
      · intro h; exact absurd (Finset.mem_filter.2 ⟨𝒞.univ_mem, Finset.mem_univ i⟩) h
    · rw [Set.mem_finset_sum]
      refine ⟨fun A => if A = Finset.univ then x else 0, fun {A} _ => ?_, ?_⟩
      · by_cases h : A = Finset.univ
        · subst h; simp only [if_true]; exact ⟨x, hx, one_smul _ _⟩
        · simp only [h, if_false]; exact ⟨0, zero_mem_Vset E eo A, smul_zero _⟩
      · rw [Finset.sum_eq_single Finset.univ]
        · simp
        · intro b _ hb; rw [if_neg hb]
        · intro h; exact absurd 𝒞.univ_mem h
  · rintro ⟨m, ⟨hm0, hmC, hmsum⟩, hx⟩
    rw [Set.mem_finset_sum] at hx
    obtain ⟨g, hg, rfl⟩ := hx
    have hex : ∀ A, ∃ z : Fin n → ℝ, ∃ w : DirectedCycle E.graph → ℝ,
        A ∈ 𝒞.C → (z ∈ Rtau (coal A) ∧ w ∈ Wset E eo A ∧ (∀ i ∈ A, z i ≤ Uvec E eo w i) ∧
          m A • z = g A) := by
      intro A
      by_cases hA : A ∈ 𝒞.C
      · obtain ⟨z, ⟨hz, w, hw, hzw⟩, hzg⟩ := Set.mem_smul_set.1 (hg hA)
        exact ⟨z, w, fun _ => ⟨hz, hw, hzw, hzg⟩⟩
      · exact ⟨0, 0, fun h => absurd h hA⟩
    choose z w hzw using hex
    let W : DirectedCycle E.graph → ℝ := ∑ A ∈ 𝒞.C, m A • w A
    have hWc : ∀ c, W c = ∑ A ∈ 𝒞.C, m A * w A c := fun c => by simp [W, Finset.sum_apply]
    have hzle : ∀ A ∈ 𝒞.C, ∀ i, z A i ≤ Uvec E eo (w A) i := by
      intro A hA i
      obtain ⟨hz, hw, hle, -⟩ := hzw A hA
      by_cases hi : i ∈ A
      · exact hle i hi
      · rw [hz i (by simp [coal, hi])]; exact Uvec_nonneg E eo hw i
    refine ⟨fun i _ => by simp [coal] at *, W, ⟨fun c => ?_, fun v => ?_, fun c hc => ?_⟩,
      fun i _ => ?_⟩
    · rw [hWc]
      exact Finset.sum_nonneg fun A hA => mul_nonneg (hm0 A) ((hzw A hA).2.1.1 c)
    · simp_rw [hWc, Finset.sum_mul]
      rw [Finset.sum_comm]
      simp_rw [mul_assoc, ← Finset.mul_sum]
      calc ∑ A ∈ 𝒞.C, m A * ∑ c, w A c * cov c v
          ≤ ∑ A ∈ 𝒞.C.filter (fun A => eo (E.owner v) ∈ A), m A := by
            rw [Finset.sum_filter]
            refine Finset.sum_le_sum fun A hA => ?_
            split_ifs with h
            · have := (hzw A hA).2.1.2.1 v
              nlinarith [hm0 A]
            · rw [load_zero_of_not_mem E eo (hzw A hA).2.1 v h, mul_zero]
        _ = 1 := by rw [hmsum]; simp [coal]
    · exact absurd (fun j => Finset.mem_univ _) hc
    · rw [Finset.sum_apply]
      simp only [Uvec]
      simp_rw [hWc, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun A hA => ?_
      rw [← (hzw A hA).2.2.2]
      simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hzle A hA i) (hm0 A)


/-- Indicator weighting of an integral exchange. -/
noncomputable def wOf (Y : Exchange E.graph) : DirectedCycle E.graph → ℝ :=
  fun c => if c ∈ Y.cycles then 1 else 0

theorem wOf_load (Y : Exchange E.graph) (v : V) :
    ∑ c, wOf E Y c * cov c v = if Y.Covers v then 1 else 0 := by
  have h : ∑ c, wOf E Y c * cov c v =
      ((Finset.univ.filter fun c : DirectedCycle E.graph => c ∈ Y.cycles ∧ c.Covers v).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    unfold wOf cov; split_ifs <;> simp_all
  rw [h]
  have hle : (Finset.univ.filter fun c : DirectedCycle E.graph => c ∈ Y.cycles ∧ c.Covers v).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro c₁ h₁ c₂ h₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    by_contra hne
    exact Y.vertex_disjoint c₁ h₁.1 c₂ h₂.1 hne v ⟨h₁.2, h₂.2⟩
  split_ifs with hv
  · obtain ⟨c, hc, hcv⟩ := hv
    have hpos : 0 < (Finset.univ.filter fun c : DirectedCycle E.graph => c ∈ Y.cycles ∧ c.Covers v).card :=
      Finset.card_pos.2 ⟨c, by simp [hc, hcv]⟩
    have : (Finset.univ.filter fun c : DirectedCycle E.graph => c ∈ Y.cycles ∧ c.Covers v).card = 1 := by omega
    simp [this]
  · have : (Finset.univ.filter fun c : DirectedCycle E.graph => c ∈ Y.cycles ∧ c.Covers v) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      rintro c - ⟨hc, hcv⟩; exact hv ⟨c, hc, hcv⟩
    simp [this]

theorem wOf_mem (Y : Exchange E.graph) (S : Set Org) (hY : Y.UsesOnly E.owner S) :
    wOf E Y ∈ Wset E eo ((Finset.univ.filter fun o => o ∈ S).map eo.toEmbedding) := by
  refine ⟨fun c => by unfold wOf; split_ifs <;> norm_num, fun v => ?_, fun c hc => ?_⟩
  · rw [wOf_load]; split_ifs <;> norm_num
  · unfold wOf
    rw [if_neg]
    intro hcY
    apply hc
    intro j
    have := hY (c.vertex j) ⟨c, hcY, j, rfl⟩
    simp [this]

theorem Uvec_wOf (Y : Exchange E.graph) (o : Org) :
    Uvec E eo (wOf E Y) (eo o) = organizationUtility E Y o := by
  unfold Uvec
  simp only [Equiv.symm_apply_apply]
  simp_rw [gam_eq, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [wOf_load]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.filter_filter]
  unfold organizationUtility
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  norm_cast
  congr 1
  ext v; simp [and_assoc]

end KidneyCoreL2

open KidneyCoreL2

theorem solution {Org V : Type*} [Fintype Org] [Fintype V]
    (E : Economy Org V) (hE : E.WellFormed) :
    ∃ y : FractionalExchange E.graph, y.IsFeasible ∧
      ∀ (k : ℕ) (A : Augmentation (D := Fin k) E) (X : Exchange A.graph),
        (∀ i, y.utilityFloor E i ≤ augmentedUtility E A X i) →
          InSupplementedCore E A X := by
  by_cases hO : IsEmpty Org
  · refine ⟨⟨[]⟩, ⟨by simp, fun v => by simp [FractionalExchange.vertexLoad]⟩, ?_⟩
    rintro k A X - ⟨S, ⟨o, -⟩, -⟩
    exact hO.false o
  rw [not_isEmpty_iff] at hO
  obtain ⟨o₀⟩ := hO
  set n := Fintype.card Org with hn
  have hn1 : 0 < n := Fintype.card_pos_iff.2 ⟨o₀⟩
  let eo : Org ≃ Fin n := Fintype.equivFin Org
  let 𝒞 : CoalFamily n :=
    { C := Finset.univ.filter (· ≠ ∅)
      univ_mem := by
        have : Nonempty (Fin n) := ⟨⟨0, hn1⟩⟩
        simp [Finset.univ_eq_empty_iff]
      singleton_mem := fun i => by simp
      empty_not_mem := by simp }
  obtain ⟨⟨x, hxV, hxcore⟩, -⟩ := theorem_7_1 𝒞 (Vset_isNTU E eo 𝒞) (Vset_isBalanced E eo 𝒞)
  obtain ⟨-, w, hw, hxw⟩ := hxV
  let y : FractionalExchange E.graph := ⟨Finset.univ.toList.map fun c => (c, w c)⟩
  have hload : ∀ v, y.vertexLoad v = ∑ c, w c * cov c v := by
    intro v
    simp only [FractionalExchange.vertexLoad, y, List.map_map]
    rw [Finset.sum_map_toList]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp [cov]
  have hutil : ∀ o, y.utility E o = Uvec E eo w (eo o) := by
    intro o
    simp only [FractionalExchange.utility, y, List.map_map, Uvec, Equiv.symm_apply_apply]
    rw [Finset.sum_map_toList]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp [gam]
  refine ⟨y, ⟨fun t ht => ?_, fun v => (hload v).symm ▸ hw.2.1 v⟩, ?_⟩
  · simp only [y, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and] at ht
    obtain ⟨c, rfl⟩ := ht
    exact hw.1 c
  intro k A X hfloor
  rintro ⟨S, hS, Y, hYS, hlt⟩
  let B : Finset (Fin n) := (Finset.univ.filter fun o => o ∈ S).map eo.toEmbedding
  have hBne : B ≠ ∅ := by
    obtain ⟨o, ho⟩ := hS
    intro h
    have : eo o ∈ B := Finset.mem_map.2 ⟨o, by simp [ho], rfl⟩
    rw [h] at this; simp at this
  have hB : B ∈ 𝒞.C := by simp [𝒞, hBne]
  have hmemB : ∀ o, eo o ∈ B ↔ o ∈ S := by
    intro o; simp [B]
  apply hxcore B hB
  refine Set.mem_sub.2 ⟨tmul (coal B) (Uvec E eo (wOf E Y)), ⟨fun i hi => ?_, wOf E Y,
    wOf_mem E eo Y S hYS, fun i hi => ?_⟩, tmul (coal B) (Uvec E eo (wOf E Y)) - tmul (coal B) x,
    ⟨fun i hi => ?_, fun i hi => ?_⟩, by simp⟩
  · simp [tmul, hi]
  · simp [tmul, coal, hi]
  · simp [tmul, hi]
  · have hiB : i ∈ B := by by_contra h; simp [coal, h] at hi
    obtain ⟨o, rfl⟩ := eo.surjective i
    have hoS := (hmemB o).1 hiB
    simp only [Pi.sub_apply, tmul, coal, if_pos hiB, one_mul]
    rw [Uvec_wOf]
    have h1 := hlt o hoS
    have h2 := hfloor o
    have h3 := hxw (eo o) (Finset.mem_univ _)
    rw [← hutil] at h3
    have hu0 : 0 ≤ y.utility E o := by
      rw [hutil]; exact Uvec_nonneg E eo hw _
    have hfl : y.utility E o < (y.utilityFloor E o : ℝ) + 1 := by
      unfold FractionalExchange.utilityFloor
      have := Int.lt_floor_add_one (y.utility E o)
      have hnn : 0 ≤ ⌊y.utility E o⌋ := Int.floor_nonneg.2 hu0
      have e : ((Int.toNat ⌊y.utility E o⌋ : ℕ) : ℝ) = ((⌊y.utility E o⌋ : ℤ) : ℝ) := by
        have := Int.toNat_of_nonneg hnn; exact_mod_cast this
      rw [e]
      linarith
    have h4 : (y.utilityFloor E o : ℝ) + 1 ≤ organizationUtility E Y o := by
      exact_mod_cast (by omega : y.utilityFloor E o + 1 ≤ organizationUtility E Y o)
    linarith
