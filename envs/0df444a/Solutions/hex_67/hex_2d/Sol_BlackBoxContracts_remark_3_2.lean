-- Prove2me | solution 1 for BlackBoxContracts.remark_3_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:11:40.473236+00:00
-- url     : https://prove2.me/submissions/9fde9f82-becf-4db9-8024-7bd9356a379d

import Mathlib
import Definitions.hex_8f.hex_de.Def_BlackBoxContracts_Model
import Definitions.hex_49.hex_f8.Def_BlackBoxContracts_RewardClasses

set_option autoImplicit false

set_option linter.unusedSectionVars false
namespace BBCAux
open BlackBoxContracts

section
variable {ι T : Type*} [Fintype ι] [DecidableEq ι] [Fintype T] [DecidableEq T]

lemma others_union_own (M : Model ι T) (S : Finset T) (i : ι) :
    M.others S i ∪ M.own S i = S := by
  simp only [Model.others, Model.own]
  rw [Finset.union_comm]
  exact Finset.filter_union_filter_not_eq _ _

lemma sum_toReal_eq_one (D : PMF (Finset T)) : ∑ S, (D S).toReal = 1 := by
  rw [← ENNReal.toReal_sum (fun a _ => PMF.apply_ne_top D a)]
  have : ∑ S, D S = 1 := by
    have h := D.tsum_coe
    rwa [tsum_fintype] at h
  simp [this]

lemma expect_pure (S0 : Finset T) (g : Finset T → ℝ) : expect (PMF.pure S0) g = g S0 := by
  unfold expect
  rw [Finset.sum_eq_single S0]
  · simp
  · intro b _ hb; simp [PMF.pure_apply, hb]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma expect_add (D : PMF (Finset T)) (g h : Finset T → ℝ) :
    expect D (fun S => g S + h S) = expect D g + expect D h := by
  unfold expect; rw [← Finset.sum_add_distrib]; congr 1; ext S; ring

lemma expect_sub (D : PMF (Finset T)) (g h : Finset T → ℝ) :
    expect D (fun S => g S - h S) = expect D g - expect D h := by
  unfold expect; rw [← Finset.sum_sub_distrib]; congr 1; ext S; ring

lemma expect_mul_left (D : PMF (Finset T)) (a : ℝ) (g : Finset T → ℝ) :
    expect D (fun S => a * g S) = a * expect D g := by
  unfold expect; rw [Finset.mul_sum]; congr 1; ext S; ring

lemma expect_const (D : PMF (Finset T)) (a : ℝ) : expect D (fun _ => a) = a := by
  unfold expect; rw [← Finset.sum_mul, sum_toReal_eq_one]; ring

lemma expect_mono (D : PMF (Finset T)) (g h : Finset T → ℝ) (hgh : ∀ S, D S ≠ 0 → g S ≤ h S) :
    expect D g ≤ expect D h := by
  unfold expect
  apply Finset.sum_le_sum
  intro S _
  by_cases hS : D S = 0
  · simp [hS]
  · exact mul_le_mul_of_nonneg_left (hgh S hS) ENNReal.toReal_nonneg

lemma expect_nonneg (D : PMF (Finset T)) (g : Finset T → ℝ) (hg : ∀ S, D S ≠ 0 → 0 ≤ g S) :
    0 ≤ expect D g := by
  have := expect_mono D (fun _ => 0) g hg
  rwa [expect_const] at this

lemma expect_congr (D : PMF (Finset T)) (g h : Finset T → ℝ) (hgh : ∀ S, D S ≠ 0 → g S = h S) :
    expect D g = expect D h :=
  le_antisymm (expect_mono D g h fun S hS => (hgh S hS).le)
    (expect_mono D h g fun S hS => (hgh S hS).ge)

/-- the union of the support of `D` -/
noncomputable def supp (D : PMF (Finset T)) : Finset T :=
  (Finset.univ.filter fun X : Finset T => D X ≠ 0).sup id

lemma subset_supp (D : PMF (Finset T)) (S : Finset T) (hS : D S ≠ 0) : S ⊆ supp D := by
  intro x hx
  unfold supp
  rw [Finset.mem_sup]
  exact ⟨S, by simp [hS], hx⟩

lemma mem_supp (D : PMF (Finset T)) (x : T) : x ∈ supp D ↔ ∃ S, D S ≠ 0 ∧ x ∈ S := by
  unfold supp
  rw [Finset.mem_sup]
  simp

lemma pne_pure_cce (M : Model ι T) (α : ι → ℝ) (S : Finset T) (h : M.IsPNE α S) :
    M.IsCCE α (PMF.pure S) := by
  intro i X hX
  rw [expect_pure, expect_pure]
  exact h i X hX

lemma pne_pure_ce (M : Model ι T) (α : ι → ℝ) (S : Finset T) (h : M.IsPNE α S) :
    M.IsCE α (PMF.pure S) := by
  intro i π hπ
  rw [expect_pure, expect_pure]
  apply h i
  apply hπ
  intro x hx
  simp only [Model.own, Finset.mem_filter] at hx
  simp [Model.actions, hx.2]

lemma principalUtilD_pure (M : Model ι T) (α : ι → ℝ) (S : Finset T) :
    M.principalUtilD α (PMF.pure S) = M.principalUtil α S := by
  unfold Model.principalUtilD; rw [expect_pure]

lemma own_subset_actions (M : Model ι T) (S : Finset T) (i : ι) : M.own S i ⊆ M.actions i := by
  intro x hx
  simp only [Model.own, Finset.mem_filter] at hx
  simp [Model.actions, hx.2]

end

lemma sSup_eq_of_cofinal (A B : Set ℝ) (hAB : ∀ a ∈ A, ∃ b ∈ B, a ≤ b)
    (hBA : ∀ b ∈ B, ∃ a ∈ A, b ≤ a) : sSup A = sSup B := by
  rcases A.eq_empty_or_nonempty with hA | hA
  · have hB : B = ∅ := by
      ext b; constructor
      · intro hb; obtain ⟨a, ha, _⟩ := hBA b hb; simp [hA] at ha
      · intro hb; simp at hb
    simp [hA, hB]
  have hB : B.Nonempty := by
    obtain ⟨a, ha⟩ := hA; obtain ⟨b, hb, _⟩ := hAB a ha; exact ⟨b, hb⟩
  by_cases hbA : BddAbove A
  · have hbB : BddAbove B := by
      obtain ⟨u, hu⟩ := hbA
      exact ⟨u, fun b hb => by obtain ⟨a, ha, hba⟩ := hBA b hb; exact hba.trans (hu ha)⟩
    apply le_antisymm
    · apply csSup_le hA
      intro a ha; obtain ⟨b, hb, hab⟩ := hAB a ha
      exact hab.trans (le_csSup hbB hb)
    · apply csSup_le hB
      intro b hb; obtain ⟨a, ha, hba⟩ := hBA b hb
      exact hba.trans (le_csSup hbA ha)
  · have hbB : ¬ BddAbove B := by
      rintro ⟨u, hu⟩
      exact hbA ⟨u, fun a ha => by obtain ⟨b, hb, hab⟩ := hAB a ha; exact hab.trans (hu hb)⟩
    rw [Real.sSup_of_not_bddAbove hbA, Real.sSup_of_not_bddAbove hbB]

end BBCAux
namespace BBCAux
open BlackBoxContracts

section
variable {ι T : Type*} [Fintype ι] [DecidableEq ι] [Fintype T] [DecidableEq T]

lemma xos_nonneg {f : Finset T → ℝ} (hf : IsXOS f) (S : Finset T) : 0 ≤ f S := by
  obtain ⟨k, a, ha, h⟩ := hf
  obtain ⟨l, hl⟩ := (h S).2
  rw [hl]; exact Finset.sum_nonneg (fun j _ => ha l j)

lemma xos_mono {f : Finset T → ℝ} (hf : IsXOS f) : IsMonotone f := by
  intro S S' hSS'
  obtain ⟨k, a, ha, h⟩ := hf
  obtain ⟨l, hl⟩ := (h S).2
  rw [hl]
  exact (Finset.sum_le_sum_of_subset_of_nonneg hSS' (fun j _ _ => ha l j)).trans ((h S').1 l)

lemma xos_empty {f : Finset T → ℝ} (hf : IsXOS f) : f ∅ = 0 := by
  obtain ⟨k, a, ha, h⟩ := hf
  obtain ⟨l, hl⟩ := (h ∅).2
  simp [hl]

lemma xos_subadd {f : Finset T → ℝ} (hf : IsXOS f) : IsSubadditive f := by
  intro S S'
  obtain ⟨k, a, ha, h⟩ := hf
  obtain ⟨l, hl⟩ := (h (S ∪ S')).2
  rw [hl]
  have h1 := Finset.sum_union_inter (s₁ := S) (s₂ := S') (f := a l)
  have h2 : 0 ≤ ∑ j ∈ S ∩ S', a l j := Finset.sum_nonneg (fun j _ => ha l j)
  linarith [(h S).1 l, (h S').1 l]

lemma disjoint_others_own (M : Model ι T) (S : Finset T) (i : ι) :
    Disjoint (M.others S i) (M.own S i) := by
  rw [Finset.disjoint_left]
  intro x hx hx2
  simp only [Model.others, Model.own, Finset.mem_filter] at hx hx2
  exact hx.2 hx2.2

lemma own_ownBy (M : Model ι T) (S : Finset T) (N : Finset ι) (i : ι) :
    M.own (M.ownBy S N) i = if i ∈ N then M.own S i else ∅ := by
  ext x
  simp only [Model.own, Model.ownBy, Finset.mem_filter]
  split_ifs with hi
  · simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨⟨h1, h3 ▸ hi⟩, h3⟩
  · simp only [Finset.notMem_empty, iff_false, not_and]
    intro h1 h3; exact hi (h3 ▸ h1.2)

lemma ownBy_compl (M : Model ι T) (S : Finset T) (i : ι) :
    M.ownBy S (Finset.univ.erase i) = M.others S i := by
  ext x; simp [Model.ownBy, Model.others]

lemma ownBy_univ (M : Model ι T) (S : Finset T) : M.ownBy S Finset.univ = S := by
  ext x; simp [Model.ownBy]

lemma xos_ineq2 (M : Model ι T) (hf : IsXOS M.f) (S : Finset T) (N : Finset ι) :
    ∑ i ∈ N, (M.f S - M.f (M.others S i)) ≤ M.f (M.ownBy S N) := by
  obtain ⟨k, a, ha, h⟩ := hf
  obtain ⟨l, hl⟩ := (h S).2
  have step : ∀ i, M.f S - M.f (M.others S i) ≤ ∑ j ∈ M.own S i, a l j := by
    intro i
    have h1 := (h (M.others S i)).1 l
    have h2 : ∑ j ∈ S, a l j = ∑ j ∈ M.others S i, a l j + ∑ j ∈ M.own S i, a l j := by
      rw [← Finset.sum_union (disjoint_others_own M S i), others_union_own]
    linarith
  calc ∑ i ∈ N, (M.f S - M.f (M.others S i)) ≤ ∑ i ∈ N, ∑ j ∈ M.own S i, a l j :=
        Finset.sum_le_sum (fun i _ => step i)
    _ = ∑ j ∈ M.ownBy S N, a l j := by
        rw [← Finset.sum_fiberwise_of_maps_to (s := M.ownBy S N) (t := N) (g := M.owner)
          (fun x hx => (Finset.mem_filter.1 hx).2)]
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr _ (fun _ _ => rfl)
        ext x; simp only [Model.own, Model.ownBy, Finset.mem_filter]
        constructor
        · rintro ⟨h1, h3⟩; exact ⟨⟨h1, h3 ▸ hi⟩, h3⟩
        · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
    _ ≤ M.f (M.ownBy S N) := (h _).1 l

lemma expect_sum (D : PMF (Finset T)) (N : Finset ι) (g : ι → Finset T → ℝ) :
    expect D (fun S => ∑ i ∈ N, g i S) = ∑ i ∈ N, expect D (g i) := by
  unfold expect
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

lemma zero_on_supp (D : PMF (Finset T)) (g : Finset T → ℝ) (hg : ∀ S, D S ≠ 0 → 0 ≤ g S)
    (h : expect D g ≤ 0) : ∀ S, D S ≠ 0 → g S = 0 := by
  intro S0 hS0
  unfold expect at h
  have hnn : ∀ S ∈ (Finset.univ : Finset (Finset T)), 0 ≤ (D S).toReal * g S := by
    intro S _
    by_cases hS : D S = 0
    · simp [hS]
    · exact mul_nonneg ENNReal.toReal_nonneg (hg S hS)
  have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 (le_antisymm h (Finset.sum_nonneg hnn))
    S0 (Finset.mem_univ _)
  have hpos : 0 < (D S0).toReal := ENNReal.toReal_pos hS0 (PMF.apply_ne_top D S0)
  rcases mul_eq_zero.1 hz with h | h
  · linarith
  · exact h

/-- feasible profiles for the share vector `β`: zero-share agents incur zero cost -/
def Feas (M : Model ι T) (β : ι → ℝ) (S : Finset T) : Prop :=
  ∀ i, β i = 0 → M.cost i (M.own S i) = 0

/-- the weighted potential (Lean's `x / 0 = 0` handles zero shares on feasible profiles) -/
noncomputable def Pot (M : Model ι T) (β : ι → ℝ) (S : Finset T) : ℝ :=
  M.f S - ∑ i, M.cost i (M.own S i) / β i

lemma own_replace (M : Model ι T) (S X : Finset T) (i : ι) (hX : X ⊆ M.actions i) (k : ι) :
    M.own (M.others S i ∪ X) k = if k = i then X else M.own S k := by
  have hXi : ∀ x ∈ X, M.owner x = i := fun x hx => (Finset.mem_filter.1 (hX hx)).2
  ext x
  simp only [Model.own, Model.others, Finset.mem_filter, Finset.mem_union]
  split_ifs with hk
  · subst hk
    constructor
    · rintro ⟨h | h, h2⟩
      · exact absurd h2 h.2
      · exact h
    · intro h; exact ⟨Or.inr h, hXi x h⟩
  · simp only [Finset.mem_filter]
    constructor
    · rintro ⟨h | h, h2⟩
      · exact ⟨h.1, h2⟩
      · exact absurd (h2.symm.trans (hXi x h)) hk
    · rintro ⟨h, h2⟩; exact ⟨Or.inl ⟨h, by rw [h2]; exact hk⟩, h2⟩

lemma pne_of_pot_max (M : Model ι T) (β : ι → ℝ) (hβ : ∀ i, 0 ≤ β i)
    (hc : ∀ i, ∀ X ⊆ M.actions i, 0 ≤ M.cost i X) (S : Finset T) (hS : Feas M β S)
    (hmax : ∀ S', Feas M β S' → Pot M β S' ≤ Pot M β S) : M.IsPNE β S := by
  intro i X hX
  rw [others_union_own]
  by_cases hβi : β i = 0
  · rw [hβi, hS i hβi]
    have := hc i X hX
    linarith
  have hown2 := own_replace M S X i hX
  have hF : Feas M β (M.others S i ∪ X) := by
    intro k hk; rw [hown2]; split_ifs with h
    · exact absurd (h ▸ hk) hβi
    · exact hS k hk
  have hle := hmax _ hF
  unfold Pot at hle
  have hsumdiff : ∑ k, M.cost k (M.own (M.others S i ∪ X) k) / β k -
      ∑ k, M.cost k (M.own S k) / β k = M.cost i X / β i - M.cost i (M.own S i) / β i := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · rw [hown2]; simp
    · intro k _ hk; rw [hown2]; simp [hk]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hβpos : 0 < β i := lt_of_le_of_ne (hβ i) (Ne.symm hβi)
  have h3 : M.f (M.others S i ∪ X) - M.f S ≤ M.cost i X / β i - M.cost i (M.own S i) / β i := by
    linarith
  have h4 := mul_le_mul_of_nonneg_left h3 hβpos.le
  rw [mul_sub, mul_sub, mul_div_cancel₀ _ hβi, mul_div_cancel₀ _ hβi] at h4
  linarith

lemma pot_le_f (M : Model ι T) (β : ι → ℝ) (hβ : ∀ i, 0 ≤ β i)
    (hc : ∀ i, ∀ X ⊆ M.actions i, 0 ≤ M.cost i X) (S : Finset T) : Pot M β S ≤ M.f S := by
  unfold Pot
  have : 0 ≤ ∑ i, M.cost i (M.own S i) / β i :=
    Finset.sum_nonneg (fun i _ => div_nonneg (hc i _ (own_subset_actions M S i)) (hβ i))
  linarith

lemma exists_pot_max (M : Model ι T) (β : ι → ℝ) (hc0 : ∀ i, M.cost i ∅ = 0) :
    ∃ S, Feas M β S ∧ ∀ S', Feas M β S' → Pot M β S' ≤ Pot M β S := by
  classical
  have hne : (Finset.univ.filter (Feas M β)).Nonempty := by
    refine ⟨∅, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro i _
    have : M.own ∅ i = ∅ := by ext x; simp [Model.own]
    rw [this, hc0]
  obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image _ (Pot M β) hne
  refine ⟨S, (Finset.mem_filter.1 hS).2, fun S' hS' => hmax S' ?_⟩
  simp [hS']

lemma dropout_of_cce (M : Model ι T) (hc0 : ∀ i, M.cost i ∅ = 0) (α : ι → ℝ)
    (D : PMF (Finset T)) (hD : M.IsCCE α D) : M.IsDropoutStable α D := by
  intro i
  have h := hD i ∅ (Finset.empty_subset _)
  simp only [others_union_own, Finset.union_empty, hc0, sub_zero] at h
  exact h

/-- Scaling-for-Existence (general normalized non-negative costs): every maximizer of the scaled
potential over feasible profiles is a PNE with the reward guarantee. -/
lemma gse_bound (M : Model ι T) (hf : IsXOS M.f) (hc0 : ∀ i, M.cost i ∅ = 0)
    (hc : ∀ i, ∀ X ⊆ M.actions i, 0 ≤ M.cost i X) (α : ι → ℝ) (hα : ∀ i, 0 ≤ α i)
    (D : PMF (Finset T)) (hD : M.IsDropoutStable α D) (N : Finset ι) (γ : ℝ) (hγ : 1 < γ)
    (S' : Finset T) (hS' : Feas M (fun i => if i ∈ N then γ * α i else 0) S')
    (hmax : ∀ S'', Feas M (fun i => if i ∈ N then γ * α i else 0) S'' →
      Pot M (fun i => if i ∈ N then γ * α i else 0) S'' ≤
        Pot M (fun i => if i ∈ N then γ * α i else 0) S') :
    M.IsPNE (fun i => if i ∈ N then γ * α i else 0) S' ∧
      (1 - 1 / γ) * expect D (fun S => M.f (M.ownBy S N)) ≤ M.f S' := by
  set β : ι → ℝ := fun i => if i ∈ N then γ * α i else 0 with hβdef
  have hγpos : 0 < γ := by linarith
  have hβ : ∀ i, 0 ≤ β i := by
    intro i; simp only [hβdef]; split_ifs
    · exact mul_nonneg hγpos.le (hα i)
    · exact le_rfl
  refine ⟨pne_of_pot_max M β hβ hc S' hS' hmax, ?_⟩
  -- zero-share agents have zero cost on the support
  have hzero : ∀ i, α i = 0 → ∀ S, D S ≠ 0 → M.cost i (M.own S i) = 0 := by
    intro i hαi
    apply zero_on_supp D _ (fun S _ => hc i _ (own_subset_actions M S i))
    have h := hD i
    simp only [hαi, zero_mul, zero_sub] at h
    rw [expect_const] at h
    have e : (expect D fun S => -M.cost i (M.own S i)) = - expect D (fun S => M.cost i (M.own S i)) := by
      unfold expect; rw [← Finset.sum_neg_distrib]; congr 1; ext S; ring
    linarith
  have hfeas : ∀ S, D S ≠ 0 → Feas M β (M.ownBy S N) := by
    intro S hS i hβi
    rw [own_ownBy]
    split_ifs with hi
    · have : α i = 0 := by
        simp only [hβdef, if_pos hi] at hβi
        rcases mul_eq_zero.1 hβi with h | h
        · linarith
        · exact h
      exact hzero i this S hS
    · exact hc0 i
  have hpot : ∀ S, Pot M β (M.ownBy S N) =
      M.f (M.ownBy S N) - (1 / γ) * ∑ i ∈ N, M.cost i (M.own S i) / α i := by
    intro S
    unfold Pot
    congr 1
    rw [Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ N)]
    have h2 : ∑ x ∈ Finset.univ.filter (fun x => ¬ x ∈ N), M.cost x (M.own (M.ownBy S N) x) / β x = 0 := by
      apply Finset.sum_eq_zero; intro i hi
      simp only [Finset.mem_filter] at hi
      simp [hβdef, hi.2]
    rw [h2, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
    apply Finset.sum_congr rfl
    intro i hi
    rw [own_ownBy, if_pos hi]
    simp only [hβdef, if_pos hi]
    rw [div_mul_eq_div_div_swap]; ring
  -- E[Σ_{i∈N} c/α] ≤ E f(S_N)
  have hcostbound : ∑ i ∈ N, expect D (fun S => M.cost i (M.own S i) / α i) ≤
      expect D (fun S => M.f (M.ownBy S N)) := by
    calc ∑ i ∈ N, expect D (fun S => M.cost i (M.own S i) / α i)
        ≤ ∑ i ∈ N, expect D (fun S => M.f S - M.f (M.others S i)) := by
          apply Finset.sum_le_sum
          intro i _
          by_cases hαi : α i = 0
          · simp only [hαi, div_zero]
            rw [expect_const]
            apply expect_nonneg
            intro S _
            have := xos_mono hf (M.others S i) S (Finset.filter_subset _ _)
            linarith
          · have hαpos : 0 < α i := lt_of_le_of_ne (hα i) (Ne.symm hαi)
            have h := hD i
            have e1 : expect D (fun S => M.cost i (M.own S i) / α i) =
                (1 / α i) * expect D (fun S => M.cost i (M.own S i)) := by
              rw [← expect_mul_left]; congr 1; ext S; ring
            have e2 : expect D (fun S => α i * M.f S - M.cost i (M.own S i)) =
                α i * expect D M.f - expect D (fun S => M.cost i (M.own S i)) := by
              rw [expect_sub, expect_mul_left]
            have e3 : expect D (fun S => α i * M.f (M.others S i)) =
                α i * expect D (fun S => M.f (M.others S i)) := expect_mul_left _ _ _
            have e4 : expect D (fun S => M.f S - M.f (M.others S i)) =
                expect D M.f - expect D (fun S => M.f (M.others S i)) := expect_sub _ _ _
            rw [e1, e4]
            rw [e2, e3] at h
            rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hαpos]
            nlinarith
      _ = expect D (fun S => ∑ i ∈ N, (M.f S - M.f (M.others S i))) := (expect_sum D N _).symm
      _ ≤ expect D (fun S => M.f (M.ownBy S N)) :=
          expect_mono D _ _ (fun S _ => xos_ineq2 M hf S N)
  have hEpot : (1 - 1 / γ) * expect D (fun S => M.f (M.ownBy S N)) ≤
      expect D (fun S => Pot M β (M.ownBy S N)) := by
    simp_rw [hpot]
    rw [expect_sub, expect_mul_left, expect_sum]
    have : 0 < 1 / γ := by positivity
    nlinarith
  have hEle : expect D (fun S => Pot M β (M.ownBy S N)) ≤ Pot M β S' := by
    have := expect_mono D (fun S => Pot M β (M.ownBy S N)) (fun _ => Pot M β S')
      (fun S hS => hmax _ (hfeas S hS))
    rwa [expect_const] at this
  linarith [pot_le_f M β hβ hc S']

end
end BBCAux
namespace BBCAux
lemma partition_34 {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i)
    (ha34 : ∀ i, a i ≤ 3/4) (hsum : ∑ i, a i < 1) :
    ∃ B : Finset ι, ∑ i ∈ B, a i ≤ 3/4 ∧ ∑ i ∈ Finset.univ \ B, a i ≤ 3/4 := by
  obtain ⟨B, hBmem, hBmax⟩ := Finset.exists_max_image
    ((Finset.univ : Finset (Finset ι)).filter (fun B => ∑ i ∈ B, a i ≤ 3/4))
    (fun B => ∑ i ∈ B, a i) ⟨∅, by simp; norm_num⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hBmem hBmax
  refine ⟨B, hBmem, ?_⟩
  have htot : ∑ i ∈ Finset.univ \ B, a i + ∑ i ∈ B, a i = ∑ i, a i :=
    Finset.sum_sdiff (Finset.subset_univ B)
  by_cases h14 : 1/4 ≤ ∑ i ∈ B, a i
  · linarith
  · push Not at h14
    have hk0 : ∀ k ∈ Finset.univ \ B, a k ≤ 0 := by
      intro k hk
      have hkB : k ∉ B := (Finset.mem_sdiff.1 hk).2
      by_cases hk14 : 1/4 < a k
      · have := hBmax {k} (by simp only [Finset.sum_singleton]; exact ha34 k)
        simp only [Finset.sum_singleton] at this; linarith
      · push Not at hk14
        have hins := hBmax (insert k B) (by rw [Finset.sum_insert hkB]; linarith)
        rw [Finset.sum_insert hkB] at hins; linarith
    have := Finset.sum_nonpos hk0
    linarith
end BBCAux
namespace BBCAux
open BlackBoxContracts

lemma ownBy_union_compl {ι T : Type*} [Fintype ι] [DecidableEq ι] [Fintype T] [DecidableEq T]
    (M : Model ι T) (S : Finset T) (B : Finset ι) :
    M.ownBy S B ∪ M.ownBy S (Finset.univ \ B) = S := by
  ext x; simp only [Model.ownBy, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff,
    Finset.mem_univ, true_and]; tauto

lemma sum_ite_scale {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℝ) (N : Finset ι) (γ : ℝ) :
    ∑ i, (if i ∈ N then γ * a i else 0) = γ * ∑ i ∈ N, a i := by
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.mul_sum]

/-- Theorem 3.1 (existence) for general normalized non-negative costs (Remark 3.2). -/
theorem lifting_general {ι T : Type*} [Fintype ι] [DecidableEq ι] [Fintype T] [DecidableEq T]
    (M : Model ι T) (αs : ι → ℝ) (Ds : PMF (Finset T))
    (hf : IsXOS M.f) (hc0 : ∀ i, M.cost i ∅ = 0) (hc : ∀ i, ∀ X ⊆ M.actions i, 0 ≤ M.cost i X)
    (hαs : IsContract αs) (hD : M.IsCCE αs Ds) :
    ∃ (α : ι → ℝ) (S : Finset T), IsContract α ∧ M.IsPNE α S ∧
      (1 / 112) * ((1 - ∑ i, αs i) * expect Ds M.f) ≤ (1 - ∑ i, α i) * M.f S := by
  set P := 1 - ∑ i, αs i with hP
  set EF := expect Ds M.f with hEFdef
  have hEF0 : 0 ≤ EF := expect_nonneg _ _ (fun S _ => xos_nonneg hf S)
  have hdrop := dropout_of_cce M hc0 αs Ds hD
  have hαs0 : ∀ i, 0 ≤ αs i := fun i => (hαs i).1
  have hown0 : ∀ i, M.own ∅ i = ∅ := fun i => by ext x; simp [Model.own]
  by_cases hPpos : P ≤ 0
  · refine ⟨fun _ => 0, ∅, fun _ => ⟨le_rfl, zero_le_one⟩, ?_, ?_⟩
    · intro i X hX
      rw [hown0, hc0]
      have := hc i X hX
      simp only [zero_mul, zero_sub, sub_zero]; linarith
    · simp only [Finset.sum_const_zero, sub_zero, one_mul, xos_empty hf]
      nlinarith
  push Not at hPpos
  have hsub := xos_subadd hf
  have hmono := xos_mono hf
  have hsumαs0 : 0 ≤ ∑ i, αs i := Finset.sum_nonneg (fun i _ => hαs0 i)
  have hP1 : P ≤ 1 := by linarith
  have gse : ∀ (N : Finset ι) (γ : ℝ), 1 < γ → ∃ S', M.IsPNE (fun i => if i ∈ N then γ * αs i else 0) S' ∧
      (1 - 1/γ) * expect Ds (fun S => M.f (M.ownBy S N)) ≤ M.f S' := by
    intro N γ hγ
    obtain ⟨S', hS', hmax⟩ := exists_pot_max M (fun i => if i ∈ N then γ * αs i else 0) hc0
    exact ⟨S', gse_bound M hf hc0 hc αs hαs0 Ds hdrop N γ hγ S' hS' hmax⟩
  have hcontr : ∀ (N : Finset ι) (γ : ℝ), 0 < γ → γ * ∑ i ∈ N, αs i ≤ 1 →
      IsContract (fun i => if i ∈ N then γ * αs i else 0) := by
    intro N γ hγ hle i
    by_cases hi : i ∈ N
    · simp only [if_pos hi]
      refine ⟨mul_nonneg hγ.le (hαs0 i), le_trans ?_ hle⟩
      exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun j _ => hαs0 j) hi) hγ.le
    · simp only [if_neg hi]; exact ⟨le_rfl, zero_le_one⟩
  by_cases hbig : ∃ i, 3/4 < αs i
  · obtain ⟨i, hi⟩ := hbig
    have hsplit := Finset.add_sum_erase Finset.univ αs (Finset.mem_univ i)
    have hrest0 : 0 ≤ ∑ j ∈ Finset.univ.erase i, αs j := Finset.sum_nonneg (fun j _ => hαs0 j)
    have hrest : ∑ j ∈ Finset.univ.erase i, αs j ≤ 1/4 := by linarith
    have hPle : P ≤ 1 - αs i := by linarith
    set Ei := expect Ds (fun S => M.f (M.own S i)) with hEi
    set Emi := expect Ds (fun S => M.f (M.others S i)) with hEmi
    have hEi0 : 0 ≤ Ei := expect_nonneg _ _ (fun S _ => xos_nonneg hf _)
    have hEmi0 : 0 ≤ Emi := expect_nonneg _ _ (fun S _ => xos_nonneg hf _)
    have hEF : EF ≤ Ei + Emi := by
      rw [hEi, hEmi, ← expect_add]
      apply expect_mono; intro S _
      have := hsub (M.others S i) (M.own S i); rw [others_union_own] at this; linarith
    have hαi1 : αs i ≤ 1 := (hαs i).2
    by_cases hA : 4 * Emi ≤ (1 - αs i) * Ei
    · -- Case A: incentivize agent i alone
      set ai := (1 + αs i) / 2 with hai
      set d := (1 - αs i) / 2 with hd
      have hdpos : 0 < d := by
        by_contra h; push Not at h
        -- d ≤ 0 means αs i ≥ 1, then P ≤ 0
        linarith
      let α : ι → ℝ := fun j => if j = i then ai else 0
      obtain ⟨S, hSmem, hSmax⟩ := Finset.exists_max_image (M.actions i).powerset
        (fun X => ai * M.f X - M.cost i X) ⟨∅, Finset.empty_mem_powerset _⟩
      rw [Finset.mem_powerset] at hSmem
      have hSi : ∀ x ∈ S, M.owner x = i := fun x hx => (Finset.mem_filter.1 (hSmem hx)).2
      have hownk : ∀ k, k ≠ i → M.own S k = ∅ := by
        intro k hk; ext x; simp only [Model.own, Finset.mem_filter, Finset.notMem_empty, iff_false,
          not_and]
        intro hx hxk; exact hk (hxk ▸ hSi x hx)
      have hoth : M.others S i = ∅ := by
        ext x; simp only [Model.others, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and,
          not_not]
        exact hSi x
      have hownS : M.own S i = S := by
        ext x; simp only [Model.own, Finset.mem_filter, and_iff_left_iff_imp]; exact hSi x
      refine ⟨α, S, ?_, ?_, ?_⟩
      · intro j; simp only [α]; split_ifs
        · constructor <;> linarith
        · exact ⟨le_rfl, zero_le_one⟩
      · intro k X hX
        by_cases hk : k = i
        · subst hk
          simp only [α, if_true]
          rw [hoth, hownS, Finset.empty_union, Finset.empty_union]
          exact hSmax X (Finset.mem_powerset.2 hX)
        · simp only [α, if_neg hk, zero_mul, zero_sub]
          rw [hownk k hk, hc0]
          have := hc k X hX; linarith
      · -- the bound
        set Ec := expect Ds (fun S => M.cost i (M.own S i)) with hEc
        have h4 : ai * Ei - Ec ≤ ai * M.f S - M.cost i S := by
          have := expect_mono Ds (fun S' => ai * M.f (M.own S' i) - M.cost i (M.own S' i))
            (fun _ => ai * M.f S - M.cost i S)
            (fun S' _ => hSmax _ (Finset.mem_powerset.2 (own_subset_actions M S' i)))
          rw [expect_const, expect_sub, expect_mul_left] at this
          exact this
        have h5 : αs i * M.f S - M.cost i S ≤ αs i * (Ei + Emi) - Ec := by
          have h := hD i S hSmem
          have hl : αs i * M.f S - M.cost i S ≤
              expect Ds (fun S' => αs i * M.f (M.others S' i ∪ S) - M.cost i S) := by
            have := expect_mono Ds (fun _ => αs i * M.f S - M.cost i S)
              (fun S' => αs i * M.f (M.others S' i ∪ S) - M.cost i S)
              (fun S' _ => by
                have := hmono S (M.others S' i ∪ S) Finset.subset_union_right
                have := mul_le_mul_of_nonneg_left this (hαs0 i)
                linarith)
            rwa [expect_const] at this
          have hr : expect Ds (fun S' => αs i * M.f (M.others S' i ∪ M.own S' i) -
              M.cost i (M.own S' i)) ≤ αs i * (Ei + Emi) - Ec := by
            rw [expect_sub, expect_mul_left, hEi, hEmi, ← expect_add]
            have := expect_mono Ds (fun S' => M.f (M.others S' i ∪ M.own S' i))
              (fun S' => M.f (M.own S' i) + M.f (M.others S' i))
              (fun S' _ => by have := hsub (M.others S' i) (M.own S' i); linarith)
            have := mul_le_mul_of_nonneg_left this (hαs0 i)
            linarith
          linarith
        have hsumα : ∑ j, α j = ai := by
          simp only [α]; rw [Finset.sum_ite_eq']; simp
        rw [hsumα]
        have hdd : ai - αs i = d := by rw [hai, hd]; ring
        have h1ai : 1 - ai = d := by rw [hai, hd]; ring
        rw [h1ai]
        have hEmi_le : Emi ≤ d * Ei / 2 := by
          have : (1 - αs i) * Ei = 2 * d * Ei := by rw [hd]; ring
          linarith
        have hdfS : d * Ei / 2 ≤ d * M.f S := by
          have h6 : d * M.f S ≥ d * Ei - αs i * Emi := by
            have : (ai - αs i) * M.f S ≥ (ai - αs i) * Ei - αs i * Emi := by nlinarith
            rw [hdd] at this; exact this
          have h7 : αs i * Emi ≤ Emi := by nlinarith
          linarith
        have hd8 : d < 1 / 8 := by rw [hd]; linarith
        have hEmi16 : Emi ≤ Ei / 16 := by nlinarith
        have hEF2 : EF ≤ 17 / 16 * Ei := by linarith
        have hPEF : P * EF ≤ (2 * d) * (17 / 16 * Ei) := by
          apply mul_le_mul _ hEF2 hEF0 (by linarith)
          rw [hd]; linarith
        nlinarith
    · -- Case B: drop agent i, scale the rest by 2
      push Not at hA
      set N := Finset.univ.erase i with hN
      obtain ⟨S', hS'pne, hS'bd⟩ := gse N 2 (by norm_num)
      have hown : expect Ds (fun S => M.f (M.ownBy S N)) = Emi := by
        rw [hEmi]; congr 1; ext S; rw [hN, ownBy_compl]
      rw [hown] at hS'bd
      refine ⟨_, S', hcontr N 2 (by norm_num) (by linarith), hS'pne, ?_⟩
      rw [sum_ite_scale]
      have hfS0 : 0 ≤ M.f S' := xos_nonneg hf S'
      have h1 : P * EF ≤ 5 * Emi := by
        have a1 : P * EF ≤ P * (Ei + Emi) := mul_le_mul_of_nonneg_left hEF hPpos.le
        have a2 : P * Ei ≤ (1 - αs i) * Ei := mul_le_mul_of_nonneg_right hPle hEi0
        have a3 : P * Emi ≤ Emi := by nlinarith
        nlinarith
      have h2 : (1 / 2) * M.f S' ≤ (1 - 2 * ∑ j ∈ N, αs j) * M.f S' :=
        mul_le_mul_of_nonneg_right (by linarith) hfS0
      nlinarith
  · -- Case C: all shares at most 3/4
    push Not at hbig
    obtain ⟨B, hB1, hB2⟩ := partition_34 αs hαs0 hbig (by linarith)
    set E1 := expect Ds (fun S => M.f (M.ownBy S B)) with hE1
    set E2 := expect Ds (fun S => M.f (M.ownBy S (Finset.univ \ B))) with hE2
    have hEF12 : EF ≤ E1 + E2 := by
      rw [hE1, hE2, ← expect_add]
      apply expect_mono; intro S _
      have := hsub (M.ownBy S B) (M.ownBy S (Finset.univ \ B))
      rw [ownBy_union_compl] at this; exact this
    obtain ⟨Bb, hBb, hEb⟩ : ∃ Bb : Finset ι, ∑ i ∈ Bb, αs i ≤ 3/4 ∧
        EF / 2 ≤ expect Ds (fun S => M.f (M.ownBy S Bb)) := by
      by_cases h12 : E2 ≤ E1
      · exact ⟨B, hB1, by linarith⟩
      · exact ⟨_, hB2, by linarith⟩
    obtain ⟨S', hS'pne, hS'bd⟩ := gse Bb (7/6) (by norm_num)
    have hsum0 : 0 ≤ ∑ i ∈ Bb, αs i := Finset.sum_nonneg (fun i _ => hαs0 i)
    refine ⟨_, S', hcontr Bb (7/6) (by norm_num) (by linarith), hS'pne, ?_⟩
    rw [sum_ite_scale]
    have hfS0 : 0 ≤ M.f S' := xos_nonneg hf S'
    have h2 : (1 / 8) * M.f S' ≤ (1 - 7/6 * ∑ i ∈ Bb, αs i) * M.f S' :=
      mul_le_mul_of_nonneg_right (by linarith) hfS0
    have h3 : P * EF ≤ EF := by nlinarith
    nlinarith
end BBCAux

open BlackBoxContracts BBCAux

theorem solution {ι T : Type*} [Fintype ι] [DecidableEq ι] [Fintype T] [DecidableEq T]
    (M : Model ι T) (αs : ι → ℝ) (Ds : PMF (Finset T))
    (hf : IsXOS M.f) (hc0 : ∀ i, M.cost i ∅ = 0) (hc : ∀ i, ∀ X ⊆ M.actions i, 0 ≤ M.cost i X)
    (hαs : IsContract αs) (hD : M.IsCCE αs Ds) :
    ∃ (α : ι → ℝ) (S : Finset T), IsContract α ∧ M.IsPNE α S ∧
      (1 / 112) * ((1 - ∑ i, αs i) * expect Ds M.f) ≤ (1 - ∑ i, α i) * M.f S :=
  lifting_general M αs Ds hf hc0 hc hαs hD
