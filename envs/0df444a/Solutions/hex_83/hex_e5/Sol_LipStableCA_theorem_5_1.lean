-- Prove2me | solution 1 for LipStableCA.theorem_5_1
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:32:56.126388+00:00
-- url     : https://prove2.me/submissions/c1e4cc78-6d00-4daa-9279-9e3d1d2bf1b6

import Definitions.hex_3f.hex_97.Def_LipStableCA_offerBundle
import Definitions.hex_61.hex_99.Def_LipStableCA_Mechanism
import Definitions.hex_46.hex_cf.Def_LipStableCA_targetProfile
import Definitions.hex_3a.hex_25.Def_LipStableCA_IsLipschitz

open MeasureTheory ComplementFreeCA.CFRounding Classical

open LipStableCA

private theorem valid_update {n m : ℕ} {v : Profile n m} (hv : IsProfile v) (i : Fin n)
    {u : Finset (Fin m) → ℝ} (hu : IsValuation u) : IsProfile (Function.update v i u) := by
  intro j
  by_cases h : j = i
  · simpa [h] using hu
  · simpa [h] using hv j

private theorem law_integral {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (M : Mechanism n m Ω) {v : Profile n m} (hv : Measurable (M.alloc v))
    (f : Alloc n m → ℝ) : (∫ ω, f (M.alloc v ω) ∂μ) = ∑ T, M.law μ v T * f T := by
  rw [← integral_map hv.aemeasurable (measurable_of_finite f).aestronglyMeasurable,
    integral_fintype Integrable.of_finite]
  apply Finset.sum_congr rfl
  intro T _
  rw [smul_eq_mul, measureReal_def, Measure.map_apply hv (measurableSet_singleton _)]
  rfl

private theorem law_int {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {A : Ω → Alloc n m} (hA : Measurable A) (f : Alloc n m → ℝ) :
    Integrable (fun ω => f (A ω)) μ :=
  (integrable_map_measure (measurable_of_finite f).aestronglyMeasurable hA.aemeasurable).mp Integrable.of_finite

private theorem law_valid {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (M : Mechanism n m Ω) {v : Profile n m} (hv : Measurable (M.alloc v)) :
    IsLaw (M.law μ v) := by
  refine ⟨fun _ => measureReal_nonneg, ?_⟩
  simpa using (law_integral μ M hv (fun _ => 1)).symm

private theorem emd_ge {n m : ℕ} {p q : Alloc n m → ℝ} (hp : IsLaw p) (hq : IsLaw q)
    (f g : Alloc n m → ℝ) (h : ∀ S T, f S + g T ≤ l1Dist S T) :
    (∑ S, p S * f S) + (∑ T, q T * g T) ≤ emd p q := by
  apply le_csInf
  · refine ⟨_, fun x => p x.1 * q x.2, ⟨fun x => mul_nonneg (hp.1 _) (hq.1 _), ?_, ?_⟩, rfl⟩
    · intro S; simp only [← Finset.mul_sum, hq.2, mul_one]
    · intro T; simp only [← Finset.sum_mul, hp.2, one_mul]
  · rintro _ ⟨γ, hγ, rfl⟩
    have hf : (∑ x : Alloc n m × Alloc n m, γ x * f x.1) = ∑ S, p S * f S := by
      rw [Fintype.sum_prod_type]
      simp only [← Finset.sum_mul, hγ.2.1]
    have hg : (∑ x : Alloc n m × Alloc n m, γ x * g x.2) = ∑ T, q T * g T := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      simp only [← Finset.sum_mul, hγ.2.2]
    rw [← hf, ← hg, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro x _
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (h _ _) (hγ.1 _)

private theorem ld_same {x : ℝ} (hx : 0 ≤ x) : ld x x = 0 := by
  rcases hx.eq_or_lt with h|h
  · simp [← h, ld]
  · simp [ld, h.ne', h]

private noncomputable def flat {m : ℕ} (t : ℝ) (Q : Finset (Fin m)) : ℝ := if Q = ∅ then 0 else t * t

private noncomputable def bump {m : ℕ} (t : ℝ) (j : Fin m) (Q : Finset (Fin m)) : ℝ :=
  flat t Q + if j ∈ Q then t else 0

private theorem valid_flat {m : ℕ} (t : ℝ) : IsValuation (flat (m := m) t) := by
  refine ⟨if_pos rfl, ?_⟩
  intro A B h
  by_cases ha : A = ∅
  · simp only [flat, if_pos ha]; split <;> nlinarith [sq_nonneg t]
  · have hb := Finset.nonempty_iff_ne_empty.mp ((Finset.nonempty_iff_ne_empty.mpr ha).mono h)
    simp [flat,ha,hb]

private theorem valid_bump {m : ℕ} {t : ℝ} (ht : 0 < t) (j : Fin m) : IsValuation (bump t j) := by
  constructor
  · change bump t j ∅ = 0
    simp [bump,flat]
  · intro A B h
    apply add_le_add ((valid_flat t).2 A B h)
    by_cases ha : j ∈ A
    · simp [ha,h ha]
    · rw [if_neg ha]
      split
      · exact ht.le
      · exact le_rfl

private theorem flat_dist {n m : ℕ} (v : Profile n m) (hv : IsProfile v) (i : Fin n) {t : ℝ} (ht : 0 < t)
    (j : Fin m) : profileDist (Function.update v i (flat t)) (Function.update v i (bump t j)) ≤
      ENNReal.ofReal (1 / t) := by
  rw [profileDist, Finset.sum_eq_single i]
  · apply iSup_le; intro B; apply iSup_le; intro hb
    simp only [Function.update_self, bump, flat, if_neg hb]
    by_cases hj : j ∈ B
    · rw [if_pos hj]
      have hp : 0 < t*t := by positivity
      have hp' : 0 < t*t + t := by positivity
      simp only [ld,hp.ne',false_and,if_false,hp,hp',and_self,if_true]
      apply ENNReal.ofReal_le_ofReal
      rw [Real.log_div hp.ne' hp'.ne', abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr
        (Real.log_le_log hp (le_add_of_nonneg_right ht.le))), ← Real.log_div hp'.ne' hp.ne']
      apply (Real.log_le_sub_one_of_pos (div_pos hp' hp)).trans
      apply le_of_eq
      field_simp
      <;> ring
    · rw [if_neg hj, add_zero, ld_same (by positivity)]
      exact bot_le
  · intro k _ hki
    apply le_antisymm _ bot_le
    apply iSup_le; intro B; apply iSup_le; intro _
    have hn := (hv k).2 ∅ B (Finset.empty_subset _)
    rw [(hv k).1] at hn
    simp [hki, ld_same hn]
  · simp

private theorem ic_update {n m : ℕ} {S : Profile n m → Alloc n m} {p : Profile n m → Fin n → ℝ}
    (hs : IsTruthful S p) {v : Profile n m} (hv : IsProfile v) (i : Fin n)
    {u w : Finset (Fin m) → ℝ} (hu : IsValuation u) (hw : IsValuation w) :
    u ((S (Function.update v i w)).1 i) - p (Function.update v i w) i ≤
      u ((S (Function.update v i u)).1 i) - p (Function.update v i u) i := by
  simpa using hs i _ w (valid_update hv i hu) hw

private theorem gain_bound {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (M : Mechanism n m Ω) (hM : M.Measurable) (hUT : M.IsUT μ) {K : ℝ} (hK : IsLipschitz (M.law μ) K)
    (i : Fin n) (v : Profile n m) (hv : IsProfile v) {t : ℝ} (ht : 0 < t) (j : Fin m) :
    μ.real {ω | j ∈ (M.alloc (Function.update v i (bump t j)) ω).1 i ∧
      j ∉ (M.alloc (Function.update v i (flat t)) ω).1 i} ≤ |K| * (1/t) := by
  let u := Function.update v i (flat t)
  let w := Function.update v i (bump t j)
  have hu : IsProfile u := valid_update hv i (valid_flat t)
  have hw : IsProfile w := valid_update hv i (valid_bump ht j)
  let E := {ω | j ∈ (M.alloc w ω).1 i ∧ j ∉ (M.alloc u ω).1 i}
  have hE : MeasurableSet E := by
    have hs : MeasurableSet {T : Alloc n m | j ∈ T.1 i} := Set.toFinite _ |>.measurableSet
    exact ((hM w hw) hs).inter ((hM u hu) hs).compl
  let f := fun T : Alloc n m => incidence T i j
  have he : μ.real E = (∫ ω, f (M.alloc w ω) ∂μ) - (∫ ω, f (M.alloc u ω) ∂μ) := by
    rw [← integral_sub (law_int μ (hM w hw) f) (law_int μ (hM u hu) f), ← integral_indicator_one hE]
    apply integral_congr_ae
    filter_upwards [hUT] with ω hω
    have h₁ := ic_update hω hv i (valid_flat t) (valid_bump ht j)
    have h₂ := ic_update hω hv i (valid_bump ht j) (valid_flat t)
    change flat t ((M.alloc w ω).1 i) - M.pay w ω i ≤ flat t ((M.alloc u ω).1 i) - M.pay u ω i at h₁
    change bump t j ((M.alloc u ω).1 i) - M.pay u ω i ≤ bump t j ((M.alloc w ω).1 i) - M.pay w ω i at h₂
    by_cases a : j ∈ (M.alloc w ω).1 i <;> by_cases b : j ∈ (M.alloc u ω).1 i
    all_goals simp [Set.indicator, E, f, incidence, a, b]
    simp only [bump, if_neg a, if_pos b] at h₂
    linarith
  change μ.real E ≤ _
  rw [he, law_integral μ M (hM w hw) f, law_integral μ M (hM u hu) f]
  have hd : ∀ S T, -f S + f T ≤ l1Dist S T := by
    intro S T
    rw [neg_add_eq_sub]
    apply le_trans (le_abs_self _)
    rw [abs_sub_comm]
    unfold l1Dist
    apply le_trans _ (Finset.single_le_sum (f := fun k => ∑ l, |incidence S k l - incidence T k l|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))
    exact Finset.single_le_sum (f := fun l => |incidence S i l - incidence T i l|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
  have hb := emd_ge (law_valid μ M (hM u hu)) (law_valid μ M (hM w hw)) (fun T => -f T) f hd
  simp only [mul_neg, Finset.sum_neg_distrib, neg_add_eq_sub] at hb
  have hdist : profileDist u w ≤ ENNReal.ofReal (1 / t) := flat_dist v hv i ht j
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hdist
  rw [ENNReal.toReal_ofReal (by positivity)] at hreal
  exact hb.trans ((hK _ _ hu hw (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hdist)).trans
    (mul_le_mul (le_abs_self K) hreal ENNReal.toReal_nonneg (abs_nonneg _)))

private theorem rigid_seed {n m : ℕ} (S : Profile n m → Alloc n m) (p : Profile n m → Fin n → ℝ)
    (hs : IsTruthful S p) (i : Fin n) (v : Profile n m) (hv : IsProfile v)
    (good : ∀ N : ℕ, ∃ t : ℝ, (N : ℝ) < t ∧ ∀ j : Fin m,
      j ∈ (S (Function.update v i (bump t j))).1 i → j ∈ (S (Function.update v i (flat t))).1 i) :
    (offerBundle S i v ≠ ∅ → ∃ u₀, IsValuation u₀ ∧
      (S (Function.update v i u₀)).1 i = offerBundle S i v ∧
      ∀ u, IsValuation u → (S (Function.update v i u)).1 i ≠ ∅ →
        p (Function.update v i u₀) i ≤ p (Function.update v i u) i) ∧
    (∀ u, IsValuation u → IsStrictlyMonotone u →
      (S (Function.update v i u)).1 i = offerBundle S i v ∨ (S (Function.update v i u)).1 i = ∅) := by
  classical
  let B := offerBundle S i v
  let A := fun u => (S (Function.update v i u)).1 i
  let P := fun u => p (Function.update v i u) i
  have sub : ∀ u, IsValuation u → A u ⊆ B := by
    intro u hu j hj
    have hn : A u ≠ ∅ := Finset.nonempty_iff_ne_empty.mp ⟨j,hj⟩
    exact Finset.mem_biUnion.mpr ⟨A u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn, u, hu, rfl⟩,hj⟩
  have att : ∀ j ∈ B, ∃ u, IsValuation u ∧ j ∈ A u := by
    intro j hj
    obtain ⟨Q,hQ,hjQ⟩ := Finset.mem_biUnion.mp hj
    obtain ⟨u,hu,he⟩ := (Finset.mem_filter.mp hQ).2.2
    exact ⟨u,hu,by unfold A; rw [he]; exact hjQ⟩
  have core : B ≠ ∅ → ∃ u₀, IsValuation u₀ ∧ A u₀ = B ∧
      ∀ u, IsValuation u → A u ≠ ∅ → P u₀ ≤ P u := by
    intro hn
    let zero : Finset (Fin m) → ℝ := fun _ => 0
    have hzero : IsValuation zero := ⟨rfl,fun _ _ _ => le_rfl⟩
    have ev : ∀ᶠ N : ℕ in Filter.atTop, ∀ j ∈ B, ∃ u, IsValuation u ∧ j ∈ A u ∧ P u - P zero < (N : ℝ) := by
      apply Filter.eventually_all.mpr
      intro j
      by_cases hj : j ∈ B
      · obtain ⟨u,hu,hju⟩ := att j hj
        obtain ⟨N,hN⟩ := exists_nat_gt (P u - P zero)
        filter_upwards [Filter.eventually_ge_atTop N] with k hk
        exact fun _ => ⟨u,hu,hju,hN.trans_le (by exact_mod_cast hk)⟩
      · exact Filter.Eventually.of_forall (fun _ h => (hj h).elim)
    obtain ⟨N,hN⟩ := ev.exists
    obtain ⟨t,ht,hgood⟩ := good N
    have ht0 : 0 < t := lt_of_le_of_lt (by positivity) ht
    have hb : A (flat t) = B := by
      apply Finset.Subset.antisymm (sub _ (valid_flat t))
      intro j hj
      obtain ⟨u,hu,hju,hpu⟩ := hN j hj
      apply hgood j
      by_contra hnot
      have hnn : A u ≠ ∅ := Finset.nonempty_iff_ne_empty.mp ⟨j,hju⟩
      have hic : bump t j (A u) - P u ≤ bump t j (A (bump t j)) - P (bump t j) :=
        ic_update hs hv i (valid_bump ht0 j) hu
      have hp : 0 - P (bump t j) ≤ 0 - P zero := ic_update hs hv i hzero (valid_bump ht0 j)
      change j ∉ A (bump t j) at hnot
      simp only [bump, flat, if_neg hnn, if_pos hju, if_neg hnot, add_zero] at hic
      split at hic <;> nlinarith [sq_nonneg t]
    refine ⟨flat t,valid_flat t,hb,?_⟩
    intro u hu hnu
    have hic : flat t (A u) - P u ≤ flat t (A (flat t)) - P (flat t) := ic_update hs hv i (valid_flat t) hu
    rw [hb,flat,if_neg hnu,flat,if_neg hn] at hic
    linarith
  refine ⟨core, ?_⟩
  intro u hu hstrict
  change A u = B ∨ A u = ∅
  by_cases he : A u = ∅
  · exact Or.inr he
  left
  have hsub := sub u hu
  have hn : B ≠ ∅ := Finset.nonempty_iff_ne_empty.mp ((Finset.nonempty_iff_ne_empty.mpr he).mono hsub)
  obtain ⟨w,hw,hew,hpw⟩ := core hn
  by_contra hne
  have hlt := hstrict _ _ (show A u ⊂ B from ⟨hsub,fun hb => hne (Finset.Subset.antisymm hsub hb)⟩)
  have hic : u (A w) - P w ≤ u (A u) - P u := ic_update hs hv i hu hw
  rw [hew] at hic
  linarith [hpw u hu he]

private theorem lemma_5_4 {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (M : Mechanism n m Ω) (hM : M.Measurable) (hUT : M.IsUT μ) (hLip : ∃ K, IsLipschitz (M.law μ) K)
    (i : Fin n) (v : Profile n m) (hv : IsProfile v) :
    ∀ᵐ ω ∂μ,
      (offerBundle (fun u => M.alloc u ω) i v ≠ ∅ →
        ∃ u₀, IsValuation u₀ ∧
          (M.alloc (Function.update v i u₀) ω).1 i = offerBundle (fun u => M.alloc u ω) i v ∧
          ∀ u, IsValuation u → (M.alloc (Function.update v i u) ω).1 i ≠ ∅ →
            M.pay (Function.update v i u₀) ω i ≤ M.pay (Function.update v i u) ω i) ∧
      (∀ u, IsValuation u → IsStrictlyMonotone u →
        (M.alloc (Function.update v i u) ω).1 i = offerBundle (fun u => M.alloc u ω) i v ∨
          (M.alloc (Function.update v i u) ω).1 i = ∅) := by
  obtain ⟨K,hK⟩ := hLip
  let E := fun (t : ℝ) (j : Fin m) => {ω | j ∈ (M.alloc (Function.update v i (bump t j)) ω).1 i ∧
    j ∉ (M.alloc (Function.update v i (flat t)) ω).1 i}
  have hg : ∀ᵐ ω ∂μ, ∀ N : ℕ, ∃ t : ℝ, (N : ℝ) < t ∧ ω ∉ ⋃ j, E t j := by
    rw [ae_all_iff]
    intro N
    rw [ae_iff, ← measureReal_eq_zero_iff]
    let F := {ω | ¬ ∃ t : ℝ, (N : ℝ) < t ∧ ω ∉ ⋃ j, E t j}
    change μ.real F = 0
    by_contra hn
    have hp : 0 < μ.real F := lt_of_le_of_ne measureReal_nonneg (Ne.symm hn)
    obtain ⟨t,ht⟩ := exists_gt (max (N : ℝ) (m * |K| / μ.real F))
    have hN : (N : ℝ) < t := (le_max_left _ _).trans_lt ht
    have ht0 : 0 < t := (Nat.cast_nonneg N).trans_lt hN
    have hs : F ⊆ ⋃ j, E t j := fun ω hω => by
      by_contra h
      exact hω ⟨t,hN,h⟩
    have hle := (measureReal_mono (μ := μ) hs).trans ((measureReal_iUnion_fintype_le (μ := μ) (E t)).trans
      (Finset.sum_le_sum (fun j _ => gain_bound μ M hM hUT hK i v hv ht0 j)))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, ← mul_div_assoc,
      mul_one, le_div_iff₀ ht0] at hle
    have hlt := (div_lt_iff₀ hp).mp ((le_max_right _ _).trans_lt ht)
    linarith
  filter_upwards [hUT,hg] with ω hω hgω
  apply rigid_seed _ _ hω i v hv
  intro N
  obtain ⟨t,ht,hg'⟩ := hgω N
  refine ⟨t,ht,?_⟩
  intro j hj
  by_contra hn
  exact hg' (Set.mem_iUnion.mpr ⟨j,hj,hn⟩)

private theorem activeSum {n q : ℕ} {R : Type} [AddCommMonoid R] (hqn : q ≤ n) (f : Fin n → R)
    (hf : ∀ i : Fin n, q ≤ i.val → f i = 0) :
    (∑ i, f i) = ∑ i : Fin q, f (Fin.castLE hqn i) := by
  let e := Fin.castLE hqn
  have hi : Function.Injective e := fun i j h => Fin.ext (congrArg (@Fin.val n) h)
  rw [← Finset.sum_image hi.injOn]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ h
  apply hf
  by_contra! hl
  exact h (Finset.mem_image.mpr ⟨⟨i.val,hl⟩,Finset.mem_univ _,rfl⟩)

private theorem target_props {m q k : ℕ} {Y : Fin q → Finset (Fin m)} (hY : Y ∈ targetTuples q k m) :
    (∀ a, (Y a).card = k) ∧ ∀ a b, a ≠ b → Disjoint (Y a) (Y b) := (Finset.mem_filter.mp hY).2

private theorem active_card {n m q : ℕ} (hqn : q ≤ n) (S : Alloc n m) :
    (∑ a : Fin q, (S.1 (Fin.castLE hqn a)).card) =
      (Finset.univ.biUnion (fun a : Fin q => S.1 (Fin.castLE hqn a))).card := by
  symm
  apply Finset.card_biUnion
  intro a _ b _ hab
  exact S.2 _ _ (fun he => hab (Fin.ext (congrArg (@Fin.val n) he)))

private noncomputable def hits {n m q : ℕ} (hqn : q ≤ n) (Y : Fin q → Finset (Fin m)) (S : Alloc n m) :=
  (Finset.univ.filter fun a : Fin q => Y a ⊆ S.1 (Fin.castLE hqn a)).card

private theorem target_sum {n m q : ℕ} (hqn : q ≤ n) (Y : Fin q → Finset (Fin m)) (S : Alloc n m) :
    welfare (targetProfile Y : Profile n m) S.1 = (hits hqn Y S : ℝ) +
      ((Finset.univ.biUnion (fun a : Fin q => S.1 (Fin.castLE hqn a))).card : ℝ) / m := by
  rw [welfare, activeSum hqn]
  · simp only [targetProfile, Fin.coe_castLE, Fin.isLt, dif_pos, Finset.sum_add_distrib,
      ← Finset.sum_div, ← Nat.cast_sum, active_card, hits, ← Finset.sum_filter, Finset.sum_const,
      nsmul_eq_mul, mul_one]
  · intro i hi; simp [targetProfile, not_lt_of_ge hi]

private theorem observation_5_5 {n m q k : ℕ} (hq : 1 ≤ q) (hqn : q ≤ n) (hk : 1 ≤ k) (hqk : 2 * (q * k) ≤ m)
    (Y : Fin q → Finset (Fin m)) (hY : Y ∈ targetTuples q k m) :
    IsProfile (targetProfile Y : Profile n m) ∧
    (∀ i : Fin n, i.val < q → IsStrictlyMonotone ((targetProfile Y : Profile n m) i)) ∧
    opt (targetProfile Y : Profile n m) = (q : ℝ) + 1 ∧
    ∀ S : Alloc n m, welfare (targetProfile Y : Profile n m) S.1 ≤
      ((Finset.univ.filter fun a : Fin q => Y a ⊆ S.1 (Fin.castLE hqn a)).card : ℝ) + 1 := by
  have hm : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by nlinarith)
  obtain ⟨hcard,hdis⟩ := target_props hY
  have strict : ∀ i : Fin n, i.val < q → IsStrictlyMonotone ((targetProfile Y : Profile n m) i) := by
    intro i hi A B hAB
    simp only [targetProfile,dif_pos hi]
    apply add_lt_add_of_le_of_lt
    · split
      · next h => rw [if_pos (h.trans hAB.1)]
      · split <;> norm_num
    · exact div_lt_div_of_pos_right (by exact_mod_cast Finset.card_lt_card hAB) hm
  have val : IsProfile (targetProfile Y : Profile n m) := by
    intro i
    by_cases hi : i.val < q
    · constructor
      · have hn : ¬ Y ⟨i.val,hi⟩ ⊆ ∅ := by
          intro h
          have := Finset.card_le_card h
          rw [hcard, Finset.card_empty] at this
          omega
        simp [IsNormalized, targetProfile, hi, hn]
      · intro A B h
        by_cases hh : A = B
        · rw [hh]
        exact (strict i hi _ _ ⟨h,fun h' => hh (Finset.Subset.antisymm h h')⟩).le
    · simp [IsValuation, IsNormalized, IsMonotone, targetProfile, hi]
  have upper : ∀ S : Alloc n m, welfare (targetProfile Y : Profile n m) S.1 ≤ (hits hqn Y S : ℝ) + 1 := by
    intro S
    rw [target_sum hqn]
    apply add_le_add_right
    apply (div_le_one hm).mpr
    exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)
  refine ⟨val, strict, le_antisymm ?_ ?_, upper⟩
  · apply Finset.sup'_le
    intro S _
    apply (upper S).trans
    apply add_le_add_left
    unfold hits
    exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin q)
  · let a₀ : Fin q := ⟨0,hq⟩
    let U := Finset.univ.biUnion Y
    let A := fun a => Y a ∪ (if a = a₀ then Finset.univ \ U else ∅)
    have hsub : ∀ a, Y a ⊆ A a := fun _ => Finset.subset_union_left
    have hzero : ∀ a, Disjoint (Y a) (Finset.univ \ U) := by
      intro a
      apply Finset.disjoint_left.mpr
      intro j hj hj'
      exact (Finset.mem_sdiff.mp hj').2 (Finset.mem_biUnion.mpr ⟨a,Finset.mem_univ _,hj⟩)
    have hA : ∀ a b, a ≠ b → Disjoint (A a) (A b) := by
      intro a b hab
      by_cases ha : a = a₀ <;> by_cases hb : b = a₀
      · exact (hab (ha.trans hb.symm)).elim
      · unfold A; rw [if_pos ha, if_neg hb, Finset.union_empty, Finset.disjoint_union_left]
        exact ⟨hdis a b hab,(hzero b).symm⟩
      · unfold A; rw [if_neg ha, if_pos hb, Finset.union_empty, Finset.disjoint_union_right]
        exact ⟨hdis a b hab,hzero a⟩
      · unfold A; rw [if_neg ha, if_neg hb, Finset.union_empty, Finset.union_empty]
        exact hdis a b hab
    let S : Alloc n m := ⟨fun i => if hi : i.val < q then A ⟨i.val,hi⟩ else ∅,by
      intro i j h
      dsimp only
      split_ifs
      · exact hA _ _ (fun he => h (Fin.ext (congrArg (@Fin.val q) he)))
      all_goals simp⟩
    have he : ∀ a, S.1 (Fin.castLE hqn a) = A a := by
      intro a
      change (if hi : a.val < q then A ⟨a.val,hi⟩ else ∅) = A a
      rw [dif_pos a.isLt]
    have hall : Finset.univ.biUnion A = Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro j
      by_cases hj : j ∈ U
      · obtain ⟨a,ha,hja⟩ := Finset.mem_biUnion.mp hj
        exact Finset.mem_biUnion.mpr ⟨a,ha,hsub a hja⟩
      · exact Finset.mem_biUnion.mpr ⟨a₀,Finset.mem_univ _,by simp [A,hj]⟩
    have hsum := target_sum hqn Y S
    simp only [hits,he,hsub,Finset.filter_true,hall,Finset.card_univ,Fintype.card_fin,div_self hm.ne'] at hsum
    rw [← hsum]
    exact Finset.le_sup' (f := fun T : Alloc n m => welfare (targetProfile Y) T.1) (Finset.mem_univ S)

private theorem binom_half {a b : ℕ} (hab : 2*a ≤ b) (k : ℕ) :
    2 ^ k * a.choose k ≤ b.choose k := by
  induction k with
  | zero => simp
  | succ k ih =>
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < k+1)
    rw [mul_assoc, Nat.choose_succ_right_eq, Nat.choose_succ_right_eq]
    have h : 2 * (a - k) ≤ b - k := by omega
    calc
      _ = (2 ^ k * a.choose k) * (2 * (a-k)) := by ring
      _ ≤ _ := Nat.mul_le_mul ih h

private def sameRest {q m : ℕ} (a : Fin q) (Y Z : Fin q → Finset (Fin m)) := ∀ b, b ≠ a → Y b = Z b

private theorem rest_inj {q m : ℕ} {a : Fin q} {Y Z W : Fin q → Finset (Fin m)}
    (hz : sameRest a Y Z) (hw : sameRest a Y W) (he : Z a = W a) : Z = W := by
  funext b
  by_cases hb : b = a
  · rwa [hb]
  · exact (hz b hb).symm.trans (hw b hb)

private theorem rest_card {m q k : ℕ} {Y : Fin q → Finset (Fin m)} (hY : Y ∈ targetTuples q k m) (a : Fin q) :
    ((targetTuples q k m).filter (sameRest a Y)).card = (m - (q-1)*k).choose k := by
  obtain ⟨hc,hd⟩ := target_props hY
  let D := Finset.univ.erase a
  let R := Finset.univ \ D.biUnion Y
  have hr : R.card = m - (q-1)*k := by
    have hdis : Set.PairwiseDisjoint (D : Set (Fin q)) Y := fun i _ j _ h => hd i j h
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_biUnion hdis]
    simp [D,hc]
  rw [← hr, ← Finset.card_powersetCard]
  apply Finset.card_bij (fun Z _ => Z a)
  · intro Z hZ
    obtain ⟨hZ,hs⟩ := Finset.mem_filter.mp hZ
    obtain ⟨hz,hdz⟩ := target_props hZ
    refine Finset.mem_powersetCard.mpr ⟨?_,hz a⟩
    intro j hj
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩
    intro hj'
    obtain ⟨b,hb,hbj⟩ := Finset.mem_biUnion.mp hj'
    have hne := (Finset.mem_erase.mp hb).1
    rw [hs b hne] at hbj
    exact Finset.disjoint_left.mp (hdz b a hne) hbj hj
  · intro Z hZ W hW he
    exact rest_inj (Finset.mem_filter.mp hZ).2 (Finset.mem_filter.mp hW).2 he
  · intro B hB
    obtain ⟨hsub,hb⟩ := Finset.mem_powersetCard.mp hB
    have hdis : ∀ b, b ≠ a → Disjoint B (Y b) := by
      intro b hne
      apply Finset.disjoint_left.mpr
      intro j hj hj'
      exact (Finset.mem_sdiff.mp (hsub hj)).2 (Finset.mem_biUnion.mpr
        ⟨b, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩,hj'⟩)
    refine ⟨Function.update Y a B, Finset.mem_filter.mpr ⟨?_, ?_⟩, Function.update_self _ _ _⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · intro b; by_cases h : b = a <;> simp [h,hc,hb]
      · intro b c h
        by_cases hba : b = a
        · subst b; simpa [Ne.symm h] using hdis c h.symm
        by_cases hca : c = a
        · subst c; simpa [hba] using (hdis b hba).symm
        simpa [hba,hca] using hd b c h
    · intro b h; simp [h]

private theorem count_small {q m k : ℕ} (hk : 1 ≤ k) (hqk : 2 * (q * k) ≤ m)
    (a : Fin q)
    (H : (Fin q → Finset (Fin m)) → Prop) [DecidablePred H]
    (h : ∀ Y ∈ targetTuples q k m, ∃ B : Finset (Fin m), 4 * B.card ≤ m ∧
      ∀ Z ∈ targetTuples q k m, sameRest a Y Z → H Z → Z a ⊆ B) :
    2^k * ((targetTuples q k m).filter H).card ≤ (targetTuples q k m).card := by
  let U := targetTuples q k m
  let p := m - (q-1)*k
  have hp : 0 < p.choose k := by
    apply Nat.choose_pos
    have hq : 1 ≤ q := by have := a.isLt; omega
    have hmul : (q-1)*k + k = q*k := by rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hq]
    unfold p; omega
  let g := fun Y Z => if sameRest a Y Z ∧ H Z then (1 : ℕ) else 0
  have bound : ∀ Y ∈ U, 2^k * (∑ Z ∈ U, g Y Z) ≤ p.choose k := by
    intro Y hY
    obtain ⟨B,hB,hw⟩ := h Y hY
    have hmul : (q-1)*k ≤ q*k := Nat.mul_le_mul_right _ (by omega)
    have ht : 2 * B.card ≤ p := by unfold p; omega
    apply le_trans _ (binom_half ht k)
    apply Nat.mul_le_mul_left
    simp only [g, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    rw [← Finset.card_powersetCard]
    apply Finset.card_le_card_of_injOn (fun Z => Z a)
    · intro Z hZ
      obtain ⟨hz,hr,hH⟩ := Finset.mem_filter.mp hZ
      exact Finset.mem_powersetCard.mpr ⟨hw Z hz hr hH,(target_props hz).1 a⟩
    · intro Z hZ W hW he
      exact rest_inj (Finset.mem_filter.mp hZ).2.1 (Finset.mem_filter.mp hW).2.1 he
  have he : ∀ Z ∈ U, (∑ Y ∈ U, g Y Z) = if H Z then p.choose k else 0 := by
    intro Z hZ
    by_cases hz : H Z
    · have hs : ∀ Y, sameRest a Y Z ↔ sameRest a Z Y := fun Y =>
        ⟨fun h b hb => (h b hb).symm,fun h b hb => (h b hb).symm⟩
      simp only [g,hz,and_true,if_true, hs, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      exact rest_card hZ a
    · simp [g,hz]
  have ht := Finset.sum_le_sum bound
  rw [← Finset.mul_sum, Finset.sum_comm, Finset.sum_congr rfl he, ← Finset.sum_filter,
    Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, ← mul_assoc] at ht
  exact Nat.le_of_mul_le_mul_right ht hp

private theorem large_hits {n m q : ℕ} (hqn : q ≤ n) (S : Alloc n m) :
    (Finset.univ.filter (fun a : Fin q => m < 4 * (S.1 (Fin.castLE hqn a)).card)).card ≤ 3 := by
  let f := fun a : Fin q => (S.1 (Fin.castLE hqn a)).card
  let T := Finset.univ.filter fun a => m < 4 * f a
  have ht : ∑ a ∈ T, f a ≤ m := by
    apply le_trans (Finset.sum_le_sum_of_subset (Finset.subset_univ T))
    unfold f
    rw [active_card]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)
  have hb : T.card * (m + 1) ≤ 4 * ∑ a ∈ T, f a := by
    rw [Finset.mul_sum]
    have h := Finset.sum_le_sum (s := T) (f := fun _ => m + 1) (g := fun a => 4 * f a)
      (fun a h => (Finset.mem_filter.mp h).2)
    simpa using h
  change T.card ≤ 3
  by_contra! h
  have hx := Nat.mul_le_mul_right (m+1) (show 4 ≤ T.card by omega)
  omega

private theorem change_target {n m q : ℕ} (hqn : q ≤ n) {a : Fin q}
    {Y Z : Fin q → Finset (Fin m)} (h : sameRest a Y Z) :
    Function.update (targetProfile Y : Profile n m) (Fin.castLE hqn a)
      ((targetProfile Z : Profile n m) (Fin.castLE hqn a)) = targetProfile Z := by
  funext i
  by_cases hi : i = Fin.castLE hqn a
  · simp [hi]
  rw [Function.update_of_ne hi]
  funext Q
  unfold targetProfile
  split
  · next hlt =>
      have hn : (⟨i.val,hlt⟩ : Fin q) ≠ a := fun he => hi (Fin.ext (congrArg (@Fin.val q) he))
      rw [h _ hn]
  · rfl

private theorem count_hits {n m q k : ℕ} {Ω : Type*} (M : Mechanism n m Ω) (hqn : q ≤ n) (ω : Ω) :
    targetCount M hqn k ω = ∑ Y ∈ targetTuples q k m, hits hqn Y (M.alloc (targetProfile Y) ω) := by
  unfold targetCount hits
  rw [Finset.card_filter, Finset.sum_product, Finset.sum_comm]
  simp only [Finset.card_filter]

private theorem lemma_5_6 {n m q k : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (M : Mechanism n m Ω) (hM : M.Measurable) (hUT : M.IsUT μ)
    (hLip : ∃ K, IsLipschitz (M.law μ) K) (hq : 1 ≤ q) (hqn : q ≤ n) (hk : 1 ≤ k)
    (hqk : 2 * (q * k) ≤ m) :
    ∀ᵐ ω ∂μ, (targetCount M hqn k ω : ℝ) ≤
      (3 + (q : ℝ) * (2 : ℝ) ^ (-(k : ℤ))) * ((targetTuples q k m).card : ℝ) := by
  let U := targetTuples q k m
  let v := fun Y : Fin q → Finset (Fin m) => (targetProfile Y : Profile n m)
  let i := Fin.castLE hqn
  have hv : ∀ Y ∈ U, IsProfile (v Y) := fun Y h => (observation_5_5 hq hqn hk hqk Y h).1
  have hR : ∀ᵐ ω ∂μ, ∀ a : Fin q, ∀ Y ∈ U, ∀ u, IsValuation u → IsStrictlyMonotone u →
      (M.alloc (Function.update (v Y) (i a) u) ω).1 (i a) =
        offerBundle (fun x => M.alloc x ω) (i a) (v Y) ∨
      (M.alloc (Function.update (v Y) (i a) u) ω).1 (i a) = ∅ := by
    apply ae_all_iff.mpr; intro a
    apply ae_all_iff.mpr; intro Y
    by_cases hY : Y ∈ U
    · filter_upwards [lemma_5_4 μ M hM hUT hLip (i a) (v Y) (hv Y hY)] with ω hω
      exact fun _ => hω.2
    · exact Filter.Eventually.of_forall (fun _ h => (hY h).elim)
  filter_upwards [hR] with ω hω
  let S := fun Y => M.alloc (v Y) ω
  let A := fun a Y => (S Y).1 (i a)
  let H := fun (a : Fin q) (Y : Fin q → Finset (Fin m)) => Y a ⊆ A a Y ∧ 4 * (A a Y).card ≤ m
  have small : ∀ a, 2^k * (U.filter (H a)).card ≤ U.card := by
    intro a
    apply count_small hk hqk a
    intro Y hY
    let B := offerBundle (fun x => M.alloc x ω) (i a) (v Y)
    have he : ∀ Z ∈ U, sameRest a Y Z → H a Z → A a Z = B := by
      intro Z hZ hs hh
      have hst : IsStrictlyMonotone ((v Z) (i a)) := (observation_5_5 hq hqn hk hqk Z hZ).2.1 _ a.isLt
      have ho := hω a Y hY _ (hv Z hZ (i a)) hst
      have hup : Function.update (v Y) (i a) ((v Z) (i a)) = v Z := change_target hqn hs
      rw [hup] at ho
      rcases ho with h|h
      · exact h
      · have hc := Finset.card_le_card hh.1
        change A a Z = ∅ at h
        rw [(target_props hZ).1, h, Finset.card_empty] at hc
        omega
    by_cases hb : 4 * B.card ≤ m
    · refine ⟨B,hb,?_⟩
      intro Z hZ hs hh
      rw [← he Z hZ hs hh]
      exact hh.1
    · refine ⟨∅, by simp, ?_⟩
      intro Z hZ hs hh
      apply False.elim
      apply hb
      rw [← he Z hZ hs hh]
      exact hh.2
  have bound : targetCount M hqn k ω ≤ 3 * U.card + ∑ a, (U.filter (H a)).card := by
    rw [count_hits]
    have hpoint : ∀ Y ∈ U, hits hqn Y (S Y) ≤ 3 + ∑ a, if H a Y then 1 else 0 := by
      intro Y _
      have hlg : (∑ a, if m < 4 * (A a Y).card then (1 : ℕ) else 0) ≤ 3 := by
        rw [Finset.sum_boole]
        exact large_hits hqn (S Y)
      apply le_trans _ (Nat.add_le_add_right hlg _)
      rw [← Finset.sum_add_distrib, hits, Finset.card_filter]
      apply Finset.sum_le_sum
      intro a _
      by_cases h : Y a ⊆ A a Y
      · by_cases hg : 4 * (A a Y).card ≤ m
        · rw [if_pos (show H a Y from ⟨h,hg⟩)]; split_ifs <;> omega
        · rw [if_pos (not_le.mp hg)]; split_ifs <;> omega
      · rw [if_neg h]; exact Nat.zero_le _
    apply le_trans (Finset.sum_le_sum hpoint)
    rw [Finset.sum_add_distrib, Finset.sum_comm (s := U) (t := Finset.univ)]
    rw [Finset.sum_const, smul_eq_mul, mul_comm U.card]
    simp only [Finset.card_filter, le_refl]
  have hsmall : (∑ a, (U.filter (H a)).card : ℕ) * 2^k ≤ q * U.card := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun a _ => small a)
    rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
    rwa [mul_comm]
  have hr : ((∑ a, (U.filter (H a)).card : ℕ) : ℝ) ≤ (q : ℝ) * (U.card : ℝ) / (2 : ℝ)^k := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast hsmall
  have hb := Nat.cast_le (α := ℝ) |>.mpr bound
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hb
  rw [zpow_neg,zpow_natCast]
  apply le_trans hb
  unfold U at *
  rw [div_eq_mul_inv] at hr
  linarith

private theorem tuple_exists {q k m : ℕ} (h : 2*(q*k) ≤ m) : (targetTuples q k m).Nonempty := by
  let f := fun (a : Fin q) (b : Fin k) => (⟨a.val*k+b.val,by
    have hx := Nat.mul_le_mul_right k (show a.val+1 ≤ q from a.isLt)
    rw [Nat.add_mul,one_mul] at hx
    omega⟩ : Fin m)
  refine ⟨fun a => Finset.univ.image (f a), Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,?_⟩⟩
  · intro a
    have hi : Function.Injective (f a) := by
      intro b c he
      have he' := congrArg (@Fin.val m) he
      simp [f] at he'
      exact Fin.ext he'
    rw [Finset.card_image_of_injective _ hi, Finset.card_univ, Fintype.card_fin]
  · intro a b hab
    apply Finset.disjoint_left.mpr
    intro j hj hj'
    obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨d,_,he⟩ := Finset.mem_image.mp hj'
    have he' := congrArg (@Fin.val m) he
    simp only [f] at he'
    rcases lt_or_gt_of_ne hab with hlt|hlt
    · have hh := Nat.mul_le_mul_right k (show a.val+1 ≤ b.val from hlt)
      rw [Nat.add_mul,one_mul] at hh
      omega
    · have hh := Nat.mul_le_mul_right k (show b.val+1 ≤ a.val from hlt)
      rw [Nat.add_mul,one_mul] at hh
      omega

private theorem approx_one {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (M : Mechanism n m Ω) (hM : M.Measurable) {α : ℝ}
    (hα : IsApprox (M.law μ) α) : α ≤ 1 := by
  let v : Profile n m := fun _ Q => Q.card
  have hv : IsProfile v := by
    intro i
    refine ⟨by simp [IsNormalized, v],?_⟩
    intro A B h
    unfold v
    exact_mod_cast Finset.card_le_card h
  let i : Fin n := ⟨0,hn⟩
  let S : Alloc n m := ⟨fun j => if j = i then Finset.univ else ∅, by
    intro a b h
    by_cases ha : a = i <;> by_cases hb : b = i
    · exact (h (ha.trans hb.symm)).elim
    all_goals simp [ha,hb]⟩
  have hp : 0 < opt v := by
    apply lt_of_lt_of_le _ (Finset.le_sup' (f := fun T : Alloc n m => welfare v T.1) (Finset.mem_univ S))
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    apply lt_of_lt_of_le _ (Finset.single_le_sum (f := fun j => v j (S.1 j))
      (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ i))
    simpa [v,S] using hm'
  apply le_of_mul_le_mul_right _ hp
  rw [one_mul]
  apply (hα v hv).trans
  obtain ⟨hpos,hmass⟩ := law_valid μ M (hM v hv)
  calc
    _ ≤ ∑ S, M.law μ v S * opt v := Finset.sum_le_sum fun S _ =>
      mul_le_mul_of_nonneg_left (Finset.le_sup' (f := fun T : Alloc n m => welfare v T.1)
        (Finset.mem_univ S)) (hpos S)
    _ = opt v := by rw [← Finset.sum_mul, hmass, one_mul]

private theorem target_average {n m q k : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (M : Mechanism n m Ω) (hM : M.Measurable) (hUT : M.IsUT μ)
    (hLip : ∃ K, IsLipschitz (M.law μ) K) {α : ℝ} (hα : IsApprox (M.law μ) α)
    (hq : 1 ≤ q) (hqn : q ≤ n) (hk : 1 ≤ k) (hqk : 2 * (q * k) ≤ m) :
    α * (q + 1 : ℝ) ≤ 4 + (q : ℝ) * (2 : ℝ)^(-(k : ℤ)) := by
  let U := targetTuples q k m
  let v := fun Y : Fin q → Finset (Fin m) => (targetProfile Y : Profile n m)
  let F := fun Y ω => welfare (v Y) (M.alloc (v Y) ω).1
  have hv : ∀ Y ∈ U, IsProfile (v Y) := fun Y hY => (observation_5_5 hq hqn hk hqk Y hY).1
  have hi : ∀ Y ∈ U, Integrable (F Y) μ := fun Y hY =>
    law_int μ (hM _ (hv Y hY)) (fun S => welfare (v Y) S.1)
  have ht : ∀ Y ∈ U, α * (q + 1 : ℝ) ≤ ∫ ω, F Y ω ∂μ := by
    intro Y hY
    have h := hα _ (hv Y hY)
    have ho : opt (v Y) = (q : ℝ) + 1 := (observation_5_5 hq hqn hk hqk Y hY).2.2.1
    rw [ho] at h
    unfold F
    rw [law_integral μ M (hM (v Y) (hv Y hY)) (fun S => welfare (v Y) S.1)]
    exact h
  let C := 4 + (q : ℝ) * (2 : ℝ)^(-(k : ℤ))
  have htot : (∫ ω, ∑ Y ∈ U, F Y ω ∂μ) ≤ C * U.card := by
    apply le_trans _ (le_of_eq (integral_const (μ := μ) (C * U.card) |>.trans (by simp)))
    apply integral_mono_ae (integrable_finsetSum _ hi) (integrable_const _)
    filter_upwards [lemma_5_6 μ M hM hUT hLip hq hqn hk hqk] with ω hω
    have hpt : ∀ Y ∈ U, F Y ω ≤ (hits hqn Y (M.alloc (v Y) ω) : ℝ) + 1 :=
      fun Y hY => (observation_5_5 hq hqn hk hqk Y hY).2.2.2 _
    apply (Finset.sum_le_sum hpt).trans
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← Nat.cast_sum]
    rw [count_hits] at hω
    unfold C U v
    linarith
  have hsum := Finset.sum_le_sum ht
  rw [Finset.sum_const,nsmul_eq_mul,← integral_finsetSum _ hi] at hsum
  rw [mul_comm C] at htot
  have hp : 0 < (U.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr (tuple_exists hqk)
  exact le_of_mul_le_mul_left (hsum.trans htot) hp

theorem solution {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (M : Mechanism n m Ω) (hM : M.Measurable) (hUT : M.IsUT μ)
    (hLip : ∃ K, IsLipschitz (M.law μ) K) (α : ℝ) (hα : IsApprox (M.law μ) α) :
    α ≤ 48 / ratioParam n m := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  let L := Real.log ((m : ℝ)+1)
  have h2 : 1 / 2 ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < (2 : ℝ)⁻¹ by norm_num)
    rw [Real.log_inv] at h
    linarith
  have hL : 1 / 2 ≤ L := h2.trans (Real.log_le_log (by norm_num) (by linarith))
  have hLp : 0 < L := by linarith
  have hr : 0 < ratioParam n m := lt_min (by linarith) (div_pos (by linarith) hLp)
  let k := ⌈2 * L⌉₊
  have hk' : 2 * L ≤ (k : ℝ) := Nat.le_ceil _
  have hk : 1 ≤ k := by exact_mod_cast (show (1 : ℝ) ≤ k by linarith)
  have hkp : (0 : ℝ) < k := by linarith
  have hku : (k : ℝ) ≤ 4 * L := by
    have h : (k : ℝ) < 2 * L + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hm2 : (m : ℝ) ≤ (2 : ℝ)^k := by
    apply le_trans (le_add_of_nonneg_right zero_le_one)
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow]
    change L ≤ _
    nlinarith
  let x := (m : ℝ) / (2 * (k : ℝ))
  let q := min n ⌊x⌋₊
  have hqn : q ≤ n := min_le_left _ _
  have hqx : (q : ℝ) ≤ x := (Nat.cast_le.mpr (min_le_right n ⌊x⌋₊)).trans (Nat.floor_le (by unfold x; positivity))
  have hqk : 2 * (q * k) ≤ m := by
    have h := (le_div_iff₀ (by positivity : 0 < 2 * (k : ℝ))).mp hqx
    exact_mod_cast (show (2 : ℝ) * (q * (k : ℝ)) ≤ m by linarith)
  have hratio : ratioParam n m ≤ 8 * ((q : ℝ)+1) := by
    rcases le_total n ⌊x⌋₊ with h|h
    · have he : q = n := min_eq_left h
      rw [he]
      exact (min_le_left _ _).trans (by linarith)
    · have he : q = ⌊x⌋₊ := min_eq_right h
      have hx : x < (q : ℝ) + 1 := by rw [he]; exact Nat.lt_floor_add_one _
      have ht := (div_lt_iff₀ (by positivity : 0 < 2 * (k : ℝ))).mp hx
      apply (min_le_right _ _).trans
      apply (div_le_iff₀ hLp).mpr
      nlinarith [mul_le_mul_of_nonneg_left hku (show 0 ≤ (q : ℝ) + 1 by positivity)]
  rw [le_div_iff₀ hr]
  by_cases ha : α ≤ 0
  · exact (mul_nonpos_of_nonpos_of_nonneg ha hr.le).trans (by norm_num)
  have hmul := mul_le_mul_of_nonneg_left hratio (not_le.mp ha).le
  by_cases hq : 1 ≤ q
  · have ht := target_average μ M hM hUT hLip hα hq hqn hk hqk
    have hqm : q ≤ m := by nlinarith
    have hl : (q : ℝ) ≤ (2 : ℝ)^k := (Nat.cast_le.mpr hqm).trans hm2
    rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv] at ht
    linarith [(div_le_one (by positivity : 0 < (2 : ℝ)^k)).mpr hl]
  · have he : q = 0 := by omega
    rw [he,Nat.cast_zero] at hmul
    linarith [approx_one hn hm μ M hM hα]
