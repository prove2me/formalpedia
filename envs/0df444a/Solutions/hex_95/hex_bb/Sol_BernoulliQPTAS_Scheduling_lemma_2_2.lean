-- Prove2me | solution 1 for BernoulliQPTAS.Scheduling.lemma_2_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T14:01:11.93787+00:00
-- url     : https://prove2.me/submissions/75f03d44-2a93-4a5b-93b9-27bbf82d0262

import Definitions.hex_15.hex_73.Def_BQP_B

open scoped NNReal ENNReal BigOperators
set_option autoImplicit false

namespace BernoulliQPTAS.Scheduling
namespace QP
namespace M

variable {N m : ℕ}

def codeOpt : Option (Action N m) → Bool × ℕ × ℕ × ℝ≥0
  | none => (false, 0, 0, 0)
  | some a => (true, a.job.val, a.machine.val, a.time)

theorem treeCode_eq (t : PolicyTree N m) (l : List Bool) : treeCode t l = codeOpt (nodeAt t l) := by
  unfold treeCode codeOpt
  cases nodeAt t l <;> rfl

theorem codeOpt_inj : ∀ o o' : Option (Action N m), codeOpt o = codeOpt o' → o = o'
  | none, none, _ => rfl
  | none, some _, h => by simp [codeOpt] at h
  | some _, none, h => by simp [codeOpt] at h
  | some ⟨j, i, t⟩, some ⟨j', i', t'⟩, h => by
      simp only [codeOpt, Prod.mk.injEq, true_and] at h
      obtain ⟨h1, h2, h3⟩ := h
      have := Fin.ext h1; have := Fin.ext h2
      subst_vars; rfl

theorem eq_of_nodeAt : ∀ (t t' : PolicyTree N m), (∀ l, nodeAt t l = nodeAt t' l) → t = t'
  | .done, .done, _ => rfl
  | .done, .start _ _ _, h => by have := h []; simp [nodeAt] at this
  | .start _ _ _, .done, h => by have := h []; simp [nodeAt] at this
  | .start a z p, .start a' z' p', h => by
      have ha := h []
      simp only [nodeAt, Option.some.injEq] at ha
      have hz := eq_of_nodeAt z z' (fun l => by simpa [nodeAt] using h (false :: l))
      have hp := eq_of_nodeAt p p' (fun l => by simpa [nodeAt] using h (true :: l))
      subst ha hz hp; rfl

theorem treeCode_injective : Function.Injective (treeCode (N := N) (m := m)) := by
  intro t t' h
  apply eq_of_nodeAt
  intro l
  apply codeOpt_inj
  rw [← treeCode_eq, ← treeCode_eq, h]

instance : MeasurableSingletonClass (PolicyTree N m) where
  measurableSet_singleton t := by
    rw [MeasurableSpace.measurableSet_comap]
    refine ⟨{treeCode t}, measurableSet_singleton _, ?_⟩
    ext t'
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h => treeCode_injective h, fun h => h ▸ rfl⟩

theorem optimum_le_treeCost (I : Instance N m) (s : State N m) (t : PolicyTree N m)
    (h : Admissible I s t) : optimum I s ≤ treeCost I t := by
  have hadm : RandomAdmissible I s (deterministic t) := by
    unfold RandomAdmissible deterministic
    simp only
    rw [MeasureTheory.ae_dirac_eq]
    exact Filter.eventually_pure.mpr h
  calc optimum I s ≤ randomCost I (deterministic t) :=
        iInf_le (fun π : {π : RandomPolicy N m // RandomAdmissible I s π} => randomCost I π.val)
          ⟨deterministic t, hadm⟩
    _ = treeCost I t := by
        unfold randomCost deterministic
        exact MeasureTheory.lintegral_dirac t _

theorem minRelease_spec [NeZero m] (s : State N m) :
    ∃ i, max (s.free i) s.now = minRelease s ∧ ∀ k, minRelease s ≤ max (s.free k) s.now := by
  obtain ⟨i, -, hi⟩ := Finset.univ.exists_min_image (fun i => max (s.free i) s.now)
    Finset.univ_nonempty
  have hl : IsLeast (Set.range fun i => max (s.free i) s.now) (max (s.free i) s.now) :=
    ⟨⟨i, rfl⟩, by rintro _ ⟨k, rfl⟩; exact hi k (Finset.mem_univ _)⟩
  have heq : minRelease s = max (s.free i) s.now := hl.csInf_eq
  exact ⟨i, heq.symm, fun k => heq ▸ hi k (Finset.mem_univ _)⟩

theorem mem_nonIdle (I : Instance N m) : ∀ (fuel : ℕ) (s : State N m) (t : PolicyTree N m),
    t ∈ nonIdleTrees I fuel s → Admissible I s t ∧ NonIdling I s t
  | 0, s, t, h => by
      simp only [nonIdleTrees] at h
      split_ifs at h with h0
      · rw [Finset.mem_singleton] at h; subst h; exact ⟨h0, trivial⟩
      · simp at h
  | fuel + 1, s, t, h => by
      simp only [nonIdleTrees] at h
      split_ifs at h with h0
      · rw [Finset.mem_singleton] at h; subst h; exact ⟨h0, trivial⟩
      · simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_image, Finset.product_eq_sprod, Finset.mem_product] at h
        obtain ⟨j, hj, i, hi, ⟨z, p⟩, ⟨hz, hp⟩, rfl⟩ := h
        obtain ⟨hz1, hz2⟩ := mem_nonIdle I fuel _ z hz
        obtain ⟨hp1, hp2⟩ := mem_nonIdle I fuel _ p hp
        refine ⟨⟨⟨hj, ?_, ?_⟩, hz1, hp1⟩, ⟨rfl, hz2, hp2⟩⟩
        · show s.now ≤ minRelease s
          rw [← hi]; exact le_max_right _ _
        · show s.free i ≤ minRelease s
          rw [← hi]; exact le_max_left _ _

theorem pr_nonneg (I : Instance N m) (j : Fin N) : 0 ≤ pr I j := by
  unfold pr; exact_mod_cast (I.probability_pos j).le
theorem pr_le_one (I : Instance N m) (j : Fin N) : pr I j ≤ 1 := by
  unfold pr; exact_mod_cast I.probability_le_one j

theorem attain [NeZero m] (I : Instance N m) : ∀ (n : ℕ) (s : State N m),
    s.remaining.card = n → ∃ t ∈ nonIdleTrees I n s, rc I t ≤ V I (relv s) s.remaining
  | 0, s, hc => by
      have h0 : s.remaining = ∅ := Finset.card_eq_zero.mp hc
      refine ⟨.done, ?_, ?_⟩
      · simp [nonIdleTrees, h0]
      · rw [h0, V_empty]; simp [rc]
  | n + 1, s, hc => by
      have hne : s.remaining.Nonempty := by
        rw [← Finset.card_pos, hc]; omega
      have h0 : s.remaining ≠ ∅ := hne.ne_empty
      obtain ⟨j, hj, hjeq⟩ := Finset.exists_mem_eq_inf' hne (fun j =>
        rmin (relv s) + mu I j + (1 - pr I j) * V I (relv s) (s.remaining.erase j) +
          pr I j * V I (rsucc (relv s) (sz I j)) (s.remaining.erase j))
      obtain ⟨i, hi, hmin⟩ := minRelease_spec s
      set a : Action N m := ⟨j, i, minRelease s⟩ with ha
      have hcard : (s.remaining.erase j).card = n := by rw [Finset.card_erase_of_mem hj, hc]; rfl
      obtain ⟨t0, ht0, hr0⟩ := attain I n (advance I s a false) hcard
      obtain ⟨t1, ht1, hr1⟩ := attain I n (advance I s a true) hcard
      refine ⟨.start a t0 t1, ?_, ?_⟩
      · simp only [nonIdleTrees, h0, if_false]
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_image, Finset.product_eq_sprod, Finset.mem_product]
        exact ⟨j, hj, i, hi, ⟨t0, t1⟩, ⟨ht0, ht1⟩, rfl⟩
      · have hrelk : ∀ k, ((minRelease s : ℝ≥0) : ℝ) ≤ relv s k := by
          intro k
          show _ ≤ max ((s.free k : ℝ≥0) : ℝ) ((s.now : ℝ≥0) : ℝ)
          rw [← NNReal.coe_max]; exact_mod_cast hmin k
        have hreli : relv s i = ((minRelease s : ℝ≥0) : ℝ) := by
          show max ((s.free i : ℝ≥0) : ℝ) ((s.now : ℝ≥0) : ℝ) = _
          rw [← NNReal.coe_max, hi]
        have hm : ((minRelease s : ℝ≥0) : ℝ) = rmin (relv s) := by
          apply le_antisymm
          · exact hrelk _
          · rw [← hreli]; exact rmin_le _ i
        have hp0 : processing I j false = 0 := by simp [processing]
        have hpt : ((processing I j true : ℝ≥0) : ℝ) = sz I j := by simp only [processing, sz]; rfl
        have hsz : 0 ≤ sz I j := by unfold sz; exact_mod_cast (I.size_pos j).le
        have hnow : ∀ b, (advance I s a b).now = minRelease s := fun _ => rfl
        have hfo : ∀ b k, k ≠ i → (advance I s a b).free k = max (s.free k) (minRelease s) := by
          intro b k hk; simp [advance, ha, hk]
        have hfi : ∀ b, (advance I s a b).free i = minRelease s + processing I j b := by
          intro b; simp [advance, ha]
        -- zero successor
        have hz : PermLE (relv (advance I s a false)) (relv s) := by
          apply PermLE.of_le; intro k
          show max (((advance I s a false).free k : ℝ≥0) : ℝ) (((advance I s a false).now : ℝ≥0) : ℝ) ≤ _
          rw [hnow]
          by_cases hk : k = i
          · subst hk; rw [hfi, hp0, add_zero, max_self, hreli]
          · rw [hfo _ _ hk, NNReal.coe_max]
            exact max_le (max_le (le_max_left _ _) (hrelk k)) (hrelk k)
        -- positive successor
        have hp1 : PermLE (relv (advance I s a true))
            (Function.update (relv s) i (((minRelease s : ℝ≥0) : ℝ) + sz I j)) := by
          apply PermLE.of_le; intro k
          show max (((advance I s a true).free k : ℝ≥0) : ℝ) (((advance I s a true).now : ℝ≥0) : ℝ) ≤ _
          rw [hnow]
          by_cases hk : k = i
          · subst hk; rw [hfi, Function.update_self, NNReal.coe_add, hpt]
            exact max_le le_rfl (le_add_of_nonneg_right hsz)
          · rw [hfo _ _ hk, NNReal.coe_max, Function.update_of_ne hk]
            exact max_le (max_le (le_max_left _ _) (hrelk k)) (hrelk k)
        have hp2 : PermLE (Function.update (relv s) i (((minRelease s : ℝ≥0) : ℝ) + sz I j))
            (rsucc (relv s) (sz I j)) := by
          unfold rsucc
          apply PermLE.update_min (PermLE.refl _)
          · intro k; rw [hreli]; exact hrelk k
          · intro k; exact rmin_le (relv s) k
          · rw [hm]
        have hV0 := V_mono I hz (s.remaining.erase j)
        have hV1 := V_mono I (PermLE.trans hp1 hp2) (s.remaining.erase j)
        have hrem0 : (advance I s a false).remaining = s.remaining.erase j := rfl
        have hrem1 : (advance I s a true).remaining = s.remaining.erase j := rfl
        rw [hrem0] at hr0; rw [hrem1] at hr1
        rw [V_eq, dif_pos hne, hjeq]
        show ((minRelease s : ℝ≥0) : ℝ) + mu I j + (1 - pr I j) * rc I t0 + pr I j * rc I t1 ≤ _
        have hq0 := pr_nonneg I j
        have hq1 := pr_le_one I j
        have e0 : (1 - pr I j) * rc I t0 ≤ (1 - pr I j) * V I (relv s) (s.remaining.erase j) :=
          mul_le_mul_of_nonneg_left (hr0.trans hV0) (by linarith)
        have e1 : pr I j * rc I t1 ≤ pr I j * V I (rsucc (relv s) (sz I j)) (s.remaining.erase j) :=
          mul_le_mul_of_nonneg_left (hr1.trans hV1) hq0
        rw [hm]; linarith

theorem optimum_eq (I : Instance N m) [NeZero m] (s : State N m) :
    optimum I s = ENNReal.ofReal (V I (relv s) s.remaining) := by
  apply le_antisymm
  · obtain ⟨t, ht, hr⟩ := attain I _ s rfl
    calc optimum I s ≤ treeCost I t := optimum_le_treeCost I s t (mem_nonIdle I _ s t ht).1
      _ = ENNReal.ofReal (rc I t) := treeCost_eq_ofReal I s t (mem_nonIdle I _ s t ht).1
      _ ≤ _ := ENNReal.ofReal_le_ofReal hr
  · apply le_optimum
    intro t ht
    rw [treeCost_eq_ofReal I s t ht]
    exact ENNReal.ofReal_le_ofReal (V_le_rc I s t ht)

theorem totalMean_eq (I : Instance N m) (U : Finset (Fin N)) :
    totalMean I U = ENNReal.ofReal (Pm I U) := by
  unfold totalMean Pm
  rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => by
    unfold mu; exact mul_nonneg (pr_nonneg I j) (by unfold sz; exact_mod_cast (I.size_pos j).le))]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  unfold mu
  rw [ENNReal.ofReal_mul (pr_nonneg I j)]
  have h1 : pr I j = ((chance I j : ℝ≥0) : ℝ) := rfl
  have h2 : sz I j = ((processing I j true : ℝ≥0) : ℝ) := by simp only [processing, sz]; rfl
  rw [h1, h2, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]

theorem relv_initial (U : Finset (Fin N)) : relv (initialState (m := m) U) = fun _ => 0 := by
  funext k; simp [relv, initialState]

theorem optimum_initial [NeZero m] (I : Instance N m) (U : Finset (Fin N)) :
    optimum I (initialState U) = ENNReal.ofReal (V I (fun _ => 0) U) := by
  rw [optimum_eq, relv_initial]; rfl

theorem V_zero_nonneg [NeZero m] (I : Instance N m) (U : Finset (Fin N)) :
    0 ≤ V I (fun _ => 0) U := by
  have h := V_add_le I (fun _ => 0) (fun _ => le_rfl) (Finset.empty_subset U)
  rw [V_empty, zero_add] at h
  refine le_trans ?_ h
  unfold Pm mu
  exact Finset.sum_nonneg (fun j _ => mul_nonneg (pr_nonneg I j)
    (by unfold sz; exact_mod_cast (I.size_pos j).le))

theorem lemma21 {N m : ℕ} (I : Instance N m) (hm : 0 < m) (s : State N m) :
    let F := nonIdleTrees I s.remaining.card s
    F.Nonempty ∧
      (∀ t ∈ F, Admissible I s t ∧ NonIdling I s t) ∧
      (∃ t ∈ F, treeCost I t = optimum I s) := by
  have : NeZero m := ⟨by omega⟩
  intro F
  obtain ⟨t, ht, hr⟩ := attain I _ s rfl
  have hadm := (mem_nonIdle I _ s t ht).1
  refine ⟨⟨t, ht⟩, fun t' ht' => mem_nonIdle I _ s t' ht', t, ht, ?_⟩
  apply le_antisymm
  · rw [treeCost_eq_ofReal I s t hadm, optimum_eq]
    exact ENNReal.ofReal_le_ofReal hr
  · exact optimum_le_treeCost I s t hadm

theorem lemma22 {N m : ℕ} (I : Instance N m) (hm : 0 < m) :
    totalMean I Finset.univ ≤ optimum I (initialState Finset.univ) ∧
      ∀ U : Finset (Fin N), optimum I (initialState U) +
        totalMean I (Finset.univ \ U) ≤ optimum I (initialState Finset.univ) := by
  have : NeZero m := ⟨by omega⟩
  refine ⟨?_, fun U => ?_⟩
  · rw [totalMean_eq, optimum_initial]
    apply ENNReal.ofReal_le_ofReal
    have h := V_add_le I (fun _ => 0) (fun _ => le_rfl) (Finset.empty_subset Finset.univ)
    rw [V_empty, zero_add, Finset.sdiff_empty] at h
    exact h
  · rw [totalMean_eq, optimum_initial, optimum_initial,
      ← ENNReal.ofReal_add (V_zero_nonneg I U) (by
        unfold Pm mu
        exact Finset.sum_nonneg (fun j _ => mul_nonneg (pr_nonneg I j)
          (by unfold sz; exact_mod_cast (I.size_pos j).le)))]
    exact ENNReal.ofReal_le_ofReal
      (V_add_le I (fun _ => 0) (fun _ => le_rfl) (Finset.subset_univ U))

end M
end QP
end BernoulliQPTAS.Scheduling

open BernoulliQPTAS.Scheduling in
theorem solution {N m : ℕ} (I : Instance N m) (hm : 0 < m) (hmN : m < N) :
    totalMean I Finset.univ ≤ optimum I (initialState Finset.univ) ∧
      ∀ U : Finset (Fin N), optimum I (initialState U) +
        totalMean I (Finset.univ \ U) ≤ optimum I (initialState Finset.univ) :=
  QP.M.lemma22 I hm
