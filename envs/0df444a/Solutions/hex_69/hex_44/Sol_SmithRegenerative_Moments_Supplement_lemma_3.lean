-- Prove2me | solution 1 for SmithRegenerative.Moments.Supplement.lemma_3
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:35:36.440387+00:00
-- url     : https://prove2.me/submissions/f4abaf5b-cf8e-44df-ae9a-58971016b7e5

import Mathlib
import Definitions.hex_cd.hex_b0.Def_SmithRegenerative_Moments_Supplement_SMProcess

open SmithRegenerative
open SmithRegenerative.Moments
open SmithRegenerative.Moments.Supplement

open MeasureTheory Filter Topology

/-- Smith (1955), Lemma 3, p. 22, (4·5·1).
Formalization Note: separate sample spaces; same fresh initial label z. Regularity
is exactly (4·4·1), without assuming its claimed nonexplosion consequence. Hitting
probabilities are computed from finite-time indexed entries, not assumed path sums.
The minimal killed convention also defines these quantities on explosive trajectories. -/
theorem solution {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (M₁ : SMProcess Ω₁) (M₂ : SMProcess Ω₂)
    (hr₁ : M₁.S.Regular) (hr₂ : M₂.S.Regular)
    (h : ∀ i j : ℕ, M₁.S.finiteMass i j = M₂.S.finiteMass i j)
    (z : ℕ) : ∀ μ : ℕ, M₁.Q z μ = M₂.Q z μ := by
      intro μ
      have aux1 :
          (∀ i, M₁.P z {ω | (∀ k < 0, M₁.Y k ω ≠ μ ∧ M₁.W k ω < ⊤) ∧ M₁.Y 0 ω = i} = if i = z then 1 else 0) ∧
          (∀ n j, M₁.P z {ω | (∀ k < n + 1, M₁.Y k ω ≠ μ ∧ M₁.W k ω < ⊤) ∧ M₁.Y (n + 1) ω = j} =
            ∑' i, if i = μ then 0 else M₁.S.finiteMass i j *
              M₁.P z {ω | (∀ k < n, M₁.Y k ω ≠ μ ∧ M₁.W k ω < ⊤) ∧ M₁.Y n ω = i}) ∧
          (M₁.Q z μ = ∑' n, M₁.P z {ω | (∀ k < n, M₁.Y k ω ≠ μ ∧ M₁.W k ω < ⊤) ∧ M₁.Y n ω = μ}) := by
        have hsm : ∀ n, Measurable (smHistory M₁.Y M₁.W n) := fun n => by
          unfold smHistory
          exact (measurable_pi_iff.mpr fun k => M₁.measurable_Y _).prodMk
            (measurable_pi_iff.mpr fun k => M₁.measurable_W _)
        have hc : ∀ n i, @MeasurableSet Ω₁ (MeasurableSpace.comap (smHistory M₁.Y M₁.W n) inferInstance)
            {ω | (∀ k < n, M₁.Y k ω ≠ μ ∧ M₁.W k ω < ⊤) ∧ M₁.Y n ω = i} := by
          intro n i
          refine MeasurableSpace.measurableSet_comap.mpr
            ⟨{x | (∀ k : Fin n, x.1 k.castSucc ≠ μ ∧ x.2 k < ⊤) ∧ x.1 (Fin.last n) = i}, ?_, ?_⟩
          · have e : {x : (Fin (n + 1) → ℕ) × (Fin n → ENNReal) |
                (∀ k : Fin n, x.1 k.castSucc ≠ μ ∧ x.2 k < ⊤) ∧ x.1 (Fin.last n) = i} =
                (⋂ k : Fin n, ((fun x : (Fin (n + 1) → ℕ) × (Fin n → ENNReal) => x.1 k.castSucc) ⁻¹' {μ}ᶜ ∩
                  (fun x : (Fin (n + 1) → ℕ) × (Fin n → ENNReal) => x.2 k) ⁻¹' Set.Iio ⊤)) ∩
                  (fun x : (Fin (n + 1) → ℕ) × (Fin n → ENNReal) => x.1 (Fin.last n)) ⁻¹' {i} := by
              ext x; simp
            rw [e]
            refine MeasurableSet.inter (MeasurableSet.iInter fun k => MeasurableSet.inter ?_ ?_) ?_
            · exact ((measurable_pi_apply _).comp measurable_fst) (measurableSet_singleton μ).compl
            · exact ((measurable_pi_apply _).comp measurable_snd) measurableSet_Iio
            · exact ((measurable_pi_apply _).comp measurable_fst) (measurableSet_singleton i)
          · ext ω
            simp only [smHistory, Set.mem_preimage, Set.mem_ofPred_eq, Fin.val_castSucc, Fin.val_last]
            constructor
            · rintro ⟨h1, h2⟩; exact ⟨fun k hk => h1 ⟨k, hk⟩, h2⟩
            · rintro ⟨h1, h2⟩; exact ⟨fun k => h1 k k.2, h2⟩
        have hm : ∀ n i, MeasurableSet {ω | (∀ k < n, M₁.Y k ω ≠ μ ∧ M₁.W k ω < ⊤) ∧ M₁.Y n ω = i} :=
          fun n i => (hsm n).comap_le _ (hc n i)
        have := M₁.probability z
        refine ⟨?_, ?_, ?_⟩
        · intro i
          have e : {ω | (∀ k < 0, M₁.Y k ω ≠ μ ∧ M₁.W k ω < ⊤) ∧ M₁.Y 0 ω = i} =ᵐ[M₁.P z]
              (if i = z then Set.univ else ∅ : Set Ω₁) := by
            filter_upwards [M₁.initial z] with ω hω
            by_cases hiz : i = z
            · subst hiz; simp only [if_true]
              exact propext ⟨fun _ => trivial, fun _ => ⟨fun k hk => absurd hk (Nat.not_lt_zero k), hω⟩⟩
            · simp only [hiz, if_false]
              exact propext ⟨fun h => hiz (h.2.symm.trans hω), fun h => (h : False).elim⟩
          rw [measure_congr e]
          split_ifs <;> simp
        · intro n j
          have hU : {ω | (∀ k < n + 1, M₁.Y k ω ≠ μ ∧ M₁.W k ω < ⊤) ∧ M₁.Y (n + 1) ω = j} =
              ⋃ i, ({ω | (∀ k < n + 1, M₁.Y k ω ≠ μ ∧ M₁.W k ω < ⊤) ∧ M₁.Y (n + 1) ω = j} ∩
                {ω | M₁.Y n ω = i}) := by
            ext ω; simp
          rw [hU, measure_iUnion]
          · congr 1; funext i
            split_ifs with hi
            · subst hi
              rw [← measure_empty (μ := M₁.P z)]
              congr 1
              ext ω
              simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
              rintro ⟨⟨h1, _⟩, h3⟩
              exact (h1 n (Nat.lt_succ_self n)).1 h3
            · have e : {ω | (∀ k < n + 1, M₁.Y k ω ≠ μ ∧ M₁.W k ω < ⊤) ∧ M₁.Y (n + 1) ω = j} ∩
                  {ω | M₁.Y n ω = i} = {ω | (∀ k < n, M₁.Y k ω ≠ μ ∧ M₁.W k ω < ⊤) ∧ M₁.Y n ω = i} ∩
                  {ω | M₁.Y (n + 1) ω = j ∧ M₁.W n ω ∈ Set.Iio ⊤} := by
                ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Iio]
                constructor
                · rintro ⟨⟨h1, h2⟩, h3⟩
                  exact ⟨⟨fun k hk => h1 k (Nat.lt_succ_of_lt hk), h3⟩, h2, (h1 n (Nat.lt_succ_self n)).2⟩
                · rintro ⟨⟨h1, h3⟩, h2, h4⟩
                  refine ⟨⟨fun k hk => ?_, h2⟩, h3⟩
                  rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
                  · exact h1 k hk
                  · exact ⟨by rw [h3]; exact hi, h4⟩
              rw [e, M₁.conditional z n _ (hc n i) j _ measurableSet_Iio]
              rw [setLIntegral_congr_fun (hm n i) (g := fun _ => M₁.S.finiteMass i j) ?_, setLIntegral_const]
              intro ω hω
              simp only [SMKernel.finiteMass]; rw [hω.2]
          · intro a b hab
            rw [Function.onFun, Set.disjoint_left]
            rintro ω ⟨_, h1⟩ ⟨_, h2⟩
            exact hab (h1.symm.trans h2)
          · exact fun i => (hm (n + 1) j).inter (M₁.measurable_Y n (measurableSet_singleton i))
        · have e : {ω | M₁.firstEntry μ ω < ⊤} =
              ⋃ n, {ω | (∀ k < n, M₁.Y k ω ≠ μ ∧ M₁.W k ω < ⊤) ∧ M₁.Y n ω = μ} := by
            ext ω
            simp only [SMProcess.firstEntry, SMProcess.epoch, Set.mem_ofPred_eq, Set.mem_iUnion, iInf_lt_iff]
            constructor
            · rintro ⟨n, hn⟩
              split_ifs at hn with hY
              · have hex : ∃ m, M₁.Y m ω = μ := ⟨n, hY⟩
                refine ⟨Nat.find hex, fun k hk => ⟨Nat.find_min hex hk, ?_⟩, Nat.find_spec hex⟩
                have hle : Nat.find hex ≤ n := Nat.find_min' hex hY
                exact ENNReal.sum_lt_top.mp hn k (Finset.mem_range.mpr (by omega))
              · exact absurd hn (lt_irrefl _)
            · rintro ⟨n, h1, h2⟩
              refine ⟨n, ?_⟩
              rw [if_pos h2]
              exact ENNReal.sum_lt_top.mpr fun k hk => (h1 k (Finset.mem_range.mp hk)).2
          rw [SMProcess.Q, e, measure_iUnion ?_ (fun n => hm n μ)]
          intro a b hab
          rw [Function.onFun, Set.disjoint_left]
          rintro ω ⟨h1, h2⟩ ⟨h3, h4⟩
          rcases lt_or_gt_of_ne hab with h | h
          · exact (h3 a h).1 h2
          · exact (h1 b h).1 h4
      have aux2 :
          (∀ i, M₂.P z {ω | (∀ k < 0, M₂.Y k ω ≠ μ ∧ M₂.W k ω < ⊤) ∧ M₂.Y 0 ω = i} = if i = z then 1 else 0) ∧
          (∀ n j, M₂.P z {ω | (∀ k < n + 1, M₂.Y k ω ≠ μ ∧ M₂.W k ω < ⊤) ∧ M₂.Y (n + 1) ω = j} =
            ∑' i, if i = μ then 0 else M₂.S.finiteMass i j *
              M₂.P z {ω | (∀ k < n, M₂.Y k ω ≠ μ ∧ M₂.W k ω < ⊤) ∧ M₂.Y n ω = i}) ∧
          (M₂.Q z μ = ∑' n, M₂.P z {ω | (∀ k < n, M₂.Y k ω ≠ μ ∧ M₂.W k ω < ⊤) ∧ M₂.Y n ω = μ}) := by
        have hsm : ∀ n, Measurable (smHistory M₂.Y M₂.W n) := fun n => by
          unfold smHistory
          exact (measurable_pi_iff.mpr fun k => M₂.measurable_Y _).prodMk
            (measurable_pi_iff.mpr fun k => M₂.measurable_W _)
        have hc : ∀ n i, @MeasurableSet Ω₂ (MeasurableSpace.comap (smHistory M₂.Y M₂.W n) inferInstance)
            {ω | (∀ k < n, M₂.Y k ω ≠ μ ∧ M₂.W k ω < ⊤) ∧ M₂.Y n ω = i} := by
          intro n i
          refine MeasurableSpace.measurableSet_comap.mpr
            ⟨{x | (∀ k : Fin n, x.1 k.castSucc ≠ μ ∧ x.2 k < ⊤) ∧ x.1 (Fin.last n) = i}, ?_, ?_⟩
          · have e : {x : (Fin (n + 1) → ℕ) × (Fin n → ENNReal) |
                (∀ k : Fin n, x.1 k.castSucc ≠ μ ∧ x.2 k < ⊤) ∧ x.1 (Fin.last n) = i} =
                (⋂ k : Fin n, ((fun x : (Fin (n + 1) → ℕ) × (Fin n → ENNReal) => x.1 k.castSucc) ⁻¹' {μ}ᶜ ∩
                  (fun x : (Fin (n + 1) → ℕ) × (Fin n → ENNReal) => x.2 k) ⁻¹' Set.Iio ⊤)) ∩
                  (fun x : (Fin (n + 1) → ℕ) × (Fin n → ENNReal) => x.1 (Fin.last n)) ⁻¹' {i} := by
              ext x; simp
            rw [e]
            refine MeasurableSet.inter (MeasurableSet.iInter fun k => MeasurableSet.inter ?_ ?_) ?_
            · exact ((measurable_pi_apply _).comp measurable_fst) (measurableSet_singleton μ).compl
            · exact ((measurable_pi_apply _).comp measurable_snd) measurableSet_Iio
            · exact ((measurable_pi_apply _).comp measurable_fst) (measurableSet_singleton i)
          · ext ω
            simp only [smHistory, Set.mem_preimage, Set.mem_ofPred_eq, Fin.val_castSucc, Fin.val_last]
            constructor
            · rintro ⟨h1, h2⟩; exact ⟨fun k hk => h1 ⟨k, hk⟩, h2⟩
            · rintro ⟨h1, h2⟩; exact ⟨fun k => h1 k k.2, h2⟩
        have hm : ∀ n i, MeasurableSet {ω | (∀ k < n, M₂.Y k ω ≠ μ ∧ M₂.W k ω < ⊤) ∧ M₂.Y n ω = i} :=
          fun n i => (hsm n).comap_le _ (hc n i)
        have := M₂.probability z
        refine ⟨?_, ?_, ?_⟩
        · intro i
          have e : {ω | (∀ k < 0, M₂.Y k ω ≠ μ ∧ M₂.W k ω < ⊤) ∧ M₂.Y 0 ω = i} =ᵐ[M₂.P z]
              (if i = z then Set.univ else ∅ : Set Ω₂) := by
            filter_upwards [M₂.initial z] with ω hω
            by_cases hiz : i = z
            · subst hiz; simp only [if_true]
              exact propext ⟨fun _ => trivial, fun _ => ⟨fun k hk => absurd hk (Nat.not_lt_zero k), hω⟩⟩
            · simp only [hiz, if_false]
              exact propext ⟨fun h => hiz (h.2.symm.trans hω), fun h => (h : False).elim⟩
          rw [measure_congr e]
          split_ifs <;> simp
        · intro n j
          have hU : {ω | (∀ k < n + 1, M₂.Y k ω ≠ μ ∧ M₂.W k ω < ⊤) ∧ M₂.Y (n + 1) ω = j} =
              ⋃ i, ({ω | (∀ k < n + 1, M₂.Y k ω ≠ μ ∧ M₂.W k ω < ⊤) ∧ M₂.Y (n + 1) ω = j} ∩
                {ω | M₂.Y n ω = i}) := by
            ext ω; simp
          rw [hU, measure_iUnion]
          · congr 1; funext i
            split_ifs with hi
            · subst hi
              rw [← measure_empty (μ := M₂.P z)]
              congr 1
              ext ω
              simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
              rintro ⟨⟨h1, _⟩, h3⟩
              exact (h1 n (Nat.lt_succ_self n)).1 h3
            · have e : {ω | (∀ k < n + 1, M₂.Y k ω ≠ μ ∧ M₂.W k ω < ⊤) ∧ M₂.Y (n + 1) ω = j} ∩
                  {ω | M₂.Y n ω = i} = {ω | (∀ k < n, M₂.Y k ω ≠ μ ∧ M₂.W k ω < ⊤) ∧ M₂.Y n ω = i} ∩
                  {ω | M₂.Y (n + 1) ω = j ∧ M₂.W n ω ∈ Set.Iio ⊤} := by
                ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Iio]
                constructor
                · rintro ⟨⟨h1, h2⟩, h3⟩
                  exact ⟨⟨fun k hk => h1 k (Nat.lt_succ_of_lt hk), h3⟩, h2, (h1 n (Nat.lt_succ_self n)).2⟩
                · rintro ⟨⟨h1, h3⟩, h2, h4⟩
                  refine ⟨⟨fun k hk => ?_, h2⟩, h3⟩
                  rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
                  · exact h1 k hk
                  · exact ⟨by rw [h3]; exact hi, h4⟩
              rw [e, M₂.conditional z n _ (hc n i) j _ measurableSet_Iio]
              rw [setLIntegral_congr_fun (hm n i) (g := fun _ => M₂.S.finiteMass i j) ?_, setLIntegral_const]
              intro ω hω
              simp only [SMKernel.finiteMass]; rw [hω.2]
          · intro a b hab
            rw [Function.onFun, Set.disjoint_left]
            rintro ω ⟨_, h1⟩ ⟨_, h2⟩
            exact hab (h1.symm.trans h2)
          · exact fun i => (hm (n + 1) j).inter (M₂.measurable_Y n (measurableSet_singleton i))
        · have e : {ω | M₂.firstEntry μ ω < ⊤} =
              ⋃ n, {ω | (∀ k < n, M₂.Y k ω ≠ μ ∧ M₂.W k ω < ⊤) ∧ M₂.Y n ω = μ} := by
            ext ω
            simp only [SMProcess.firstEntry, SMProcess.epoch, Set.mem_ofPred_eq, Set.mem_iUnion, iInf_lt_iff]
            constructor
            · rintro ⟨n, hn⟩
              split_ifs at hn with hY
              · have hex : ∃ m, M₂.Y m ω = μ := ⟨n, hY⟩
                refine ⟨Nat.find hex, fun k hk => ⟨Nat.find_min hex hk, ?_⟩, Nat.find_spec hex⟩
                have hle : Nat.find hex ≤ n := Nat.find_min' hex hY
                exact ENNReal.sum_lt_top.mp hn k (Finset.mem_range.mpr (by omega))
              · exact absurd hn (lt_irrefl _)
            · rintro ⟨n, h1, h2⟩
              refine ⟨n, ?_⟩
              rw [if_pos h2]
              exact ENNReal.sum_lt_top.mpr fun k hk => (h1 k (Finset.mem_range.mp hk)).2
          rw [SMProcess.Q, e, measure_iUnion ?_ (fun n => hm n μ)]
          intro a b hab
          rw [Function.onFun, Set.disjoint_left]
          rintro ω ⟨h1, h2⟩ ⟨h3, h4⟩
          rcases lt_or_gt_of_ne hab with h | h
          · exact (h3 a h).1 h2
          · exact (h1 b h).1 h4
      obtain ⟨A1, B1, C1⟩ := aux1
      obtain ⟨A2, B2, C2⟩ := aux2
      have hfm : M₁.S.finiteMass = M₂.S.finiteMass := funext fun i => funext fun j => h i j
      have key : ∀ n i, M₁.P z {ω | (∀ k < n, M₁.Y k ω ≠ μ ∧ M₁.W k ω < ⊤) ∧ M₁.Y n ω = i} =
          M₂.P z {ω | (∀ k < n, M₂.Y k ω ≠ μ ∧ M₂.W k ω < ⊤) ∧ M₂.Y n ω = i} := by
        intro n
        induction n with
        | zero => intro i; rw [A1, A2]
        | succ n ih =>
          intro j
          rw [B1, B2, hfm]
          simp_rw [ih]
      rw [C1, C2]
      simp_rw [key]
