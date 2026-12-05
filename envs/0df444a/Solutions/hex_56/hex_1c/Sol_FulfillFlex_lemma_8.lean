-- Prove2me | solution 1 for FulfillFlex.lemma_8
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-04T23:02:06.767639+00:00
-- url     : https://prove2.me/submissions/905fe16b-ead9-4d7a-9225-f0834f5d7d32

import Mathlib
import Definitions.hex_5c.hex_1a.Def_FulfillFlex_Assumption1
import Definitions.hex_40.hex_15.Def_FulfillFlex_Assumption2
import Definitions.hex_82.hex_47.Def_FulfillFlex_IsDLPOptimal

open FulfillFlex

private lemma clamp_lost_feasible {N : ℕ} {A : Set (DC N × DC N)} {c : DC N → DC N → ℝ}
    {p : DC N → ℝ} {α : DC N → unitInterval} {m r : DC N → ℝ}
    (hA1 : Assumption1 A c p) (hm : ∀ j, 0 ≤ m j)
    {f : DC N → DC N → ℝ} {l : DC N → ℝ} (hf : DLPFeasible A α m r f l) :
    let l' : DC N → ℝ := fun j => max 0 (m j - ∑ j', f j' j)
    DLPFeasible A α m r f l' ∧ (∀ j, l' j ≤ m j) ∧
      dlpObjective c p f l' ≤ dlpObjective c p f l := by
  intro l'
  have hl'_le : ∀ j, l' j ≤ l j := by
    intro j
    exact max_le (hf.lost_nonneg j) (by linarith [hf.demand j])
  have hl'_le_m : ∀ j, l' j ≤ m j := by
    intro j
    have hsum : 0 ≤ ∑ j', f j' j := Finset.sum_nonneg fun j' _ => hf.flow_nonneg j' j
    exact max_le (hm j) (by linarith)
  have hfeas : DLPFeasible A α m r f l' :=
    { demand := fun j => by
        have : m j - ∑ j', f j' j ≤ l' j := le_max_right _ _
        linarith
      spillover := hf.spillover
      capacity := hf.capacity
      link := hf.link
      flow_nonneg := hf.flow_nonneg
      lost_nonneg := fun j => le_max_left _ _ }
  have hobj : dlpObjective c p f l' ≤ dlpObjective c p f l := by
    unfold dlpObjective
    apply Finset.sum_le_sum
    intro j _
    have hp : 0 ≤ p j := le_trans (le_of_lt (hA1.local_pos j)) (hA1.local_le_lost j)
    have hmul : p j * l' j ≤ p j * l j := mul_le_mul_of_nonneg_left (hl'_le j) hp
    linarith
  exact ⟨hfeas, hl'_le_m, hobj⟩

private lemma diag_le_demand_of_optimal {N : ℕ} {A : Set (DC N × DC N)} {c : DC N → DC N → ℝ}
    {p : DC N → ℝ} {α : DC N → unitInterval} {m r : DC N → ℝ}
    (hA1 : Assumption1 A c p) (hm : ∀ j, 0 ≤ m j)
    {f : DC N → DC N → ℝ} {l : DC N → ℝ} (hopt : IsDLPOptimal A c p α m r f l) :
    ∀ j, f j j ≤ m j := by
  intro j₀
  by_contra hlt
  push Not at hlt
  let f' : DC N → DC N → ℝ := fun u v => if u = j₀ ∧ v = j₀ then m j₀ else f u v
  have hzero_spill : ∑ j' ∈ Finset.univ.erase j₀, f j' j₀ = 0 := by
    have hnn : 0 ≤ ∑ j' ∈ Finset.univ.erase j₀, f j' j₀ :=
      Finset.sum_nonneg fun j' _ => hopt.1.flow_nonneg j' j₀
    have hsp := hopt.1.spillover j₀
    have hα : 0 ≤ 1 - (α j₀ : ℝ) := sub_nonneg.mpr (α j₀).2.2
    have hneg : (1 - (α j₀ : ℝ)) * (m j₀ - f j₀ j₀) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hα (by linarith)
    linarith
  have hfeas' : DLPFeasible A α m r f' l :=
    { demand := fun j => by
        by_cases hj : j = j₀
        · subst hj
          have hnn : 0 ≤ ∑ u ∈ Finset.univ.erase j, f' u j :=
            Finset.sum_nonneg fun u hu => by
              have hu' : u ≠ j := Finset.ne_of_mem_erase hu
              simp [f', hu', hopt.1.flow_nonneg u j]
          have hsplit : ∑ u, f' u j = f' j j + ∑ u ∈ Finset.univ.erase j, f' u j :=
            (Finset.add_sum_erase _ _ (Finset.mem_univ j)).symm
          have hdiag' : f' j j = m j := by simp [f']
          linarith [hopt.1.lost_nonneg j]
        · have heq : ∑ u, f' u j = ∑ u, f u j :=
            Finset.sum_congr rfl fun u _ => by simp [f', hj]
          rw [heq]; exact hopt.1.demand j
      spillover := fun j => by
        by_cases hj : j = j₀
        · subst hj
          have hsp' : ∑ u ∈ Finset.univ.erase j, f' u j = ∑ u ∈ Finset.univ.erase j, f u j :=
            Finset.sum_congr rfl fun u hu => by
              have hu' : u ≠ j := Finset.ne_of_mem_erase hu
              simp [f', hu']
          have hdiag' : f' j j = m j := by simp [f']
          rw [hsp', hzero_spill, hdiag', sub_self, mul_zero]
        · have hsp' : ∑ u ∈ Finset.univ.erase j, f' u j = ∑ u ∈ Finset.univ.erase j, f u j :=
            Finset.sum_congr rfl fun u _ => by simp [f', hj]
          have hdiag' : f' j j = f j j := by simp [f', hj]
          rw [hsp', hdiag']; exact hopt.1.spillover j
      capacity := fun j => by
        have hle : ∑ v, f' j v ≤ ∑ v, f j v := by
          apply Finset.sum_le_sum
          intro v _
          by_cases h : j = j₀ ∧ v = j₀
          · rcases h with ⟨rfl, rfl⟩; simp [f', le_of_lt hlt]
          · simp [f', h]
        exact le_trans hle (hopt.1.capacity j)
      link := fun u v huv => by
        by_cases h : u = j₀ ∧ v = j₀
        · rcases h with ⟨hu, hv⟩
          have huv' : (j₀, j₀) ∉ A := by simpa [hu, hv] using huv
          have hf0 : f j₀ j₀ = 0 := hopt.1.link j₀ j₀ huv'
          linarith [hm j₀]
        · simp [f', h, hopt.1.link u v huv]
      flow_nonneg := fun u v => by
        by_cases h : u = j₀ ∧ v = j₀
        · simp [f', h, hm j₀]
        · simp [f', h, hopt.1.flow_nonneg u v]
      lost_nonneg := hopt.1.lost_nonneg }
  have hobj_lt : dlpObjective c p f' l < dlpObjective c p f l := by
    have hdiff : dlpObjective c p f' l - dlpObjective c p f l = c j₀ j₀ * (m j₀ - f j₀ j₀) := by
      unfold dlpObjective
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ j,
          (p j * l j + ∑ v, c j v * f' j v) - (p j * l j + ∑ v, c j v * f j v) =
          if j = j₀ then c j₀ j₀ * (m j₀ - f j₀ j₀) else 0 := by
        intro j
        have hsub : (p j * l j + ∑ v, c j v * f' j v) - (p j * l j + ∑ v, c j v * f j v) =
            ∑ v, c j v * (f' j v - f j v) := by
          have : ∑ v, c j v * f' j v - ∑ v, c j v * f j v = ∑ v, c j v * (f' j v - f j v) := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun v _ => by ring
          linarith
        rw [hsub]
        by_cases hj : j = j₀
        · subst hj
          rw [if_pos rfl]
          have : ∑ v, c j v * (f' j v - f j v) =
              ∑ v, if v = j then c j j * (m j - f j j) else 0 := by
            apply Finset.sum_congr rfl
            intro v _
            by_cases hv : v = j
            · subst hv; simp [f']
            · simp [f', hv]
          rw [this, Finset.sum_ite_eq' Finset.univ j]
          simp
        · rw [if_neg hj]
          exact Finset.sum_eq_zero fun v _ => by simp [f', hj]
      simp_rw [hterm]
      rw [Finset.sum_ite_eq' Finset.univ j₀]
      simp
    have hneg : c j₀ j₀ * (m j₀ - f j₀ j₀) < 0 :=
      mul_neg_of_pos_of_neg (hA1.local_pos j₀) (by linarith)
    linarith
  linarith [hopt.2 f' l hfeas']

theorem solution {N : ℕ} (A : Set (DC N × DC N)) (c : DC N → DC N → ℝ) (p : DC N → ℝ)
    (α : DC N → unitInterval) (m r : DC N → ℝ) (hdiag : ∀ j, (j, j) ∈ A)
    (hA1 : Assumption1 A c p) (hA2 : Assumption2 A c) (hm : ∀ j, 0 ≤ m j) (hr : ∀ j, 0 ≤ r j) :
    ∃ f l, IsDLPOptimal A c p α m r f l ∧ ∀ j j', j' ≠ j → 0 < f j j' → f j j = m j := by
  let X := (DC N → DC N → ℝ) × (DC N → ℝ)
  let K : Set X := {x | DLPFeasible A α m r x.1 x.2 ∧ ∀ j, x.2 j ≤ m j}
  let Box : Set X :=
    (Set.univ.pi fun j => Set.univ.pi fun _ => Set.Icc 0 (r j)) ×ˢ
    (Set.univ.pi fun j => Set.Icc 0 (m j))
  have hBox_compact : IsCompact Box :=
    (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc).prod
      (isCompact_univ_pi fun _ => isCompact_Icc)
  have hK_sub : K ⊆ Box := by
    rintro ⟨f, l⟩ ⟨hf, hl⟩
    refine ⟨?_, ?_⟩
    · intro j _ j' _
      refine ⟨hf.flow_nonneg j j', ?_⟩
      have h1 : f j j' ≤ ∑ v, f j v :=
        Finset.single_le_sum (fun v _ => hf.flow_nonneg j v) (Finset.mem_univ j')
      exact le_trans h1 (hf.capacity j)
    · intro j _
      exact ⟨hf.lost_nonneg j, hl j⟩
  have hcont_f : ∀ u v, Continuous fun x : X => x.1 u v := fun u v =>
    (continuous_apply v).comp ((continuous_apply u).comp continuous_fst)
  have hcont_l : ∀ u, Continuous fun x : X => x.2 u := fun u =>
    (continuous_apply u).comp continuous_snd
  have hK_closed : IsClosed K := by
    have h1 : IsClosed (⋂ j : DC N, {x : X | m j ≤ x.2 j + ∑ j', x.1 j' j}) :=
      isClosed_iInter fun j => isClosed_le continuous_const
        ((hcont_l j).add (continuous_finsetSum _ fun j' _ => hcont_f j' j))
    have h2 : IsClosed (⋂ j : DC N, {x : X | ∑ j' ∈ Finset.univ.erase j, x.1 j' j ≤
        (1 - (α j : ℝ)) * (m j - x.1 j j)}) :=
      isClosed_iInter fun j => isClosed_le
        (continuous_finsetSum _ fun j' _ => hcont_f j' j)
        (continuous_const.mul (continuous_const.sub (hcont_f j j)))
    have h3 : IsClosed (⋂ j : DC N, {x : X | ∑ j', x.1 j j' ≤ r j}) :=
      isClosed_iInter fun j => isClosed_le
        (continuous_finsetSum _ fun j' _ => hcont_f j j') continuous_const
    have h4 : IsClosed (⋂ j : DC N, ⋂ j' : DC N, ⋂ _ : (j, j') ∉ A, {x : X | x.1 j j' = 0}) :=
      isClosed_iInter fun j => isClosed_iInter fun j' => isClosed_iInter fun _ =>
        isClosed_eq (hcont_f j j') continuous_const
    have h5 : IsClosed (⋂ j : DC N, ⋂ j' : DC N, {x : X | 0 ≤ x.1 j j'}) :=
      isClosed_iInter fun j => isClosed_iInter fun j' =>
        isClosed_le continuous_const (hcont_f j j')
    have h6 : IsClosed (⋂ j : DC N, {x : X | 0 ≤ x.2 j}) :=
      isClosed_iInter fun j => isClosed_le continuous_const (hcont_l j)
    have h7 : IsClosed (⋂ j : DC N, {x : X | x.2 j ≤ m j}) :=
      isClosed_iInter fun j => isClosed_le (hcont_l j) continuous_const
    have hK_eq : K = (⋂ j : DC N, {x : X | m j ≤ x.2 j + ∑ j', x.1 j' j}) ∩
        ((⋂ j : DC N, {x : X | ∑ j' ∈ Finset.univ.erase j, x.1 j' j ≤ (1 - (α j : ℝ)) * (m j - x.1 j j)}) ∩
        ((⋂ j : DC N, {x : X | ∑ j', x.1 j j' ≤ r j}) ∩
        ((⋂ j : DC N, ⋂ j' : DC N, ⋂ _ : (j, j') ∉ A, {x : X | x.1 j j' = 0}) ∩
        ((⋂ j : DC N, ⋂ j' : DC N, {x : X | 0 ≤ x.1 j j'}) ∩
        ((⋂ j : DC N, {x : X | 0 ≤ x.2 j}) ∩ (⋂ j : DC N, {x : X | x.2 j ≤ m j})))))) := by
      ext ⟨f, l⟩
      simp only [K, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hf, hl⟩
        exact ⟨hf.demand, hf.spillover, hf.capacity, hf.link, hf.flow_nonneg, hf.lost_nonneg, hl⟩
      · rintro ⟨hd, hs, hc, hlk, hfn, hln, hl⟩
        exact ⟨⟨hd, hs, hc, hlk, hfn, hln⟩, hl⟩
    rw [hK_eq]
    exact h1.inter (h2.inter (h3.inter (h4.inter (h5.inter (h6.inter h7)))))
  have hK_compact : IsCompact K := hBox_compact.of_isClosed_subset hK_closed hK_sub
  have hK_nonempty : K.Nonempty := by
    refine ⟨(0, m), ?_, fun j => le_rfl⟩
    exact
      { demand := fun j => by simp
        spillover := fun j => by
          simp only [Pi.zero_apply, Finset.sum_const_zero, sub_zero]
          exact mul_nonneg (sub_nonneg.mpr (α j).2.2) (hm j)
        capacity := fun j => by simp [hr j]
        link := fun _ _ _ => rfl
        flow_nonneg := fun _ _ => le_rfl
        lost_nonneg := hm }
  have hObj_cont : Continuous fun x : X => dlpObjective c p x.1 x.2 :=
    continuous_finsetSum _ fun j _ =>
      (continuous_const.mul (hcont_l j)).add
        (continuous_finsetSum _ fun j' _ => continuous_const.mul (hcont_f j j'))
  obtain ⟨x₀, hx₀K, hx₀min⟩ := hK_compact.exists_isMinOn hK_nonempty hObj_cont.continuousOn
  let K_opt : Set X := K ∩ {x : X | dlpObjective c p x.1 x.2 ≤ dlpObjective c p x₀.1 x₀.2}
  have hKopt_closed : IsClosed K_opt :=
    hK_closed.inter (isClosed_le hObj_cont continuous_const)
  have hKopt_compact : IsCompact K_opt :=
    hK_compact.of_isClosed_subset hKopt_closed Set.inter_subset_left
  have hKopt_nonempty : K_opt.Nonempty := ⟨x₀, hx₀K, show dlpObjective c p x₀.1 x₀.2 ≤ _ from le_rfl⟩
  have hDiag_cont : Continuous fun x : X => ∑ j, x.1 j j :=
    continuous_finsetSum _ fun j _ => hcont_f j j
  obtain ⟨⟨f, l⟩, hfl_opt, hfl_max⟩ :=
    hKopt_compact.exists_isMaxOn hKopt_nonempty hDiag_cont.continuousOn
  have hOpt : IsDLPOptimal A c p α m r f l := by
    refine ⟨hfl_opt.1.1, fun f' l' hf' => ?_⟩
    let l'' : DC N → ℝ := fun j => max 0 (m j - ∑ j', f' j' j)
    obtain ⟨hf'', hl'', hobj''⟩ := clamp_lost_feasible hA1 hm hf'
    have hmem : (f', l'') ∈ K := ⟨hf'', hl''⟩
    have hle1 : dlpObjective c p f l ≤ dlpObjective c p x₀.1 x₀.2 := hfl_opt.2
    have hle2 : dlpObjective c p x₀.1 x₀.2 ≤ dlpObjective c p f' l'' := hx₀min hmem
    linarith
  refine ⟨f, l, hOpt, ?_⟩
  intro j j' hne hpos
  have hle_m : f j j ≤ m j := diag_le_demand_of_optimal hA1 hm hOpt j
  by_contra hne_m
  have hlt_m : f j j < m j := lt_of_le_of_ne hle_m hne_m
  have hlink_jj' : (j, j') ∈ A := by
    by_contra hnot
    linarith [hOpt.1.link j j' hnot]
  by_cases h_in : ∃ k : DC N, k ≠ j ∧ 0 < f k j
  · rcases h_in with ⟨k, hkj, hfkj⟩
    have hlink_kj : (k, j) ∈ A := by
      by_contra hnot
      linarith [hOpt.1.link k j hnot]
    have hlink_kj' : (k, j') ∈ A := hA2.trans k j j' hlink_kj hlink_jj'
    let ε : ℝ := min (m j - f j j) (min (f j j') (f k j))
    have hε_pos : 0 < ε := lt_min (by linarith) (lt_min hpos hfkj)
    have hε_m : ε ≤ m j - f j j := min_le_left _ _
    have hε_jj' : ε ≤ f j j' := le_trans (min_le_right _ _) (min_le_left _ _)
    have hε_kj : ε ≤ f k j := le_trans (min_le_right _ _) (min_le_right _ _)
    let f' : DC N → DC N → ℝ := fun u v =>
      f u v + (if u = j ∧ v = j then ε else 0) + (if u = k ∧ v = j' then ε else 0)
        - (if u = j ∧ v = j' then ε else 0) - (if u = k ∧ v = j then ε else 0)
    have hrow : ∀ u, ∑ v, f' u v = ∑ v, f u v := by
      intro u
      simp only [f']
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have s1 : ∑ v, (if u = j ∧ v = j then ε else 0) = if u = j then ε else 0 := by
        by_cases hu : u = j <;> simp [hu]
      have s2 : ∑ v, (if u = k ∧ v = j' then ε else 0) = if u = k then ε else 0 := by
        by_cases hu : u = k <;> simp [hu]
      have s3 : ∑ v, (if u = j ∧ v = j' then ε else 0) = if u = j then ε else 0 := by
        by_cases hu : u = j <;> simp [hu]
      have s4 : ∑ v, (if u = k ∧ v = j then ε else 0) = if u = k then ε else 0 := by
        by_cases hu : u = k <;> simp [hu]
      rw [s1, s2, s3, s4]; ring
    have hcol : ∀ v, ∑ u, f' u v = ∑ u, f u v := by
      intro v
      simp only [f']
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have s1 : ∑ u, (if u = j ∧ v = j then ε else 0) = if v = j then ε else 0 := by
        by_cases hv : v = j <;> simp [hv]
      have s2 : ∑ u, (if u = k ∧ v = j' then ε else 0) = if v = j' then ε else 0 := by
        by_cases hv : v = j' <;> simp [hv]
      have s3 : ∑ u, (if u = j ∧ v = j' then ε else 0) = if v = j' then ε else 0 := by
        by_cases hv : v = j' <;> simp [hv]
      have s4 : ∑ u, (if u = k ∧ v = j then ε else 0) = if v = j then ε else 0 := by
        by_cases hv : v = j <;> simp [hv]
      rw [s1, s2, s3, s4]; ring
    have hdiag_inc : ∀ v, 0 ≤ f' v v - f v v := by
      intro v
      have hsub : f' v v - f v v =
          (if v = j then ε else 0) + (if v = k ∧ v = j' then ε else 0) := by
        simp only [f']
        have h1 : ¬(v = j ∧ v = j') := fun ⟨h1, h2⟩ => hne (h2.symm.trans h1)
        have h2 : ¬(v = k ∧ v = j) := fun ⟨h1, h2⟩ => hkj (h1.symm.trans h2)
        simp [h1, h2]
        ring
      rw [hsub]
      positivity
    have hfeas' : DLPFeasible A α m r f' l :=
      { demand := fun v => by rw [hcol v]; exact hOpt.1.demand v
        spillover := fun v => by
          have hsp_eq : ∑ u ∈ Finset.univ.erase v, f' u v =
              (∑ u ∈ Finset.univ.erase v, f u v) - (f' v v - f v v) := by
            have h1 := Finset.add_sum_erase Finset.univ (fun u => f' u v) (Finset.mem_univ v)
            have h2 := Finset.add_sum_erase Finset.univ (fun u => f u v) (Finset.mem_univ v)
            linarith [hcol v]
          rw [hsp_eq]
          have hα0 : 0 ≤ (α v : ℝ) := (α v).2.1
          have hsp := hOpt.1.spillover v
          have hΔ := hdiag_inc v
          nlinarith
        capacity := fun u => by rw [hrow u]; exact hOpt.1.capacity u
        link := fun u v huv => by
          have h1 : ¬(u = j ∧ v = j) := fun ⟨h1, h2⟩ => huv (by rw [h1, h2]; exact hdiag j)
          have h2 : ¬(u = k ∧ v = j') := fun ⟨h1, h2⟩ => huv (by rw [h1, h2]; exact hlink_kj')
          have h3 : ¬(u = j ∧ v = j') := fun ⟨h1, h2⟩ => huv (by rw [h1, h2]; exact hlink_jj')
          have h4 : ¬(u = k ∧ v = j) := fun ⟨h1, h2⟩ => huv (by rw [h1, h2]; exact hlink_kj)
          simp [f', h1, h2, h3, h4, hOpt.1.link u v huv]
        flow_nonneg := fun u v => by
          by_cases h3 : u = j ∧ v = j'
          · rcases h3 with ⟨rfl, rfl⟩
            simp only [f', hne, hkj.symm, and_true, and_false, ↓reduceIte,
              add_zero, sub_zero, and_self]
            linarith
          · by_cases h4 : u = k ∧ v = j
            · rcases h4 with ⟨rfl, rfl⟩
              simp only [f', hkj, hne.symm, and_true, and_false, ↓reduceIte,
                add_zero, sub_zero, and_self]
              linarith
            · simp only [f', h3, h4, ↓reduceIte, sub_zero]
              have hnn := hOpt.1.flow_nonneg u v
              have hp1 : 0 ≤ if u = j ∧ v = j then ε else 0 := by positivity
              have hp2 : 0 ≤ if u = k ∧ v = j' then ε else 0 := by positivity
              linarith
        lost_nonneg := hOpt.1.lost_nonneg }
    have hobj' : dlpObjective c p f' l ≤ dlpObjective c p f l := by
      have hdiff : dlpObjective c p f' l - dlpObjective c p f l =
          ε * (c j j + c k j' - c j j' - c k j) := by
        unfold dlpObjective
        rw [← Finset.sum_sub_distrib]
        have hstep : ∀ u,
            (p u * l u + ∑ v, c u v * f' u v) - (p u * l u + ∑ v, c u v * f u v) =
            ∑ v, (c u v * (if u = j ∧ v = j then ε else 0)
              + c u v * (if u = k ∧ v = j' then ε else 0)
              - c u v * (if u = j ∧ v = j' then ε else 0)
              - c u v * (if u = k ∧ v = j then ε else 0)) := by
          intro u
          have : ∑ v, c u v * f' u v - ∑ v, c u v * f u v =
              ∑ v, c u v * (f' u v - f u v) := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun v _ => by ring
          have h2 : ∀ v, c u v * (f' u v - f u v) =
              c u v * (if u = j ∧ v = j then ε else 0)
              + c u v * (if u = k ∧ v = j' then ε else 0)
              - c u v * (if u = j ∧ v = j' then ε else 0)
              - c u v * (if u = k ∧ v = j then ε else 0) := by
            intro v; simp only [f']; ring
          simp_rw [← h2]; linarith
        simp_rw [hstep, Finset.sum_sub_distrib, Finset.sum_add_distrib]
        have eval_sum : ∀ a b : DC N,
            ∑ u, ∑ v, c u v * (if u = a ∧ v = b then ε else 0) = c a b * ε := by
          intro a b
          have : ∀ u, ∑ v, c u v * (if u = a ∧ v = b then ε else 0) =
              if u = a then c a b * ε else 0 := by
            intro u
            by_cases hu : u = a
            · subst hu
              simp [mul_ite]
            · simp [hu]
          simp_rw [this]
          simp
        rw [eval_sum j j, eval_sum k j', eval_sum j j', eval_sum k j]
        ring
      have hcost : c k j' + c j j ≤ c k j + c j j' := hA2.cost k j j' hlink_kj hlink_jj'
      nlinarith
    have hmem' : (f', l) ∈ K_opt :=
      ⟨⟨hfeas', hfl_opt.1.2⟩, show dlpObjective c p f' l ≤ _ from le_trans hobj' hfl_opt.2⟩
    have hdiag_gt : ∑ u, f u u < ∑ u, f' u u := by
      have hdiff : ∑ u, f' u u - ∑ u, f u u = ∑ u, (f' u u - f u u) := by
        rw [← Finset.sum_sub_distrib]
      have hge : f' j j - f j j ≤ ∑ u, (f' u u - f u u) :=
        Finset.single_le_sum (fun u _ => hdiag_inc u) (Finset.mem_univ j)
      have hj_eq : f' j j - f j j = ε := by
        simp [f', hne.symm, hkj.symm]
      linarith
    have hmax : ∑ u, f' u u ≤ ∑ u, f u u := hfl_max hmem'
    linarith
  · push Not at h_in
    have hzero_in : ∀ k : DC N, k ≠ j → f k j = 0 := fun k hkj =>
      le_antisymm (h_in k hkj) (hOpt.1.flow_nonneg k j)
    have hlj_ge : m j - f j j ≤ l j := by
      have hdem := hOpt.1.demand j
      have hsum : ∑ u, f u j = f j j := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
        have hz : ∑ u ∈ Finset.univ.erase j, f u j = 0 :=
          Finset.sum_eq_zero fun u hu => hzero_in u (Finset.ne_of_mem_erase hu)
        linarith
      linarith
    let ε : ℝ := min (m j - f j j) (f j j')
    have hε_pos : 0 < ε := lt_min (by linarith) hpos
    have hε_m : ε ≤ m j - f j j := min_le_left _ _
    have hε_jj' : ε ≤ f j j' := min_le_right _ _
    let f' : DC N → DC N → ℝ := fun u v =>
      f u v + (if u = j ∧ v = j then ε else 0) - (if u = j ∧ v = j' then ε else 0)
    let l' : DC N → ℝ := fun u =>
      l u - (if u = j then ε else 0) + (if u = j' then ε else 0)
    have hrow : ∀ u, ∑ v, f' u v = ∑ v, f u v := by
      intro u
      simp only [f', Finset.sum_sub_distrib, Finset.sum_add_distrib]
      by_cases hu : u = j <;> simp [hu]
    have hcol : ∀ v, ∑ u, f' u v =
        ∑ u, f u v + (if v = j then ε else 0) - (if v = j' then ε else 0) := by
      intro v
      simp only [f', Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have s1 : ∑ u, (if u = j ∧ v = j then ε else 0) = if v = j then ε else 0 := by
        by_cases hv : v = j <;> simp [hv]
      have s2 : ∑ u, (if u = j ∧ v = j' then ε else 0) = if v = j' then ε else 0 := by
        by_cases hv : v = j' <;> simp [hv]
      rw [s1, s2]
    have hfeas' : DLPFeasible A α m r f' l' :=
      { demand := fun v => by
          have : l' v + ∑ u, f' u v = l v + ∑ u, f u v := by
            simp only [l', hcol v]; ring
          rw [this]; exact hOpt.1.demand v
        spillover := fun v => by
          by_cases hvj : v = j
          · subst hvj
            have hz : ∑ u ∈ Finset.univ.erase v, f' u v = 0 := by
              apply Finset.sum_eq_zero
              intro u hu
              have huv : u ≠ v := Finset.ne_of_mem_erase hu
              simp [f', huv, hzero_in u huv]
            have hdiag' : f' v v = f v v + ε := by
              simp [f', hne.symm]
            rw [hz, hdiag']
            exact mul_nonneg (sub_nonneg.mpr (α v).2.2) (by linarith)
          · have hdiag' : f' v v = f v v := by simp [f', hvj]
            have hle : ∑ u ∈ Finset.univ.erase v, f' u v ≤ ∑ u ∈ Finset.univ.erase v, f u v := by
              apply Finset.sum_le_sum
              intro u _
              have h1 : ¬(u = j ∧ v = j) := fun ⟨_, h⟩ => hvj h
              simp only [f', h1, ↓reduceIte, add_zero]
              have hp : 0 ≤ if u = j ∧ v = j' then ε else 0 := by positivity
              linarith
            rw [hdiag']
            exact le_trans hle (hOpt.1.spillover v)
        capacity := fun u => by rw [hrow u]; exact hOpt.1.capacity u
        link := fun u v huv => by
          have h1 : ¬(u = j ∧ v = j) := fun ⟨h1, h2⟩ => huv (by rw [h1, h2]; exact hdiag j)
          have h2 : ¬(u = j ∧ v = j') := fun ⟨h1, h2⟩ => huv (by rw [h1, h2]; exact hlink_jj')
          simp [f', h1, h2, hOpt.1.link u v huv]
        flow_nonneg := fun u v => by
          by_cases h2 : u = j ∧ v = j'
          · rcases h2 with ⟨rfl, rfl⟩
            simp only [f', hne, true_and, ↓reduceIte, add_zero, and_self]
            linarith
          · simp only [f', h2, ↓reduceIte, sub_zero]
            have hp : 0 ≤ if u = j ∧ v = j then ε else 0 := by positivity
            linarith [hOpt.1.flow_nonneg u v]
        lost_nonneg := fun u => by
          by_cases huj : u = j
          · subst huj
            have h2 : u ≠ j' := hne.symm
            simp only [l', ↓reduceIte, h2, add_zero]
            linarith
          · simp only [l', huj, ↓reduceIte, sub_zero]
            have hp : 0 ≤ if u = j' then ε else 0 := by positivity
            linarith [hOpt.1.lost_nonneg u] }
    have hobj' : dlpObjective c p f' l' ≤ dlpObjective c p f l := by
      have hdiff : dlpObjective c p f' l' - dlpObjective c p f l =
          ε * ((p j' + c j j) - (p j + c j j')) := by
        unfold dlpObjective
        rw [← Finset.sum_sub_distrib]
        have hstep : ∀ u,
            (p u * l' u + ∑ v, c u v * f' u v) - (p u * l u + ∑ v, c u v * f u v) =
            (p u * (if u = j' then ε else 0) - p u * (if u = j then ε else 0)) +
            (∑ v, c u v * (if u = j ∧ v = j then ε else 0) -
             ∑ v, c u v * (if u = j ∧ v = j' then ε else 0)) := by
          intro u
          have hl_sub : p u * l' u - p u * l u =
              p u * (if u = j' then ε else 0) - p u * (if u = j then ε else 0) := by
            simp only [l']; ring
          have hf_sub : ∑ v, c u v * f' u v - ∑ v, c u v * f u v =
              ∑ v, c u v * (if u = j ∧ v = j then ε else 0) -
              ∑ v, c u v * (if u = j ∧ v = j' then ε else 0) := by
            rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun v _ => by simp only [f']; ring
          linarith
        simp_rw [hstep, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        have eval_p : ∀ a : DC N, ∑ u, p u * (if u = a then ε else 0) = p a * ε := by
          intro a; simp [mul_ite]
        have eval_f : ∀ a b : DC N,
            ∑ u, ∑ v, c u v * (if u = a ∧ v = b then ε else 0) = c a b * ε := by
          intro a b
          have : ∀ u, ∑ v, c u v * (if u = a ∧ v = b then ε else 0) =
              if u = a then c a b * ε else 0 := by
            intro u
            by_cases hu : u = a
            · subst hu; simp [mul_ite]
            · simp [hu]
          simp_rw [this]
          simp
        rw [eval_p j', eval_p j, eval_f j j, eval_f j j']
        ring
      have hexch := hA1.exchange j j' hlink_jj'
      nlinarith
    obtain ⟨hfeas'', hl'', hobj''⟩ := clamp_lost_feasible hA1 hm hfeas'
    have hmem'' : (f', fun u => max 0 (m u - ∑ v, f' v u)) ∈ K_opt :=
      ⟨⟨hfeas'', hl''⟩, show dlpObjective c p f' _ ≤ _ from le_trans hobj'' (le_trans hobj' hfl_opt.2)⟩
    have hdiag_gt : ∑ u, f u u < ∑ u, f' u u := by
      have hdiff : ∑ u, f' u u - ∑ u, f u u = ε := by
        rw [← Finset.sum_sub_distrib]
        have : ∀ u, f' u u - f u u = if u = j then ε else 0 := by
          intro u
          by_cases hu : u = j
          · subst hu; simp [f', hne.symm]
          · simp [f', hu]
        simp [this]
      linarith
    have hmax : ∑ u, f' u u ≤ ∑ u, f u u := hfl_max hmem''
    linarith
