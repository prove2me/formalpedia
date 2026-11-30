-- Prove2me | solution 1 for Gomory69.Asymptotic.Supplement.theorem_5
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:25:32.165901+00:00
-- url     : https://prove2.me/submissions/abe68f54-36fe-49be-8f52-3269cf6f108e

import Mathlib
import Definitions.hex_74.hex_bb.Def_Gomory69_Asymptotic_IntegerProgram

open Gomory69
open Gomory69.Asymptotic

/-- One selector on quotient classes, hence periodic on the whole integer lattice. -/
theorem solution {m n : ℕ}
    (B : Matrix (Fin m) (Fin m) ℤ) (N : Matrix (Fin m) (Fin n) ℤ)
    (c : Fin m ⊕ Fin n → ℝ) (hB : B.det ≠ 0)
    (hunit : ContainsUnitMatrix B N) (hcost : ∀ i, 0 ≤ relativePrice B N c i) :
    ∃ (xN : FactorGroup B → Fin n → ℕ)
      (tstar : FactorGroup B → ↥(groupColumnSet B N) → ℝ),
      (∀ b : Fin m → ℤ,
        IsMinimizingVertex B N b c (tstar (toGroup B b)) ∧
        IsCorrespondingVertex B N c (tstar (toGroup B b)) (xN (toGroup B b))) ∧
      (∀ (b : Fin m → ℤ) (j : Fin m),
        xN (toGroup B (b + fun i => B i j)) = xN (toGroup B b)) ∧
      (∀ b : Fin m → ℤ,
        realVec b ∈ deepCone B (lmax N * ((detAbs B : ℝ) - 1)) →
        ∃ xB : Fin m → ℤ,
          (fun k => (xB k : ℝ)) = basicPart B N b (xN (toGroup B b)) ∧
          IsOptimal B N b c (Sum.elim xB (fun i => (xN (toGroup B b) i : ℤ)))) := by
            open Matrix in
            · classical
              -- KEY: extreme minimizing solution with bounded size
              have key : ∀ g0 : FactorGroup B, ∃ t : ↥(groupColumnSet B N) → ℕ,
                  t ∈ groupSolutions (groupColumnSet B N) g0 ∧
                  toReal _ t ∈ Set.extremePoints ℝ (groupPolyhedron (groupColumnSet B N) g0) ∧
                  (∀ s ∈ groupSolutions (groupColumnSet B N) g0,
                    ∑ g, groupCost B N c g * (t g : ℝ) ≤ ∑ g, groupCost B N c g * (s g : ℝ)) ∧
                  ∑ g, t g + 1 ≤ detAbs B := by
                classical
                have aux : ∀ a b X Y c : ℝ, 0 < a → 0 < b → c ≤ X → c ≤ Y → a * X + b * Y = c → a + b = 1 →
                    X = c ∧ Y = c := by
                  intro a b X Y c ha hb hX hY h hab
                  have hc : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
                  have h1 : a * (X - c) + b * (Y - c) = 0 := by rw [mul_sub, mul_sub]; linarith
                  have p1 := mul_nonneg ha.le (sub_nonneg.2 hX)
                  have p2 := mul_nonneg hb.le (sub_nonneg.2 hY)
                  have q1 : a * (X - c) = 0 := by linarith
                  have q2 : b * (Y - c) = 0 := by linarith
                  rcases mul_eq_zero.1 q1 with h | h
                  · exact absurd h ha.ne'
                  rcases mul_eq_zero.1 q2 with h' | h'
                  · exact absurd h' hb.ne'
                  constructor <;> linarith
                have aux2 : ∀ a b X Y c : ℝ, 0 ≤ a → 0 ≤ b → c ≤ X → c ≤ Y → a + b = 1 → c ≤ a * X + b * Y := by
                  intro a b X Y c ha hb hX hY hab
                  have hc : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
                  have p1 := mul_nonneg ha (sub_nonneg.2 hX)
                  have p2 := mul_nonneg hb (sub_nonneg.2 hY)
                  rw [mul_sub] at p1 p2
                  linarith
                have hidx : (basisLattice B).index = detAbs B := by
                  have hli := Matrix.linearIndependent_cols_of_det_ne_zero hB
                  have hsp : Submodule.span ℤ (Set.range B.col) = (basisLattice B).toIntSubmodule := by
                    rw [basisLattice, ← Submodule.span_int_eq_addSubgroupClosure]
                    rfl
                  let bN : Module.Basis (Fin m) ℤ (basisLattice B).toIntSubmodule :=
                    (Module.Basis.span hli).map (LinearEquiv.ofEq _ _ hsp)
                  rw [AddSubgroup.index_eq_natAbs_det (Pi.basisFun ℤ (Fin m)) _ bN, detAbs]
                  rw [Pi.basisFun_det_apply]
                  congr 1
                  rw [← Matrix.det_transpose]
                  congr 1
                  ext i j
                  show (((Module.Basis.span hli) j : Fin m → ℤ)) i = B i j
                  rw [Module.Basis.span_apply]
                  rfl
                have hD0 : detAbs B ≠ 0 := by simp [detAbs, hB]
                have hnc : Nat.card (FactorGroup B) = detAbs B := hidx
                haveI : Finite (FactorGroup B) := Nat.finite_of_card_ne_zero (by rw [hnc]; exact hD0)
                letI := Fintype.ofFinite (FactorGroup B)
                have hcard : Fintype.card (FactorGroup B) = detAbs B := by
                  rw [Fintype.card_eq_nat_card]; exact hnc
                -- zero-sum lemma
                have zsG : ∀ (gg : ↥(groupColumnSet B N) → FactorGroup B) (t : ↥(groupColumnSet B N) → ℕ),
                    (∀ s : ↥(groupColumnSet B N) → ℕ, s ≤ t → ∑ i, s i • gg i = 0 → s = 0) →
                    ∑ i, t i + 1 ≤ Fintype.card (FactorGroup B) := by
                  intro gg
                  let sums : (↥(groupColumnSet B N) → ℕ) → Finset (FactorGroup B) := fun t =>
                    (Fintype.piFinset fun i => Finset.range (t i + 1)).image (fun s => ∑ i, s i • gg i)
                  have memP : ∀ t s : ↥(groupColumnSet B N) → ℕ, s ∈ Fintype.piFinset (fun i => Finset.range (t i + 1)) ↔ s ≤ t := by
                    intro t s
                    simp only [Fintype.mem_piFinset, Finset.mem_range, Pi.le_def]
                    exact forall_congr' fun i => Nat.lt_succ_iff
                  have key : ∀ T : ℕ, ∀ t : ↥(groupColumnSet B N) → ℕ, ∑ i, t i = T →
                      (∀ s : ↥(groupColumnSet B N) → ℕ, s ≤ t → ∑ i, s i • gg i = 0 → s = 0) → T + 1 ≤ (sums t).card := by
                    intro T
                    induction T with
                    | zero =>
                      intro t _ _
                      simp only [zero_add, Nat.one_le_iff_ne_zero, ne_eq, Finset.card_eq_zero]
                      intro h
                      have : (0 : FactorGroup B) ∈ sums t := Finset.mem_image.2 ⟨0, (memP t 0).2 (fun i => Nat.zero_le _), by simp⟩
                      rw [h] at this; simp at this
                    | succ T ih =>
                      intro t ht hz
                      obtain ⟨i0, hi0⟩ : ∃ i0, 0 < t i0 := by
                        by_contra hc
                        push_neg at hc
                        have : ∑ i, t i = 0 := Finset.sum_eq_zero fun i _ => Nat.le_zero.1 (hc i)
                        omega
                      let t' : ↥(groupColumnSet B N) → ℕ := fun i => if i = i0 then t i - 1 else t i
                      have htt : ∀ i, t i = t' i + (if i = i0 then 1 else 0) := by
                        intro i; simp only [t']; split_ifs with h
                        · subst h; omega
                        · omega
                      have hsum' : ∑ i, t' i = T := by
                        have : ∑ i, t i = ∑ i, t' i + 1 := by
                          rw [Finset.sum_congr rfl fun i _ => htt i, Finset.sum_add_distrib, Finset.sum_ite_eq']
                          simp
                        omega
                      have hle : t' ≤ t := fun i => by simp only [t']; split_ifs <;> omega
                      have hz' : ∀ s : ↥(groupColumnSet B N) → ℕ, s ≤ t' → ∑ i, s i • gg i = 0 → s = 0 :=
                        fun s hs h => hz s (le_trans hs hle) h
                      have h1 := ih t' hsum' hz'
                      have hsub : sums t' ⊂ sums t := by
                        rw [Finset.ssubset_iff_of_subset]
                        · refine ⟨∑ i, t i • gg i, Finset.mem_image.2 ⟨t, (memP t t).2 le_rfl, rfl⟩, ?_⟩
                          intro hm
                          obtain ⟨s, hs, hse⟩ := Finset.mem_image.1 hm
                          rw [memP] at hs
                          have e : ∑ i, (t i - s i) • gg i + ∑ i, s i • gg i = ∑ i, t i • gg i := by
                            rw [← Finset.sum_add_distrib]
                            refine Finset.sum_congr rfl fun i _ => ?_
                            rw [← add_nsmul]; congr 1; exact Nat.sub_add_cancel (le_trans (hs i) (hle i))
                          rw [hse] at e
                          have hr := hz (fun i => t i - s i) (fun i => Nat.sub_le _ _) (by simpa using e)
                          have := congr_fun hr i0
                          have := hs i0
                          simp only [t', if_pos rfl] at this
                          simp at *
                          omega
                        · intro x hx
                          obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hx
                          exact Finset.mem_image.2 ⟨s, (memP t s).2 (le_trans ((memP t' s).1 hs) hle), rfl⟩
                      have := Finset.card_lt_card hsub
                      omega
                  intro t ht
                  exact le_trans (key _ t rfl ht) (Finset.card_le_univ _)
                have zs : ∀ t : ↥(groupColumnSet B N) → ℕ,
                  (∀ s : ↥(groupColumnSet B N) → ℕ, s ≤ t → ∑ i, s i • (i : FactorGroup B) = 0 → s = 0) →
                  ∑ i, t i + 1 ≤ detAbs B := by
                  rw [← hcard]
                  exact zsG _
                -- nonemptiness
                have hne : ∀ g0 : FactorGroup B, ∃ t, t ∈ groupSolutions (groupColumnSet B N) g0 := by
                  have hcl : AddSubgroup.closure ((groupColumnSet B N : Finset (FactorGroup B)) : Set (FactorGroup B)) = ⊤ := by
                    rw [eq_top_iff]
                    rintro g0 -
                    obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective g0
                    have hv : v = ∑ k, v k • (Pi.single k 1 : Fin m → ℤ) := by
                      ext i; simp [Finset.sum_apply, Pi.single_apply]
                    have : (QuotientAddGroup.mk v : FactorGroup B) = toGroup B v := rfl
                    rw [this, hv, map_sum]
                    refine AddSubgroup.sum_mem _ fun k _ => ?_
                    rw [map_zsmul]
                    refine AddSubgroup.zsmul_mem _ ?_ _
                    obtain ⟨j, hj⟩ := hunit k
                    have he : (Pi.single k 1 : Fin m → ℤ) = fun i => fullMatrix B N i j := by
                      ext i; rw [hj i]; simp [Pi.single_apply]
                    rcases j with j' | i'
                    · have : toGroup B (Pi.single k 1) = 0 := by
                        refine (QuotientAddGroup.eq_zero_iff _).2 ?_
                        rw [he]
                        exact AddSubgroup.subset_closure ⟨j', by ext i; simp [fullMatrix]⟩
                      rw [this]; exact AddSubgroup.zero_mem _
                    · have : toGroup B (Pi.single k 1) = groupColumn B N i' := by
                        rw [he, groupColumn]; congr 1
                      rw [this]
                      by_cases h0 : groupColumn B N i' = 0
                      · rw [h0]; exact AddSubgroup.zero_mem _
                      · refine AddSubgroup.subset_closure ?_
                        simp only [groupColumnSet, Finset.coe_filter, Finset.mem_image, Finset.mem_univ, true_and]
                        exact ⟨⟨i', rfl⟩, h0⟩
                  intro g0
                  have hm : g0 ∈ AddSubmonoid.closure ((groupColumnSet B N : Finset (FactorGroup B)) : Set (FactorGroup B)) := by
                    rw [← AddSubgroup.closure_toAddSubmonoid_of_finite, hcl]; trivial
                  obtain ⟨a, ha⟩ := AddSubmonoid.mem_closure_finset'.1 hm
                  exact ⟨a, ha.symm⟩
                have hgc : ∀ g, 0 ≤ groupCost B N c g := fun g => Finset.le_inf' _ _ (fun i _ => hcost i)
                have hsubS : ∀ g0 : FactorGroup B, ∀ t ∈ groupSolutions (groupColumnSet B N) g0,
                    ∀ s : ↥(groupColumnSet B N) → ℕ, s ≤ t → ∑ i, s i • (i : FactorGroup B) = 0 →
                    (fun g => t g - s g) ∈ groupSolutions (groupColumnSet B N) g0 := by
                  intro g0 t ht s hs h0
                  have e : ∑ i, (t i - s i) • (i : FactorGroup B) + ∑ i, s i • (i : FactorGroup B)
                      = ∑ i, t i • (i : FactorGroup B) := by
                    rw [← Finset.sum_add_distrib]
                    refine Finset.sum_congr rfl fun i _ => ?_
                    rw [← add_nsmul]; congr 1; exact Nat.sub_add_cancel (hs i)
                  rw [h0, add_zero] at e
                  show _ = g0
                  rw [e]; exact ht
                intro g0
                set S := groupSolutions (groupColumnSet B N) g0 with hSdef
                let cost : (↥(groupColumnSet B N) → ℕ) → ℝ := fun t => ∑ g, groupCost B N c g * (t g : ℝ)
                have hcostle : ∀ t s : ↥(groupColumnSet B N) → ℕ, s ≤ t → cost s ≤ cost t := by
                  intro t s hst
                  exact Finset.sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (by exact_mod_cast hst g) (hgc g)
                have red : ∀ T : ℕ, ∀ t ∈ S, ∑ g, t g = T → ∃ t' ∈ S, ∑ g, t' g + 1 ≤ detAbs B ∧ cost t' ≤ cost t := by
                  intro T
                  induction T using Nat.strong_induction_on with
                  | _ T ih =>
                  intro t ht hT
                  by_cases hz : ∀ s : ↥(groupColumnSet B N) → ℕ, s ≤ t → ∑ i, s i • (i : FactorGroup B) = 0 → s = 0
                  · exact ⟨t, ht, zs t hz, le_rfl⟩
                  · push_neg at hz
                    obtain ⟨s, hs, h0, hs0⟩ := hz
                    have ht' := hsubS g0 t ht s hs h0
                    obtain ⟨g1, hg1⟩ : ∃ g, s g ≠ 0 := by
                      by_contra hc; push_neg at hc; exact hs0 (funext hc)
                    have hlt : ∑ g, (t g - s g) < T := by
                      have e : ∑ g, (t g - s g) + ∑ g, s g = ∑ g, t g := by
                        rw [← Finset.sum_add_distrib]
                        exact Finset.sum_congr rfl fun g _ => Nat.sub_add_cancel (hs g)
                      have : s g1 ≤ ∑ g, s g := Finset.single_le_sum (fun g _ => Nat.zero_le _) (Finset.mem_univ g1)
                      omega
                    obtain ⟨t'', h1, h2, h3⟩ := ih _ hlt _ ht' rfl
                    exact ⟨t'', h1, h2, le_trans h3 (hcostle t _ fun g => Nat.sub_le _ _)⟩
                let Fs := (Fintype.piFinset fun _ : ↥(groupColumnSet B N) => Finset.range (detAbs B)).filter (· ∈ S)
                have memFs : ∀ t ∈ S, ∑ g, t g + 1 ≤ detAbs B → t ∈ Fs := by
                  intro t ht hb
                  simp only [Fs, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
                  refine ⟨fun g => ?_, ht⟩
                  have : t g ≤ ∑ g, t g := Finset.single_le_sum (fun g _ => Nat.zero_le _) (Finset.mem_univ g)
                  omega
                have hFne : Fs.Nonempty := by
                  obtain ⟨t, ht⟩ := hne g0
                  obtain ⟨t', h1, h2, -⟩ := red _ t ht rfl
                  exact ⟨t', memFs t' h1 h2⟩
                obtain ⟨t0, ht0F, ht0min⟩ := Fs.exists_min_image cost hFne
                have ht0S : t0 ∈ S := (Finset.mem_filter.1 ht0F).2
                have hcm : ∀ s ∈ S, cost t0 ≤ cost s := by
                  intro s hs
                  obtain ⟨s', h1, h2, h3⟩ := red _ s hs rfl
                  exact le_trans (ht0min s' (memFs s' h1 h2)) h3
                -- prime weights
                let q : ↥(groupColumnSet B N) → ℕ := fun g => Nat.nth Nat.Prime (Fintype.equivFin _ g)
                have hq : ∀ g, (q g).Prime := fun g => Nat.prime_nth_prime _
                have hqinj : Function.Injective q :=
                  (Nat.nth_injective Nat.infinite_setOfPred_prime).comp (Fin.val_injective.comp (Fintype.equivFin _).injective)
                let Nv : (↥(groupColumnSet B N) → ℕ) → ℕ := fun t => ∏ g, q g ^ t g
                have hNv0 : ∀ t, Nv t ≠ 0 := fun t =>
                  Finset.prod_ne_zero_iff.2 fun g _ => pow_ne_zero _ (hq g).ne_zero
                have fac : ∀ t g, (Nv t).factorization (q g) = t g := by
                  intro t g
                  simp only [Nv]
                  rw [Nat.factorization_prod (fun x _ => pow_ne_zero _ (hq x).ne_zero)]
                  rw [Finsupp.coe_finsetSum, Finset.sum_apply]
                  simp_rw [Nat.Prime.factorization_pow (hq _), Finsupp.single_apply, hqinj.eq_iff]
                  simp
                have hNinj : ∀ s t, Nv s = Nv t → s = t := by
                  intro s t h; funext g; rw [← fac s g, ← fac t g, h]
                have hex : ∃ k, ∃ t ∈ S, cost t = cost t0 ∧ Nv t = k := ⟨_, t0, ht0S, rfl, rfl⟩
                obtain ⟨ts, htsS, htsc, htsN⟩ := Nat.find_spec hex
                have hmin : ∀ s ∈ S, cost s = cost t0 → Nv ts ≤ Nv s := fun s hs hc =>
                  htsN ▸ Nat.find_min' hex ⟨s, hs, hc, rfl⟩
                refine ⟨ts, htsS, ?_, fun s hs => by have := hcm s hs; rw [← htsc] at this; exact this, ?_⟩
                · let costR : (↥(groupColumnSet B N) → ℝ) → ℝ := fun p => ∑ g, groupCost B N c g * p g
                  let wR : (↥(groupColumnSet B N) → ℝ) → ℝ := fun p => ∑ g, p g * Real.log (q g)
                  set tR := toReal (groupColumnSet B N) ts with htR
                  have hcl : ∀ (a b : ℝ) x y, costR (a • x + b • y) = a * costR x + b * costR y := by
                    intro a b x y
                    simp only [costR, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
                    exact Finset.sum_congr rfl fun g _ => by ring
                  have hwl : ∀ (a b : ℝ) x y, wR (a • x + b • y) = a * wR x + b * wR y := by
                    intro a b x y
                    simp only [wR, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
                    exact Finset.sum_congr rfl fun g _ => by ring
                  have hcR : ∀ t, costR (toReal _ t) = cost t := fun t => rfl
                  have hwR : ∀ t, wR (toReal _ t) = Real.log (Nv t) := by
                    intro t
                    simp only [wR, Nv, toReal, Nat.cast_prod, Nat.cast_pow]
                    rw [Real.log_prod (fun g _ => pow_ne_zero _ (by exact_mod_cast (hq g).ne_zero))]
                    exact Finset.sum_congr rfl fun g _ => by rw [Real.log_pow]
                  let C : Set (↥(groupColumnSet B N) → ℝ) := {p | cost t0 ≤ costR p ∧
                    (costR p = cost t0 → wR tR ≤ wR p ∧ (wR p = wR tR → p = tR))}
                  have hSC : toReal _ '' S ⊆ C := by
                    rintro p ⟨s, hs, rfl⟩
                    refine ⟨by rw [hcR]; exact hcm s hs, fun hc => ?_⟩
                    rw [hcR] at hc
                    by_cases hst : s = ts
                    · subst hst; exact ⟨le_rfl, fun _ => rfl⟩
                    · have h1 := hmin s hs hc
                      have h2 : Nv ts < Nv s := lt_of_le_of_ne h1 (fun h => hst (hNinj _ _ h).symm)
                      have h3 : wR tR < wR (toReal _ s) := by
                        rw [htR, hwR, hwR]
                        exact Real.log_lt_log (by exact_mod_cast Nat.pos_of_ne_zero (hNv0 _)) (by exact_mod_cast h2)
                      exact ⟨h3.le, fun h => absurd h h3.ne'⟩
                  have hconv : Convex ℝ C := by
                    intro x hx y hy a b ha hb hab
                    obtain ⟨hx1, hx2⟩ := hx
                    obtain ⟨hy1, hy2⟩ := hy
                    refine ⟨?_, fun hc => ?_⟩
                    · rw [hcl]; exact aux2 _ _ _ _ _ ha hb hx1 hy1 hab
                    · rw [hcl] at hc
                      rcases ha.eq_or_lt with rfl | ha'
                      · have hb1 : b = 1 := by linarith
                        subst hb1
                        simp only [zero_smul, zero_add, one_smul, zero_mul, one_mul] at hc ⊢
                        exact hy2 hc
                      rcases hb.eq_or_lt with rfl | hb'
                      · have ha1 : a = 1 := by linarith
                        subst ha1
                        simp only [zero_smul, add_zero, one_smul, zero_mul, one_mul] at hc ⊢
                        exact hx2 hc
                      obtain ⟨hcx, hcy⟩ := aux _ _ _ _ _ ha' hb' hx1 hy1 hc hab
                      obtain ⟨hwx, hwx2⟩ := hx2 hcx
                      obtain ⟨hwy, hwy2⟩ := hy2 hcy
                      rw [hwl]
                      refine ⟨aux2 _ _ _ _ _ ha hb hwx hwy hab, fun hw => ?_⟩
                      obtain ⟨e1, e2⟩ := aux _ _ _ _ _ ha' hb' hwx hwy hw hab
                      rw [hwx2 e1, hwy2 e2, ← add_smul, hab, one_smul]
                  have hPC : groupPolyhedron (groupColumnSet B N) g0 ⊆ C := convexHull_min hSC hconv
                  refine ⟨subset_convexHull ℝ _ ⟨ts, htsS, rfl⟩, ?_⟩
                  intro x1 h1 x2 h2 hseg
                  obtain ⟨a, b, ha, hb, hab, he⟩ := hseg
                  obtain ⟨hx1, hx2⟩ := hPC h1
                  obtain ⟨hy1, hy2⟩ := hPC h2
                  have hct : costR tR = cost t0 := by rw [htR, hcR]; exact htsc
                  have hc : a * costR x1 + b * costR x2 = cost t0 := by rw [← hcl, he, hct]
                  obtain ⟨hcx, hcy⟩ := aux _ _ _ _ _ ha hb hx1 hy1 hc hab
                  obtain ⟨hwx, hwx2⟩ := hx2 hcx
                  obtain ⟨hwy, hwy2⟩ := hy2 hcy
                  have hw : a * wR x1 + b * wR x2 = wR tR := by rw [← hwl, he]
                  exact hwx2 (aux _ _ _ _ _ ha hb hwx hwy hw hab).1
                · apply zs ts
                  intro s hs h0
                  by_contra hs0
                  have ht' := hsubS g0 ts htsS s hs h0
                  have hc : cost (fun g => ts g - s g) = cost t0 :=
                    le_antisymm (by have := hcostle ts (fun g => ts g - s g) (fun g => Nat.sub_le _ _); rw [htsc] at this; exact this) (hcm _ ht')
                  have h1 := hmin _ ht' hc
                  obtain ⟨g1, hg1⟩ : ∃ g, s g ≠ 0 := by
                    by_contra hc; push_neg at hc; exact hs0 (funext hc)
                  have hprod : Nv ts = Nv (fun g => ts g - s g) * Nv s := by
                    simp only [Nv]
                    rw [← Finset.prod_mul_distrib]
                    refine Finset.prod_congr rfl fun g _ => ?_
                    rw [← pow_add, Nat.sub_add_cancel (hs g)]
                  have h2 : 2 ≤ Nv s := by
                    have : q g1 ^ s g1 ≤ Nv s :=
                      Finset.single_le_prod' (fun g _ => Nat.one_le_pow _ _ (hq g).pos) (Finset.mem_univ g1)
                    have h3 : q g1 ≤ q g1 ^ s g1 := Nat.le_self_pow hg1 _
                    have := (hq g1).two_le
                    omega
                  have h4 : 0 < Nv (fun g => ts g - s g) := Nat.pos_of_ne_zero (hNv0 _)
                  have : Nv (fun g => ts g - s g) < Nv ts := by rw [hprod]; nlinarith
                  omega
              classical
              have tgN : ∀ v : Fin n → ℤ, toGroup B (N *ᵥ v) = ∑ i, v i • groupColumn B N i := by
                intro v
                have : N *ᵥ v = ∑ i, v i • (fun k => N k i) := by
                  ext k; simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
                rw [this, map_sum]
                exact Finset.sum_congr rfl fun i _ => map_zsmul _ _ _
              have memCols : ∀ (g : FactorGroup B) (i : Fin n), i ∈ columnsOf B N g ↔ groupColumn B N i = g := by
                intro g i; simp [columnsOf]
              have memSet : ∀ i : Fin n, groupColumn B N i ∈ groupColumnSet B N ↔ groupColumn B N i ≠ 0 := by
                intro i; simp [groupColumnSet]
              have lift : ∀ t : ↥(groupColumnSet B N) → ℕ, ∃ xN : Fin n → ℕ,
                  IsCorrespondingVertex B N c (toReal _ t) xN ∧
                  ∑ i, relativePrice B N c i * (xN i : ℝ) = ∑ g, groupCost B N c g * (t g : ℝ) ∧
                  ∑ i, xN i = ∑ g, t g ∧
                  toGroup B (N *ᵥ fun i => (xN i : ℤ)) = ∑ g, t g • (g : FactorGroup B) := by
                intro t
                have hex : ∀ g : ↥(groupColumnSet B N), ∃ i ∈ columnsOf B N g, ∀ j ∈ columnsOf B N g,
                    relativePrice B N c i ≤ relativePrice B N c j :=
                  fun g => Finset.exists_min_image _ _ (columnsOf_nonempty B N g)
                choose ig hig hmin using hex
                have hgc : ∀ g, groupColumn B N (ig g) = g := fun g => (memCols _ _).1 (hig g)
                have hinj : ∀ g h, ig g = ig h → g = h := fun g h e =>
                  Subtype.ext (by rw [← hgc g, ← hgc h, e])
                have hcostg : ∀ g, groupCost B N c g = relativePrice B N c (ig g) := fun g =>
                  le_antisymm (Finset.inf'_le _ (hig g)) (Finset.le_inf' _ _ (hmin g))
                let xN : Fin n → ℕ := fun i => ∑ g, if ig g = i then t g else 0
                have hxig : ∀ g, xN (ig g) = t g := by
                  intro g
                  show (∑ h, if ig h = ig g then t h else 0) = t g
                  rw [Finset.sum_eq_single g (fun h _ hne => if_neg (fun e => hne (hinj _ _ e))) (by simp)]
                  simp
                have hxc : ∀ i, xN i ≠ 0 → ∃ g, ig g = i := by
                  intro i hi
                  by_contra hc
                  push_neg at hc
                  exact hi (Finset.sum_eq_zero fun g _ => if_neg (hc g))
                refine ⟨xN, ⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_, ?_, ?_⟩
                · intro g
                  have : ∑ i ∈ columnsOf B N (g : FactorGroup B), xN i = t g := by
                    rw [Finset.sum_eq_single (ig g)]
                    · exact hxig g
                    · intro i hi hne
                      by_contra h0
                      obtain ⟨h, rfl⟩ := hxc i h0
                      have := (memCols _ _).1 hi
                      rw [hgc] at this
                      exact hne (by rw [Subtype.ext this])
                    · intro h; exact absurd (hig g) h
                  rw [this]; rfl
                · intro i j hij hg
                  by_contra h
                  push_neg at h
                  obtain ⟨g, rfl⟩ := hxc _ h.1
                  obtain ⟨g', rfl⟩ := hxc _ h.2
                  rw [hgc, hgc] at hg
                  exact hij (by rw [Subtype.ext hg])
                · intro i hi
                  by_contra h0
                  obtain ⟨g, rfl⟩ := hxc _ h0
                  rw [hgc] at hi
                  exact ((Finset.mem_filter.1 g.2).2) hi
                · intro i hi j hj
                  obtain ⟨g, rfl⟩ := hxc _ (Nat.pos_iff_ne_zero.1 hi)
                  rw [hgc] at hj
                  exact hmin g j ((memCols _ _).2 hj)
                · simp only [xN, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, Finset.mul_sum, mul_ite, mul_zero]
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun g _ => ?_
                  rw [Finset.sum_ite_eq]
                  simp [hcostg, mul_comm]
                · simp only [xN]
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun g _ => ?_
                  rw [Finset.sum_ite_eq]; simp
                · rw [tgN]
                  simp only [natCast_zsmul, xN, Finset.sum_smul, ite_smul, zero_smul]
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun g _ => ?_
                  rw [Finset.sum_ite_eq]; simp [hgc]
              have fiber : ∀ {M : Type} [AddCommMonoid M] (F : Fin n → M),
                  ∑ g : ↥(groupColumnSet B N), ∑ i ∈ columnsOf B N g, F i =
                    ∑ i ∈ Finset.univ.filter (fun i => groupColumn B N i ∈ groupColumnSet B N), F i := by
                intro M _ F
                rw [Finset.sum_coe_sort (groupColumnSet B N) (fun g => ∑ i ∈ columnsOf B N g, F i)]
                exact Finset.sum_fiberwise_eq_sum_filter _ _ _ _
              have lower : ∀ yN : Fin n → ℕ, ∃ s : ↥(groupColumnSet B N) → ℕ,
                  s ∈ groupSolutions (groupColumnSet B N) (toGroup B (N *ᵥ fun i => (yN i : ℤ))) ∧
                  ∑ g, groupCost B N c g * (s g : ℝ) ≤ ∑ i, relativePrice B N c i * (yN i : ℝ) := by
                intro yN
                refine ⟨fun g => ∑ i ∈ columnsOf B N g, yN i, ?_, ?_⟩
                · show ∑ g : ↥(groupColumnSet B N), (∑ i ∈ columnsOf B N g, yN i) • (g : FactorGroup B) = _
                  have : ∀ g : ↥(groupColumnSet B N), (∑ i ∈ columnsOf B N g, yN i) • (g : FactorGroup B) =
                      ∑ i ∈ columnsOf B N g, yN i • groupColumn B N i := by
                    intro g
                    rw [Finset.sum_smul]
                    exact Finset.sum_congr rfl fun i hi => by rw [(memCols _ _).1 hi]
                  rw [Finset.sum_congr rfl fun g _ => this g, fiber, tgN]
                  rw [Finset.sum_filter_of_ne]
                  · simp [natCast_zsmul]
                  · intro i _ h
                    rw [memSet]
                    intro h0; apply h; rw [h0, smul_zero]
                · have h1 : ∀ g : ↥(groupColumnSet B N), groupCost B N c g * ((∑ i ∈ columnsOf B N g, yN i : ℕ) : ℝ)
                      ≤ ∑ i ∈ columnsOf B N g, relativePrice B N c i * (yN i : ℝ) := by
                    intro g
                    rw [Nat.cast_sum, Finset.mul_sum]
                    exact Finset.sum_le_sum fun i hi =>
                      mul_le_mul_of_nonneg_right (Finset.inf'_le _ hi) (Nat.cast_nonneg _)
                  calc _ ≤ ∑ g : ↥(groupColumnSet B N), ∑ i ∈ columnsOf B N g, relativePrice B N c i * (yN i : ℝ) :=
                        Finset.sum_le_sum fun g _ => h1 g
                    _ = _ := fiber _
                    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                        (fun i _ _ => mul_nonneg (hcost i) (Nat.cast_nonneg _))
              -- OBJECTIVE identity
              have colsum : ∀ z : Fin m → ℤ, B *ᵥ z = ∑ j, z j • (fun i => B i j) := by
                intro z; ext k; simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
              have latt : ∀ v : Fin m → ℤ, toGroup B v = 0 → ∃ z : Fin m → ℤ, B *ᵥ z = v := by
                intro v hv
                have hv' : v ∈ basisLattice B := (QuotientAddGroup.eq_zero_iff v).1 hv
                obtain ⟨a, ha⟩ := (AddSubgroup.mem_closure_range_iff_of_fintype).1 hv'
                exact ⟨a, by rw [colsum, ha]⟩
              have latt2 : ∀ z : Fin m → ℤ, toGroup B (B *ᵥ z) = 0 := by
                intro z
                refine (QuotientAddGroup.eq_zero_iff _).2 ?_
                rw [colsum]
                exact (AddSubgroup.mem_closure_range_iff_of_fintype).2 ⟨z, rfl⟩
              have hdet : IsUnit (realMatrix B).det := by
                have : (realMatrix B).det = ((B.det : ℤ) : ℝ) := by
                  rw [realMatrix]
                  exact (RingHom.map_det (Int.castRingHom ℝ) B).symm
                rw [this]; exact isUnit_iff_ne_zero.2 (by exact_mod_cast hB)
              have inv : ∀ z : Fin m → ℤ, (realMatrix B)⁻¹ *ᵥ (fun k => ((B *ᵥ z) k : ℝ)) = fun k => (z k : ℝ) := by
                intro z
                have : (fun k => ((B *ᵥ z) k : ℝ)) = realMatrix B *ᵥ (fun k => (z k : ℝ)) := by
                  ext k; simp [Matrix.mulVec, dotProduct, realMatrix]
                rw [this, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
              have split : ∀ x : Fin m ⊕ Fin n → ℤ, fullMatrix B N *ᵥ x =
                  B *ᵥ (fun k => x (Sum.inl k)) + N *ᵥ (fun i => x (Sum.inr i)) := by
                intro x; ext k; simp [fullMatrix, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
              have obj : ∀ (b : Fin m → ℤ) (x : Fin m ⊕ Fin n → ℤ), fullMatrix B N *ᵥ x = b →
                  objective c x = ∑ k, c (Sum.inl k) * ((realMatrix B)⁻¹ *ᵥ realVec b) k
                    - ∑ i, relativePrice B N c i * (x (Sum.inr i) : ℝ) := by
                intro b x hx
                set xB : Fin m → ℝ := fun k => (x (Sum.inl k) : ℝ)
                set xN : Fin n → ℝ := fun i => (x (Sum.inr i) : ℝ)
                set Nr : Matrix (Fin m) (Fin n) ℝ := N.map (fun z : ℤ => (z : ℝ))
                have h1 : realMatrix B *ᵥ xB + Nr *ᵥ xN = realVec b := by
                  rw [← hx, split]; ext k; simp [Matrix.mulVec, dotProduct, realMatrix, Nr, xB, xN, realVec]
                have h2 : xB = (realMatrix B)⁻¹ *ᵥ realVec b - ((realMatrix B)⁻¹ * Nr) *ᵥ xN := by
                  rw [← h1, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet,
                    Matrix.one_mulVec, ← Matrix.mulVec_mulVec]; abel
                have h3 : objective c x = ∑ k, c (Sum.inl k) * xB k + ∑ i, c (Sum.inr i) * xN i := by
                  simp [objective, Fintype.sum_sum_type, xB, xN]
                rw [h3, h2]
                simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, relativePrice, add_mul,
                  neg_mul, Finset.sum_add_distrib, Finset.sum_neg_distrib]
                have h4 : ∑ k, c (Sum.inl k) * (((realMatrix B)⁻¹ * Nr) *ᵥ xN) k =
                    ∑ i, (∑ k, c (Sum.inl k) * ((realMatrix B)⁻¹ * Nr) k i) * xN i := by
                  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
                  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
                  ring
                rw [h4]; simp only [Nr, xN]; ring
              -- CONE lemma
              have cone : ∀ (d : ℝ) (y w : Fin m → ℝ), y ∈ deepCone B d → euclNorm w ≤ d →
                  y - w ∈ basisCone B := by
                intro d y w hy hw
                by_contra hyw
                obtain ⟨hyK, hfr⟩ := hy
                set K := basisCone B with hKdef
                have hKc : IsClosed K := by
                  have : K = ⋂ k, {v : Fin m → ℝ | 0 ≤ ((realMatrix B)⁻¹ *ᵥ v) k} := by
                    ext v; simp [hKdef, basisCone]
                  rw [this]
                  refine isClosed_iInter fun k => isClosed_le continuous_const ?_
                  exact (continuous_apply k).comp
                    (Matrix.mulVecLin (realMatrix B)⁻¹).continuous_of_finiteDimensional
                by_cases he : euclNorm w = 0
                · have hw0 : w = 0 := by
                    rw [euclNorm, Real.sqrt_eq_zero (Finset.sum_nonneg fun k _ => sq_nonneg _)] at he
                    ext k
                    have := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (w k))).1 he k
                      (Finset.mem_univ _)
                    simpa using this
                  exact hyw (by simpa [hw0] using hyK)
                have hepos : 0 < euclNorm w := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm he)
                by_cases hfz : ∃ z ∈ segment ℝ y (y - w), z ∈ frontier K
                · obtain ⟨z, hz, hzf⟩ := hfz
                  rw [segment_eq_image'] at hz
                  obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := hz
                  have h1 := hfr _ hzf
                  have hzK := hKc.frontier_subset hzf
                  have hsimp : y - (y + s • (y - w - y)) = s • w := by
                    ext k; simp
                  rw [hsimp] at h1
                  have hn : euclNorm (s • w) = s * euclNorm w := by
                    rw [euclNorm, euclNorm]
                    have : ∑ k, (s • w) k ^ 2 = s ^ 2 * ∑ k, w k ^ 2 := by
                      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
                      simp; ring
                    rw [this, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hs0]
                  rw [hn] at h1
                  have hs1' : s < 1 := by
                    rcases lt_or_eq_of_le hs1 with h | h
                    · exact h
                    · exfalso; apply hyw
                      have : y + s • (y - w - y) = y - w := by rw [h]; ext k; simp [sub_eq_add_neg]
                      rw [← this]; exact hzK
                  nlinarith
                · push_neg at hfz
                  have hcov : segment ℝ y (y - w) ⊆ interior K ∪ (closure K)ᶜ := by
                    intro z hz
                    by_cases hzc : z ∈ closure K
                    · left
                      by_contra hi
                      exact hfz z hz ⟨hzc, hi⟩
                    · right; exact hzc
                  have hpre := (convex_segment y (y - w)).isPreconnected
                  obtain ⟨z, -, hzi, hzc⟩ := hpre (interior K) (closure K)ᶜ isOpen_interior
                    isClosed_closure.isOpen_compl hcov
                    ⟨y, left_mem_segment ℝ _ _, by
                      by_contra hi
                      exact hfz y (left_mem_segment ℝ _ _) ⟨subset_closure hyK, hi⟩⟩
                    ⟨y - w, right_mem_segment ℝ _ _, by rw [hKc.closure_eq]; exact hyw⟩
                  exact hzc (interior_subset_closure hzi)
              -- NORM bound
              have nbound : ∀ xN : Fin n → ℕ, euclNorm (fun k => ∑ i, (N k i : ℝ) * (xN i : ℝ)) ≤
                  lmax N * (∑ i, xN i : ℕ) := by
                have hE : ∀ v : Fin m → ℝ, euclNorm v = ‖(EuclideanSpace.equiv (Fin m) ℝ).symm v‖ := by
                  intro v
                  rw [EuclideanSpace.norm_eq, euclNorm]
                  simp [Real.norm_eq_abs, sq_abs]
                intro xN
                have hv : (fun k => ∑ i, (N k i : ℝ) * (xN i : ℝ)) =
                    ∑ i, (xN i : ℝ) • (fun k => (N k i : ℝ)) := by
                  ext k; simp [Finset.sum_apply, mul_comm]
                rw [hE, hv, map_sum]
                refine le_trans (norm_sum_le _ _) ?_
                push_cast
                rw [Finset.mul_sum]
                refine Finset.sum_le_sum fun i _ => ?_
                rw [map_smul, norm_smul, ← hE, Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_comm]
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                exact le_ciSup (f := fun i => euclNorm (fun k => (N k i : ℝ))) (Set.finite_range _).bddAbove i
              choose tsel htS htE htmin htb using key
              choose xsel hxV hxc hxs hxg using fun g0 => lift (tsel g0)
              refine ⟨xsel, fun g0 => toReal _ (tsel g0), ?_, ?_, ?_⟩
              · intro b
                exact ⟨⟨htE _, fun s hs => by simpa [toReal] using htmin _ s hs⟩, hxV _⟩
              · intro b j
                congr 1
                have : (fun i => B i j) = B *ᵥ Pi.single j 1 := by
                  ext i; simp [Matrix.mulVec_single]
                rw [map_add, this, latt2, add_zero]
              · intro b hb
                set g0 := toGroup B b
                set x := xsel g0
                have hg : toGroup B (b - N *ᵥ fun i => (x i : ℤ)) = 0 := by
                  rw [map_sub, hxg, htS g0, sub_self]
                obtain ⟨z, hz⟩ := latt _ hg
                have hbp : (fun k => (z k : ℝ)) = basicPart B N b x := by
                  rw [basicPart, ← inv z, hz]
                  congr 1; ext k
                  simp [Matrix.mulVec, dotProduct]
                have hfeas : fullMatrix B N *ᵥ Sum.elim z (fun i => (x i : ℤ)) = b := by
                  rw [split]; simp [hz]
                refine ⟨z, hbp, ⟨⟨?_, hfeas⟩, ?_⟩⟩
                · have hl : 0 ≤ lmax N := Real.iSup_nonneg fun i => Real.sqrt_nonneg _
                  have hsx : ((∑ i, x i : ℕ) : ℝ) ≤ (detAbs B : ℝ) - 1 := by
                    have := htb g0
                    rw [← hxs g0] at this
                    have : ((∑ i, x i : ℕ) : ℝ) + 1 ≤ (detAbs B : ℝ) := by exact_mod_cast this
                    linarith
                  have hw := cone _ (realVec b) (fun k => ∑ i, (N k i : ℝ) * (x i : ℝ)) hb
                    (le_trans (nbound x) (mul_le_mul_of_nonneg_left hsx hl))
                  have hk : ∀ k, 0 ≤ (z k : ℝ) := by
                    intro k
                    have := hw k
                    rw [congr_fun hbp k, basicPart]
                    convert this using 1
                    rfl
                  rintro (k | i)
                  · simpa using (show (0:ℝ) ≤ z k from hk k)
                  · simp
                · intro y hy
                  rw [obj b _ hy.2, obj b _ hfeas]
                  have hyN : ∀ i, ((y (Sum.inr i)).toNat : ℤ) = y (Sum.inr i) := fun i => Int.toNat_of_nonneg (hy.1 _)
                  obtain ⟨s, hs, hsc⟩ := lower (fun i => (y (Sum.inr i)).toNat)
                  have hgy : toGroup B (N *ᵥ fun i => (((y (Sum.inr i)).toNat : ℕ) : ℤ)) = g0 := by
                    have h2 := hy.2
                    rw [split] at h2
                    have : (fun i => (((y (Sum.inr i)).toNat : ℕ) : ℤ)) = fun i => y (Sum.inr i) := funext hyN
                    rw [this]
                    show _ = toGroup B b
                    rw [← h2, map_add, latt2, zero_add]
                  rw [hgy] at hs
                  have h1 := htmin g0 s hs
                  have h3 : ∑ i, relativePrice B N c i * (((y (Sum.inr i)).toNat : ℕ) : ℝ) =
                      ∑ i, relativePrice B N c i * (y (Sum.inr i) : ℝ) := by
                    refine Finset.sum_congr rfl fun i _ => ?_
                    congr 1; exact_mod_cast hyN i
                  have h4 : ∑ i, relativePrice B N c i * ((Sum.elim z (fun i => (x i : ℤ)) (Sum.inr i) : ℤ) : ℝ) =
                      ∑ i, relativePrice B N c i * (x i : ℝ) := by simp
                  rw [h4]
                  linarith [hxc g0]
