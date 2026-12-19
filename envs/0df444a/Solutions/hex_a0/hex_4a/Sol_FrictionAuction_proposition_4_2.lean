-- Prove2me | solution 1 for FrictionAuction.proposition_4_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:23:36.132009+00:00
-- url     : https://prove2.me/submissions/ce26fc98-42d6-4d91-ba2f-b9e632a85a01

import Definitions.hex_fb.hex_2f.Def_FrictionAuction_Algorithm1
import Theorems.hex_0a.hex_fc.Thm_FrictionAuction_active_requirement_after_perturbation
import Theorems.hex_b0.hex_6c.Thm_FrictionAuction_minimal_demand_base
import Theorems.hex_ed.hex_52.Thm_FrictionAuction_requirement_rank_complement
open FrictionAuction Finset Filter Topology
private lemma affineRight (q : ℝ → ℝ) (hp : IsPiecewiseLinear q) (p : ℝ) (hn : 0 ≤ p) :
    ∃ t > p, ∀ y ∈ Set.Ico p t, q y = q p + rderiv q p * (y-p) := by
  classical
  obtain ⟨K,b,a,c,b0,hm,H⟩ := hp
  let F := univ.filter (fun k => b k ≤ p)
  have hF : F.Nonempty := ⟨0,mem_filter.mpr ⟨mem_univ _,b0 ▸ hn⟩⟩
  let k := F.max' hF
  have hk : b k ≤ p := (mem_filter.mp (F.max'_mem hF)).2
  obtain ⟨t,ht,Ht⟩ : ∃ t > p, ∀ y ∈ Set.Ico p t, q y = a k * y + c k := by
    by_cases hnext : k.val + 1 < K+1
    · let j : Fin (K+1) := ⟨k.val+1,hnext⟩
      have hlt : p < b j := by
        by_contra! hj
        have hle : j ≤ k := F.le_max' j (mem_filter.mpr ⟨mem_univ _,hj⟩)
        exact (show k < j by exact Nat.lt_succ_self _).not_ge hle
      exact ⟨b j,hlt,fun y hy => H k y (hk.trans hy.1) (fun _ => hy.2.le)⟩
    · exact ⟨p+1,by linarith,fun y hy => H k y (hk.trans hy.1) (fun h => (hnext h).elim)⟩
  have hder : HasDerivWithinAt q (a k) (Set.Ici p) p := by
    have h : HasDerivAt (fun y : ℝ => a k * y + c k) (a k) p := by
      simpa using ((hasDerivAt_id p).const_mul (a k)).add_const (c k)
    apply h.hasDerivWithinAt.congr_of_eventuallyEq_of_mem _ Set.self_mem_Ici
    filter_upwards [Ico_mem_nhdsGE ht] with y hy using Ht y hy
  refine ⟨t,ht,fun y hy => ?_⟩
  rw [Ht y hy,Ht p ⟨le_rfl,ht⟩,rderiv,hder.derivWithin (uniqueDiffWithinAt_Ici p)]
  ring

private lemma localCosts {N M : Type} [Fintype N] [Fintype M] [DecidableEq M] (mk : Market N M)
    (p d : M → ℝ) (hp : 0 ≤ p) (hd : 0 ≤ d) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ e : ℝ, 0 ≤ e → e < δ → ∀ (i : N) (j : M),
      mk.q i j ((p + e • d) j) = mk.q i j (p j) + e * (rderiv (mk.q i j) (p j) * d j) := by
  have each (i : N) (j : M) : ∀ᶠ e : ℝ in 𝓝[≥] 0,
      mk.q i j ((p + e • d) j) = mk.q i j (p j) + e * (rderiv (mk.q i j) (p j) * d j) := by
    obtain ⟨t,ht,H⟩ := affineRight _ (mk.q_pl i j) _ (hp j)
    have hcont : Continuous (fun e : ℝ => p j + e * d j) := by fun_prop
    have h : ∀ᶠ e : ℝ in 𝓝 (0 : ℝ), p j + e * d j < t :=
      hcont.continuousAt.eventually_lt continuousAt_const (by simpa using ht)
    filter_upwards [h.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with e hlt he
    change 0 ≤ e at he
    have eq := H _ ⟨le_add_of_nonneg_right (mul_nonneg he (hd j)),hlt⟩
    change mk.q i j (p j + e * d j) = _
    rw [eq]; ring
  have H := eventually_all.mpr (fun i => eventually_all.mpr (each i))
  obtain ⟨δ,hδ,h⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp H
  exact ⟨δ,hδ,fun e he heδ => h ⟨he,heδ⟩⟩
open FrictionAuction Finset
open FrictionAuction Finset
private lemma req_spec {N M : Type} [Fintype N] [Fintype M] [DecidableEq M] (mk : Market N M)
    (p : M → ℝ) (i : N) (S : Finset M) :
    (∃ x ∈ demand mk i p, req mk i S p = setSum x S) ∧
      ∀ x ∈ demand mk i p, req mk i S p ≤ setSum x S := by
  classical
  have hb (x : M → ℤ) : x ∈ boxFin mk.s ↔ x ∈ box mk.s := by simp [boxFin,FrictionAuction.box,Fintype.mem_piFinset]
  have h0 : (boxFin mk.s).Nonempty := ⟨0,(hb _).2 fun j => ⟨le_rfl,mk.s_nonneg j⟩⟩
  obtain ⟨x,hx,hm⟩ := (boxFin mk.s).exists_max_image (fun x => utility mk i x p) h0
  have hx' : x ∈ demand mk i p := ⟨(hb _).1 hx, fun y hy => hm y ((hb _).2 hy)⟩
  let F := (boxFin mk.s).filter (fun x => x ∈ demand mk i p)
  have hF (y) : y ∈ F ↔ y ∈ demand mk i p := by
    simp only [F,mem_filter,hb,and_iff_right_iff_imp]
    exact fun h => h.1
  have hn : F.Nonempty := ⟨x,(hF _).2 hx'⟩
  have he : req mk i S p = F.inf' hn (fun y => setSum y S) := dif_pos hn
  rw [he]
  obtain ⟨y,hy,hy'⟩ := F.exists_mem_eq_inf' hn (fun y => setSum y S)
  exact ⟨⟨y,(hF _).1 hy,hy'⟩,fun z hz => F.inf'_le _ ((hF _).2 hz)⟩
private lemma minBelow {N M : Type} [Fintype N] [Fintype M] [DecidableEq M] (mk : Market N M)
    (p : M → ℝ) (i : N) (x) (hx : x ∈ demand mk i p) : ∃ y ∈ minDemand mk i p, y ≤ x := by
  classical
  let F := (boxFin mk.s).filter (fun x => x ∈ demand mk i p)
  have hm z : z ∈ F ↔ z ∈ demand mk i p := by
    simp only [F,mem_filter,and_iff_right_iff_imp]
    intro h
    simpa [boxFin,Fintype.mem_piFinset,FrictionAuction.box] using h.1
  obtain ⟨y,hyx,hy⟩ := F.finite_toSet.isPWO.exists_le_minimal ((hm _).2 hx)
  exact ⟨y,⟨(hm _).1 hy.1,fun z hz h => le_antisymm h (hy.2 ((hm _).2 hz) h)⟩,hyx⟩

private lemma minSpec {N M : Type} [Fintype N] [Fintype M] [DecidableEq M] (mk : Market N M)
    (p : M → ℝ) (i : N) (S : Finset M) :
    (∃ x ∈ minDemand mk i p, rankMin mk i S p = setSum x S) ∧
      ∀ x ∈ minDemand mk i p, setSum x S ≤ rankMin mk i S p := by
  classical
  let G := (boxFin mk.s).filter (fun x => x ∈ minDemand mk i p)
  have hm z : z ∈ G ↔ z ∈ minDemand mk i p := by
    simp only [G,mem_filter,and_iff_right_iff_imp]
    intro h
    simpa [boxFin,Fintype.mem_piFinset,FrictionAuction.box] using h.1.1
  obtain ⟨x,hx,_⟩ := (req_spec mk p i S).1
  obtain ⟨y,hy,_⟩ := minBelow mk p i x hx
  have hn : G.Nonempty := ⟨y,(hm _).2 hy⟩
  have he : rankMin mk i S p = G.sup' hn (fun y => setSum y S) := dif_pos hn
  rw [he]
  obtain ⟨z,hz,hit⟩ := G.exists_mem_eq_sup' hn (fun y => setSum y S)
  exact ⟨⟨z,(hm _).1 hz,hit⟩,fun v hv => G.le_sup' _ ((hm _).2 hv)⟩
open FrictionAuction Finset

private lemma tight_union {M : Type} [Fintype M] [DecidableEq M] (R : Finset M → ℤ)
    (subm : ∀ A B, R (A ∪ B) + R (A ∩ B) ≤ R A + R B) (x : M → ℤ) (hx : x ∈ basePoly R)
    (A B : Finset M) (hA : setSum x A = R A) (hB : setSum x B = R B) :
    setSum x (A ∪ B) = R (A ∪ B) ∧ setSum x (A ∩ B) = R (A ∩ B) := by
  have h1 := hx.1.2 (A ∪ B)
  have h2 := hx.1.2 (A ∩ B)
  have h3 : setSum x (A ∪ B) + setSum x (A ∩ B) = setSum x A + setSum x B :=
    sum_union_inter
  have h4 := subm A B
  constructor <;> omega

private lemma tight_biUnion {M : Type} [Fintype M] [DecidableEq M] (R : Finset M → ℤ)
    (R0 : R ∅ = 0)
    (subm : ∀ A B, R (A ∪ B) + R (A ∩ B) ≤ R A + R B) (x : M → ℤ) (hx : x ∈ basePoly R)
    (I : Finset M) (S : M → Finset M) (hS : ∀ j ∈ I, setSum x (S j) = R (S j)) :
    setSum x (I.biUnion S) = R (I.biUnion S) := by
  induction I using Finset.induction_on with
  | empty => simp [setSum, R0]
  | insert a I ha ih =>
    rw [biUnion_insert]
    exact (tight_union R subm x hx _ _ (hS a (mem_insert_self a I))
      (ih fun j hj => hS j (mem_insert_of_mem hj))).1


private theorem greedy_tight {M : Type} [Fintype M] [DecidableEq M] (R : Finset M → ℤ)
    (R0 : R ∅ = 0) (mono : ∀ A B : Finset M, A ⊆ B → R A ≤ R B)
    (subm : ∀ A B, R (A ∪ B) + R (A ∩ B) ≤ R A + R B) (C' : Finset M) :
    ∀ (n : ℕ) (x : M → ℤ), x ∈ basePoly R → R C' - setSum x C' = n →
      ∃ y ∈ basePoly R, setSum y C' = R C' ∧
        ∀ S ⊆ C', setSum x S = R S → setSum y S = R S := by
  intro n
  induction n with
  | zero =>
    intro x hx hn
    exact ⟨x, hx, by omega, fun S _ h => h⟩
  | succ n ih =>
    intro x hx hn
    classical
    let T := (univ : Finset (Finset M)).filter (fun Z => C' ⊆ Z ∧ setSum x Z = R Z)
    have hT : T.Nonempty := ⟨univ, by simp [T, hx.2]⟩
    obtain ⟨Z, hZ, hZmin⟩ := T.exists_min_image Finset.card hT
    simp only [T, mem_filter, mem_univ, true_and] at hZ
    have hZmin' : ∀ W : Finset M, C' ⊆ W → setSum x W = R W → Z.card ≤ W.card := by
      intro W h1 h2
      exact hZmin W (by simp [T, h1, h2])
    have hne : ¬ Z ⊆ C' := by
      intro h
      have : Z = C' := le_antisymm h hZ.1
      rw [this] at hZ
      omega
    obtain ⟨k, hkZ, hkC⟩ := not_subset.mp hne
    have hk1 : 1 ≤ x k := by
      by_contra hlt
      have hk0 : x k = 0 := by have := hx.1.1 k; omega
      have hsum : setSum x (Z.erase k) = setSum x Z := by
        unfold setSum
        rw [← Finset.sum_erase_add Z x hkZ, hk0, add_zero]
      have hle := hx.1.2 (Z.erase k)
      have hmo := mono (Z.erase k) Z (erase_subset k Z)
      have htight : setSum x (Z.erase k) = R (Z.erase k) := by omega
      have hsub : C' ⊆ Z.erase k := fun j hj => mem_erase.mpr ⟨fun h => hkC (h ▸ hj), hZ.1 hj⟩
      have := hZmin' _ hsub htight
      have := card_erase_of_mem hkZ
      have : 0 < Z.card := card_pos.mpr ⟨k, hkZ⟩
      omega
    by_cases hex : ∃ j ∈ C', (x + Pi.single j 1 - Pi.single k 1) ∈ basePoly R
    · obtain ⟨j, hj, hj'⟩ := hex
      set x' := x + Pi.single j 1 - Pi.single k 1
      have hsS (S : Finset M) : setSum x' S = setSum x S + (if j ∈ S then 1 else 0)
          - (if k ∈ S then 1 else 0) := by
        simp only [setSum, x', Pi.add_apply, Pi.sub_apply, sum_sub_distrib, sum_add_distrib]
        congr 1
        · congr 1
          by_cases h : j ∈ S
          · simp [Pi.single_apply, h]
          · simp [Pi.single_apply, h]
        · by_cases h : k ∈ S
          · simp [Pi.single_apply, h]
          · simp [Pi.single_apply, h]
      have hC'1 := hsS C'
      simp only [hj, hkC, if_true, if_false] at hC'1
      obtain ⟨y, hy, hyC, hyS⟩ := ih x' hj' (by omega)
      refine ⟨y, hy, hyC, fun S hS hxS => hyS S hS ?_⟩
      have := hsS S
      have hkS : k ∉ S := fun h => hkC (hS h)
      simp only [hkS, if_false] at this
      have hle := hj'.1.2 S
      split_ifs at this <;> omega
    · push Not at hex
      have hS : ∀ j ∈ C', ∃ S : Finset M, j ∈ S ∧ k ∉ S ∧ setSum x S = R S := by
        intro j hj
        have hn := hex j hj
        simp only [basePoly, polymatroid, Set.mem_setOf_eq, not_and_or, not_forall,
          not_le] at hn
        have hsS (S : Finset M) : setSum (x + Pi.single j 1 - Pi.single k 1) S =
            setSum x S + (if j ∈ S then 1 else 0) - (if k ∈ S then 1 else 0) := by
          simp only [setSum, Pi.add_apply, Pi.sub_apply, sum_sub_distrib, sum_add_distrib]
          congr 1
          · congr 1
            by_cases h : j ∈ S
            · simp [Pi.single_apply, h]
            · simp [Pi.single_apply, h]
          · by_cases h : k ∈ S
            · simp [Pi.single_apply, h]
            · simp [Pi.single_apply, h]
        rcases hn with (⟨l, hl⟩ | ⟨S, hS⟩) | hU
        · exfalso
          simp only [Pi.add_apply, Pi.sub_apply, Pi.single_apply] at hl
          have := hx.1.1 l
          split_ifs at hl with h1 h2 <;> subst_vars <;> omega
        · refine ⟨S, ?_, ?_, ?_⟩
          · by_contra hjS
            have := hsS S; have := hx.1.2 S
            split_ifs at * <;> omega
          · intro hkS
            have := hsS S; have := hx.1.2 S
            split_ifs at * <;> omega
          · have := hsS S; have := hx.1.2 S
            split_ifs at * <;> omega
        · exfalso
          apply hU
          rw [hsS]; simp [hx.2]
      choose! Sj hSj using hS
      let W := C'.biUnion Sj
      have hW : setSum x W = R W :=
        tight_biUnion R R0 subm x hx C' Sj (fun j hj => (hSj j hj).2.2)
      have hCW : C' ⊆ W := fun j hj => mem_biUnion.mpr ⟨j, hj, (hSj j hj).1⟩
      have hkW : k ∉ W := by
        simp only [W, mem_biUnion, not_exists, not_and]
        exact fun j hj => (hSj j hj).2.1
      have hWZ := (tight_union R subm x hx W Z hW hZ.2).2
      have hc := hZmin' (W ∩ Z) (subset_inter hCW hZ.1) hWZ
      have hss : W ∩ Z ⊂ Z := by
        refine ⟨inter_subset_right, fun h => hkW ?_⟩
        exact (mem_inter.mp (h hkZ)).1
      have := card_lt_card hss
      omega

private lemma greedy3 {M : Type} [Fintype M] [DecidableEq M] (R : Finset M → ℤ)
    (R0 : R ∅ = 0) (mono : ∀ A B : Finset M, A ⊆ B → R A ≤ R B)
    (subm : ∀ A B, R (A ∪ B) + R (A ∩ B) ≤ R A + R B) (x0 : M → ℤ) (hx0 : x0 ∈ basePoly R)
    (C1 C2 C3 : Finset M) (h12 : C1 ⊆ C2) (h23 : C2 ⊆ C3) :
    ∃ y ∈ basePoly R, setSum y C1 = R C1 ∧ setSum y C2 = R C2 ∧ setSum y C3 = R C3 := by
  have step (C : Finset M) (x : M → ℤ) (hx : x ∈ basePoly R) :=
    greedy_tight R R0 mono subm C (R C - setSum x C).toNat x hx
      (Int.toNat_of_nonneg (by have := hx.1.2 C; omega)).symm
  obtain ⟨x1, hx1, t11, -⟩ := step C1 x0 hx0
  obtain ⟨x2, hx2, t22, k2⟩ := step C2 x1 hx1
  obtain ⟨x3, hx3, t33, k3⟩ := step C3 x2 hx2
  exact ⟨x3, hx3, k3 C1 (h12.trans h23) (k2 C1 h12 t11), k3 C2 h23 t22, t33⟩

theorem solution {N M : Type} [Fintype N] [Fintype M] [DecidableEq M] (mk : Market N M)
    (α : N → ℝ) (β : M → ℝ) (hA : Assumption41 mk α β) (p : M → ℝ) (hp : ∀ j, 0 ≤ p j)
    (Xs : Finset M) (hXs : IsMinMaxOverDemanded mk p Xs) :
    LSC mk p (fun j => if j ∈ Xs then 1 / β j else 0) := by
  classical
  set d : M → ℝ := fun j => if j ∈ Xs then 1 / β j else 0 with hd_def
  have hd0 : 0 ≤ d := fun j => by
    by_cases h : j ∈ Xs <;> simp [d, h, (hA.2.1 j).le]
  have hsupp : posSupp d = Xs := by
    ext j; by_cases h : j ∈ Xs <;> simp [posSupp, d, h, hA.2.1 j]
  have hp0 : 0 ≤ p := fun j => hp j
  obtain ⟨a, ha, Ha⟩ := active_requirement_after_perturbation mk p d hp0 hd0
  obtain ⟨c, hc, Hc⟩ := localCosts mk p d hp0 hd0
  refine ⟨hd0, min a c, lt_min ha hc, fun e he heδ => ?_⟩
  rw [hsupp]
  rcases he.eq_or_lt with h0 | hpos
  · subst h0; simpa using hXs
  have hea : e < a := lt_of_lt_of_le heδ (min_le_left _ _)
  have hec : e < c := lt_of_lt_of_le heδ (min_le_right _ _)
  set q := p + e • d with hq
  have hutil (i : N) (x : M → ℤ) :
      utility mk i x q = utility mk i x p - e * α i * (setSum x Xs : ℝ) := by
    have hterm (j : M) : mk.q i j (q j) * (x j : ℝ) =
        mk.q i j (p j) * (x j : ℝ) + e * α i * (if j ∈ Xs then (x j : ℝ) else 0) := by
      rw [hq, Hc e he hec i j, hA.2.2 i j (p j) (hp j)]
      by_cases h : j ∈ Xs
      · simp only [d, h, if_true]
        field_simp [(hA.2.1 j).ne']
      · simp [d, h]
    simp only [utility, hterm, sum_add_distrib, setSum, Int.cast_sum]
    have hsplit : (∑ j, if j ∈ Xs then (x j : ℝ) else 0) = ∑ j ∈ Xs, (x j : ℝ) := by
      rw [Finset.sum_ite_mem, univ_inter]
    rw [← mul_sum, hsplit]
    ring
  have hdemq (i : N) (x : M → ℤ) :
      x ∈ demand mk i q ↔ x ∈ demand mk i p ∧ setSum x Xs = req mk i Xs p := by
    constructor
    · intro hx; have := Ha e hpos hea i x hx; rwa [hsupp] at this
    · rintro ⟨hx, hxX⟩
      obtain ⟨z, hz, -⟩ := (req_spec mk q i ∅).1
      obtain ⟨hzp, hzX⟩ := Ha e hpos hea i z hz
      rw [hsupp] at hzX
      refine ⟨hx.1, fun y hy => ?_⟩
      have h1 := hz.2 y hy
      have h2 := hx.2 z hzp.1
      have h3 := hzp.2 x hx.1
      rw [hutil, hutil, hzX] at h1
      rw [hutil, hutil, hxX]
      linarith
  have hreqX (i : N) : req mk i Xs q = req mk i Xs p := by
    obtain ⟨x, hx, hxe⟩ := (req_spec mk q i Xs).1
    rw [hxe]; exact ((hdemq i x).1 hx).2
  have hreqY (i : N) (Y : Finset M) :
      req mk i Y q ≤ req mk i (Y ∪ Xs) p - req mk i Xs p + req mk i (Y ∩ Xs) p := by
    set R : Finset M → ℤ := fun S => rankMin mk i S p
    obtain ⟨hbase, subm⟩ := minimal_demand_base mk p hp0 i
    have R0 : R ∅ = 0 := by
      obtain ⟨x, -, hx⟩ := (minSpec mk p i ∅).1
      simp [R, hx, setSum]
    have mono : ∀ A B : Finset M, A ⊆ B → R A ≤ R B := by
      intro A B hAB
      obtain ⟨x, hx, hxe⟩ := (minSpec mk p i A).1
      have := (minSpec mk p i B).2 x hx
      have hle : setSum x A ≤ setSum x B :=
        sum_le_sum_of_subset_of_nonneg hAB (fun j _ _ => (hx.1.1 j).1)
      simp only [R]; omega
    obtain ⟨x0, hx0, -⟩ := (minSpec mk p i ∅).1
    rw [hbase] at hx0
    have h12 : univ \ (Y ∪ Xs) ⊆ univ \ Xs := sdiff_subset_sdiff (subset_refl _) subset_union_right
    have h23 : univ \ Xs ⊆ univ \ (Y ∩ Xs) := sdiff_subset_sdiff (subset_refl _) inter_subset_right
    obtain ⟨y, hy, t1, t2, t3⟩ := greedy3 R R0 mono subm x0 hx0 _ _ _ h12 h23
    have hval (S : Finset M) (hS : setSum y (univ \ S) = R (univ \ S)) :
        setSum y S = req mk i S p := by
      rw [requirement_rank_complement mk p hp0 i S]
      have e1 : setSum y (univ \ S) + setSum y S = setSum y univ := sum_sdiff (subset_univ S)
      have e2 := hy.2
      simp only [R] at hS e2
      omega
    have v1 := hval _ t1
    have v2 := hval _ t2
    have v3 := hval _ t3
    have hyD : y ∈ demand mk i p := by rw [← hbase] at hy; exact hy.1
    have hyq : y ∈ demand mk i q := (hdemq i y).2 ⟨hyD, v2⟩
    have hle := (req_spec mk q i Y).2 y hyq
    have hie : setSum y (Y ∪ Xs) + setSum y (Y ∩ Xs) = setSum y Y + setSum y Xs :=
      sum_union_inter
    omega
  have hs (Y : Finset M) : setSum mk.s (Y ∪ Xs) + setSum mk.s (Y ∩ Xs) =
      setSum mk.s Y + setSum mk.s Xs := sum_union_inter
  have hOX : overDemand mk Xs q = overDemand mk Xs p := by
    simp only [overDemand, hreqX]
  have hOY (Y : Finset M) : overDemand mk Y q ≤
      overDemand mk (Y ∪ Xs) p - overDemand mk Xs p + overDemand mk (Y ∩ Xs) p := by
    have h := sum_le_sum (fun i (_ : i ∈ (univ : Finset N)) => hreqY i Y)
    simp only [sum_add_distrib, sum_sub_distrib] at h
    simp only [overDemand]
    have := hs Y
    omega
  refine ⟨fun Y => ?_, fun Y hY => ?_⟩
  · have h1 := hOY Y
    have h2 := hXs.1 (Y ∪ Xs)
    have h3 := hXs.1 (Y ∩ Xs)
    omega
  · have h0 := hY Xs
    have h1 := hOY Y
    have h2 := hXs.1 (Y ∪ Xs)
    have hmax : ∀ Z, overDemand mk Z p ≤ overDemand mk (Y ∩ Xs) p := by
      intro Z; have := hXs.1 Z; omega
    exact (subset_inter_iff.mp (hXs.2 _ hmax)).1.trans (by intro j hj; exact hj) |>.trans
      (fun j hj => hj)
