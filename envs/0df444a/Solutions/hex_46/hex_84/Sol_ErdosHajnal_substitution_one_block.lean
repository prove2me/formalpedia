-- Prove2me | solution 1 for ErdosHajnal.substitution_one_block
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T21:02:55.194842+00:00
-- url     : https://prove2.me/submissions/2fc91bf7-764c-4f53-8ec2-10a0f2328b20

import Mathlib
import Definitions.hex_98.hex_b6.Def_TenChallenges_ErdosHajnal
import Definitions.hex_62.hex_ca.Def_ErdosHajnal_Prime

open SimpleGraph

namespace EHSubstAux

open ErdosHajnal

/-- A homogeneous set of an induced subgraph is one of the whole graph. -/
lemma lift_homog {V' : Type} (F : SimpleGraph V') (M : Set V') (s' : Finset M)
    (h : (F.induce M).IsClique (s' : Set M) ∨ (F.induce M)ᶜ.IsClique (s' : Set M)) :
    ∃ s : Finset V', (F.IsClique (s : Set V') ∨ Fᶜ.IsClique (s : Set V')) ∧
      s.card = s'.card := by
  refine ⟨s'.map (Function.Embedding.subtype _), ?_, by simp⟩
  rcases h with h | h
  · left
    intro x hx y hy hxy
    simp only [Finset.coe_map, Function.Embedding.coe_subtype, Set.mem_image,
      Finset.mem_coe] at hx hy
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    have := h ha hb (fun e => hxy (by rw [e]))
    simpa using this
  · right
    intro x hx y hy hxy
    simp only [Finset.coe_map, Function.Embedding.coe_subtype, Set.mem_image,
      Finset.mem_coe] at hx hy
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    have := h ha hb (fun e => hxy (by rw [e]))
    simp only [compl_adj, ne_eq, comap_adj, Function.Embedding.coe_subtype] at this ⊢
    exact ⟨hxy, this.2⟩

lemma two_homog {V' : Type} [Fintype V'] (F : SimpleGraph V') (hn : 2 ≤ Fintype.card V') :
    ∃ s : Finset V', (F.IsClique (s : Set V') ∨ Fᶜ.IsClique (s : Set V')) ∧ s.card = 2 := by
  classical
  obtain ⟨x, y, hxy⟩ := Fintype.exists_pair_of_one_lt_card hn
  refine ⟨{x, y}, ?_, Finset.card_pair hxy⟩
  rw [Finset.coe_pair]
  by_cases hA : F.Adj x y
  · exact Or.inl (isClique_pair.2 fun _ => hA)
  · exact Or.inr (isClique_pair.2 fun _ => by simp [hxy, hA])

lemma desc_ineq (m n : ℕ) (hmn : m ≤ n) :
    ∀ k : ℕ, n ^ k * m.descFactorial k ≤ m ^ k * n.descFactorial k
  | 0 => by simp
  | k + 1 => by
    have ih := desc_ineq m n hmn k
    have h2 : n * (m - k) ≤ m * (n - k) := by
      rcases le_or_gt k m with hk | hk
      · have : k ≤ n := le_trans hk hmn
        zify [hk, this]
        nlinarith
      · rw [Nat.sub_eq_zero_of_le hk.le]; simp
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ]
    calc n ^ (k + 1) * ((m - k) * m.descFactorial k)
        = (n * (m - k)) * (n ^ k * m.descFactorial k) := by ring
      _ ≤ (m * (n - k)) * (m ^ k * n.descFactorial k) := Nat.mul_le_mul h2 ih
      _ = m ^ (k + 1) * ((n - k) * n.descFactorial k) := by ring

/-- Double counting: if every `m`-set contains the image of some member of `E`
(a family of injective maps), then `n^k ≤ m^k |E|`. -/
lemma count_lemma {V' ι : Type} [Fintype V'] [DecidableEq V'] [Fintype ι] [DecidableEq ι]
    (E : Finset (ι → V')) (hinj : ∀ e ∈ E, Function.Injective e) (m : ℕ)
    (hm : m ≤ Fintype.card V')
    (hcov : ∀ M : Finset V', M.card = m → ∃ e ∈ E, ∀ i, e i ∈ M) :
    Fintype.card V' ^ Fintype.card ι ≤ m ^ Fintype.card ι * E.card := by
  set n := Fintype.card V' with hn
  set k := Fintype.card ι with hk
  obtain ⟨M0, -, hM0⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset V'))
    (n := m) (by simpa using hm)
  have hkm : k ≤ m := by
    obtain ⟨e, he, hM⟩ := hcov M0 hM0
    rw [← hM0, hk, ← Finset.card_univ]
    exact Finset.card_le_card_of_injOn e (fun i _ => hM i) (hinj e he).injOn
  have hfib : ∀ e ∈ E, ((Finset.univ.powersetCard m).filter
      (fun M : Finset V' => ∀ i, e i ∈ M)).card ≤ (n - k).choose (m - k) := by
    intro e he
    set T := Finset.univ.image e with hT
    have hTc : T.card = k := by
      rw [hT, Finset.card_image_of_injective _ (hinj e he)]; rfl
    have hc : ((Finset.univ \ T).powersetCard (m - k)).card = (n - k).choose (m - k) := by
      rw [Finset.card_powersetCard, Finset.card_univ_sdiff, hTc]
    rw [← hc]
    apply Finset.card_le_card_of_injOn (fun M => M \ T)
    · intro M hM
      simp only [Finset.coe_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        Set.mem_ofPred_eq] at hM
      have hTM : T ⊆ M := by
        intro x hx; rw [hT, Finset.mem_image] at hx; obtain ⟨i, -, rfl⟩ := hx; exact hM.2 i
      rw [Finset.mem_coe, Finset.mem_powersetCard]
      refine ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ _) le_rfl, ?_⟩
      rw [Finset.card_sdiff_of_subset hTM, hM.1, hTc]
    · intro M1 hM1 M2 hM2 h12
      simp only [Finset.coe_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        Set.mem_ofPred_eq] at hM1 hM2
      have hT1 : T ⊆ M1 := by
        intro x hx; rw [hT, Finset.mem_image] at hx; obtain ⟨i, -, rfl⟩ := hx; exact hM1.2 i
      have hT2 : T ⊆ M2 := by
        intro x hx; rw [hT, Finset.mem_image] at hx; obtain ⟨i, -, rfl⟩ := hx; exact hM2.2 i
      have := congrArg (· ∪ T) h12
      simp only at this
      rwa [Finset.sdiff_union_of_subset hT1, Finset.sdiff_union_of_subset hT2] at this
  have hsub : Finset.univ.powersetCard m ⊆ E.biUnion (fun e =>
      (Finset.univ.powersetCard m).filter (fun M : Finset V' => ∀ i, e i ∈ M)) := by
    intro M hM
    have hMc : M.card = m := (Finset.mem_powersetCard.1 hM).2
    obtain ⟨e, he, hMe⟩ := hcov M hMc
    exact Finset.mem_biUnion.2 ⟨e, he, Finset.mem_filter.2 ⟨hM, hMe⟩⟩
  have h1 : n.choose m ≤ E.card * (n - k).choose (m - k) := by
    have := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    rw [Finset.card_powersetCard, Finset.card_univ] at this
    refine this.trans ?_
    have := Finset.sum_le_card_nsmul E _ _ hfib
    simpa using this
  have hcm := Nat.choose_mul (n := n) (k := m) (s := k) hkm
  have hpos : 0 < (n - k).choose (m - k) := Nat.choose_pos (by omega)
  have h2 : n.choose k ≤ E.card * m.choose k := by
    have : n.choose k * (n - k).choose (m - k) ≤ (E.card * m.choose k) * (n - k).choose (m - k) := by
      rw [← hcm]
      calc n.choose m * m.choose k ≤ (E.card * (n - k).choose (m - k)) * m.choose k :=
            Nat.mul_le_mul_right _ h1
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_right this hpos
  have h3 := desc_ineq m n hm k
  rw [Nat.descFactorial_eq_factorial_mul_choose n k] at h3
  have hdpos : 0 < m.descFactorial k := Nat.descFactorial_pos.2 hkm
  have h4 : n ^ k * m.descFactorial k ≤ (m ^ k * E.card) * m.descFactorial k := by
    rw [Nat.descFactorial_eq_factorial_mul_choose m k] at hdpos h3 ⊢
    calc n ^ k * (k.factorial * m.choose k) ≤ m ^ k * (k.factorial * n.choose k) := h3
      _ ≤ m ^ k * (k.factorial * (E.card * m.choose k)) := by gcongr
      _ = (m ^ k * E.card) * (k.factorial * m.choose k) := by ring
  exact Nat.le_of_mul_le_mul_right h4 hdpos


lemma fiber_lemma {V' ι : Type} [Fintype V'] [DecidableEq V'] [Fintype ι] [DecidableEq ι]
    (E : Finset (ι → V')) (hE : E.Nonempty) (i0 : ι) :
    ∃ t : {j // j ≠ i0} → V', E.card ≤
      (E.filter (fun e => ∀ j : {j // j ≠ i0}, e j = t j)).card *
        Fintype.card V' ^ (Fintype.card ι - 1) := by
  let f : (ι → V') → ({j // j ≠ i0} → V') := fun e j => e j
  have hT : (Finset.univ : Finset ({j // j ≠ i0} → V')).card =
      Fintype.card V' ^ (Fintype.card ι - 1) := by
    simp [Finset.card_univ]
  obtain ⟨e1, he1⟩ := hE
  have hTpos : (0 : ℝ) < (Finset.univ : Finset ({j // j ≠ i0} → V')).card := by
    exact_mod_cast Finset.card_pos.2 ⟨f e1, Finset.mem_univ _⟩
  obtain ⟨y, -, hy⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (s := E) (t := Finset.univ) (f := f) (fun _ _ => Finset.mem_univ _) ⟨f e1, Finset.mem_univ _⟩
    (b := (E.card : ℝ) / (Finset.univ : Finset ({j // j ≠ i0} → V')).card)
    (by rw [nsmul_eq_mul]; field_simp; rfl)
  refine ⟨y, ?_⟩
  have hfe : E.filter (fun x => f x = y) = E.filter (fun e => ∀ j : {j // j ≠ i0}, e j = y j) := by
    apply Finset.filter_congr
    intro x _
    simp only [f, funext_iff]
  rw [hfe, div_le_iff₀ hTpos] at hy
  rw [← hT]
  exact_mod_cast hy

lemma quot_adj {V ι : Type} (G : SimpleGraph V) (P : HomPartition G ι) (i j : ι) (x y : V)
    (hx : x ∈ P.block i) (hy : y ∈ P.block j) :
    P.quotient.Adj i j ↔ i ≠ j ∧ G.Adj x y := by
  unfold HomPartition.quotient
  rw [fromRel_adj]
  constructor
  · rintro ⟨hne, hR | hR⟩
    · exact ⟨hne, hR x hx y hy⟩
    · exact ⟨hne, (hR y hy x hx).symm⟩
  · rintro ⟨hne, hA⟩
    refine ⟨hne, ?_⟩
    rcases P.homogeneous i j hne with hR | hR
    · exact Or.inl hR
    · exact absurd hA (hR x hx y hy)

lemma build_emb {V V' ι : Type} (G : SimpleGraph V) (P : HomPartition G ι) (i0 : ι)
    (h : ∀ i : ι, i ≠ i0 → (P.block i).card = 1) (F : SimpleGraph V')
    (t : {j // j ≠ i0} → V') (S : Set V')
    (hS : ∀ x ∈ S, ∃ e : ι → V', Function.Injective e ∧
      (∀ i j, P.quotient.Adj i j ↔ F.Adj (e i) (e j)) ∧ e i0 = x ∧
      ∀ j : {j // j ≠ i0}, e j = t j)
    (hB : G.induce (P.block i0 : Set V) ⊴ F.induce S) : G ⊴ F := by
  classical
  obtain ⟨φ⟩ := hB
  let b : V → ι := fun v => Classical.choose (P.cover v)
  have hb : ∀ v, v ∈ P.block (b v) := fun v => Classical.choose_spec (P.cover v)
  have hbu : ∀ v i, v ∈ P.block i → b v = i := by
    intro v i hv
    by_contra hne
    exact Finset.disjoint_left.1 (P.pairwiseDisjoint hne) (hb v) hv
  have hsing : ∀ v w, b v = b w → b v ≠ i0 → v = w := by
    intro v w hvw hne
    obtain ⟨a, ha⟩ := Finset.card_eq_one.1 (h _ hne)
    have h1 := hb v
    have h2 := hb w
    rw [← hvw, ha, Finset.mem_singleton] at h2
    rw [ha, Finset.mem_singleton] at h1
    rw [h1, h2]
  obtain ⟨a0, ha0⟩ := P.nonempty i0
  obtain ⟨e0, he0i, he0a, -, he0t⟩ := hS (φ ⟨a0, ha0⟩).1 (φ ⟨a0, ha0⟩).2
  let ψ : V → V' := fun v => if hv : v ∈ P.block i0 then (φ ⟨v, hv⟩).1
    else t ⟨b v, fun hh => hv (hh ▸ hb v)⟩
  have hψo : ∀ v (hv : v ∉ P.block i0) (e : ι → V'), (∀ j : {j // j ≠ i0}, e j = t j) →
      ψ v = e (b v) := by
    intro v hv e he
    simp only [ψ, dif_neg hv]
    exact (he ⟨b v, fun hh => hv (hh ▸ hb v)⟩).symm
  have hψ : ∀ v w, ¬ (v ∈ P.block i0 ∧ w ∈ P.block i0) → ∃ e : ι → V', Function.Injective e ∧
      (∀ i j, P.quotient.Adj i j ↔ F.Adj (e i) (e j)) ∧ ψ v = e (b v) ∧ ψ w = e (b w) := by
    intro v w hvw
    by_cases hv : v ∈ P.block i0
    · have hw : w ∉ P.block i0 := fun hw => hvw ⟨hv, hw⟩
      obtain ⟨e, hei, hea, he0, het⟩ := hS (φ ⟨v, hv⟩).1 (φ ⟨v, hv⟩).2
      refine ⟨e, hei, hea, ?_, hψo w hw e het⟩
      simp only [ψ, dif_pos hv, hbu v i0 hv, he0]
    · by_cases hw : w ∈ P.block i0
      · obtain ⟨e, hei, hea, he0, het⟩ := hS (φ ⟨w, hw⟩).1 (φ ⟨w, hw⟩).2
        refine ⟨e, hei, hea, hψo v hv e het, ?_⟩
        simp only [ψ, dif_pos hw, hbu w i0 hw, he0]
      · exact ⟨e0, he0i, he0a, hψo v hv e0 he0t, hψo w hw e0 he0t⟩
  have hnb : ∀ v w, ¬ (v ∈ P.block i0 ∧ w ∈ P.block i0) → b v = b w → v = w := by
    intro v w hvw hbb
    apply hsing v w hbb
    intro h0
    exact hvw ⟨h0 ▸ hb v, (hbb ▸ h0) ▸ hb w⟩
  let emb : G ↪g F :=
    { toFun := ψ
      inj' := by
        intro v w hvw
        by_cases hboth : v ∈ P.block i0 ∧ w ∈ P.block i0
        · obtain ⟨hv, hw⟩ := hboth
          simp only [ψ, dif_pos hv, dif_pos hw] at hvw
          have := φ.injective (Subtype.ext hvw)
          simpa using this
        · obtain ⟨e, hei, -, hv, hw⟩ := hψ v w hboth
          rw [hv, hw] at hvw
          exact hnb v w hboth (hei hvw)
      map_rel_iff' := by
        intro v w
        change F.Adj (ψ v) (ψ w) ↔ G.Adj v w
        by_cases hboth : v ∈ P.block i0 ∧ w ∈ P.block i0
        · obtain ⟨hv, hw⟩ := hboth
          simp only [ψ, dif_pos hv, dif_pos hw]
          have := φ.map_adj_iff (v := ⟨v, hv⟩) (w := ⟨w, hw⟩)
          simpa using this
        · obtain ⟨e, -, hea, hv, hw⟩ := hψ v w hboth
          rw [hv, hw, ← hea, quot_adj G P _ _ v w (hb v) (hb w)]
          constructor
          · exact fun hh => hh.2
          · intro hA
            refine ⟨fun hbb => ?_, hA⟩
            rw [hnb v w hboth hbb] at hA
            exact G.irrefl hA }
  exact ⟨emb⟩

lemma floor_root (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    ∃ m : ℕ, 1 ≤ m ∧ m ^ (2 * k) ≤ n ∧ n < (m + 1) ^ (2 * k) := by
  classical
  let P : ℕ → Prop := fun m => m ^ (2 * k) ≤ n
  have hP1 : P 1 := by simp [P, hn]
  refine ⟨Nat.findGreatest P n, Nat.le_findGreatest hn hP1, Nat.findGreatest_spec hn hP1, ?_⟩
  by_cases hle : Nat.findGreatest P n + 1 ≤ n
  · have := Nat.findGreatest_is_greatest (Nat.lt_succ_self _) hle
    simpa [P] using this
  · push Not at hle
    calc n < Nat.findGreatest P n + 1 := hle
      _ ≤ (Nat.findGreatest P n + 1) ^ (2 * k) := Nat.le_self_pow (by omega) _

lemma rb_caseB (n S : ℕ) (c c2 : ℝ) (hn : 1 ≤ n) (hcc : c ≤ c2 / 2) (hc2 : 0 < c2)
    (hS : n ≤ S ^ 2) : (n : ℝ) ^ c ≤ (S : ℝ) ^ c2 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  calc (n : ℝ) ^ c ≤ (n : ℝ) ^ (c2 / 2) := Real.rpow_le_rpow_of_exponent_le hn' hcc
    _ ≤ ((S : ℝ) ^ (2 : ℕ)) ^ (c2 / 2) :=
        Real.rpow_le_rpow (by positivity) (by exact_mod_cast hS) (by positivity)
    _ = (S : ℝ) ^ c2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        congr 1; push_cast; ring

lemma rb_caseA (n m k : ℕ) (c' c1 : ℝ) (hk : 1 ≤ k) (hm2 : 2 ≤ m)
    (hlt : n < (m + 1) ^ (2 * k)) (hc' : 0 < c') (hc1 : c' ≤ c1) :
    (n : ℝ) ^ (c' / (4 * k)) ≤ (m : ℝ) ^ c1 := by
  have hnat : n ≤ m ^ (4 * k) := by
    have : (m + 1) ^ (2 * k) ≤ (m ^ 2) ^ (2 * k) := Nat.pow_le_pow_left (by nlinarith) _
    rw [← pow_mul] at this
    have h4 : 2 * (2 * k) = 4 * k := by ring
    rw [h4] at this
    omega
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  calc (n : ℝ) ^ (c' / (4 * k)) ≤ ((m : ℝ) ^ (4 * k : ℕ)) ^ (c' / (4 * k)) :=
        Real.rpow_le_rpow (by positivity) (by exact_mod_cast hnat) (by positivity)
    _ = (m : ℝ) ^ c' := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        congr 1; push_cast; field_simp
    _ ≤ (m : ℝ) ^ c1 := Real.rpow_le_rpow_of_exponent_le hm1 hc1

lemma rb_caseA1 (n k : ℕ) (c' : ℝ) (hk : 1 ≤ k) (hlt : n < 2 ^ (2 * k)) (hc' : 0 < c')
    (hc1 : c' ≤ 1) : (n : ℝ) ^ (c' / (4 * k)) ≤ 2 := by
  have hnat : n ≤ 2 ^ (4 * k) := by
    have : 2 ^ (2 * k) ≤ 2 ^ (4 * k) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  calc (n : ℝ) ^ (c' / (4 * k)) ≤ ((2 : ℝ) ^ (4 * k : ℕ)) ^ (c' / (4 * k)) :=
        Real.rpow_le_rpow (by positivity) (by exact_mod_cast hnat) (by positivity)
    _ = (2 : ℝ) ^ c' := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        congr 1; push_cast; field_simp
    _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hc1
    _ = 2 := Real.rpow_one 2

end EHSubstAux

open ErdosHajnal EHSubstAux in
theorem solution {V ι : Type} [Fintype V] [Fintype ι]
    (G : SimpleGraph V) (P : HomPartition G ι) (i0 : ι)
    (h : ∀ i : ι, i ≠ i0 → (P.block i).card = 1) :
    ErdosHajnalConjectureFor P.quotient →
    (∀ i : ι, ErdosHajnalConjectureFor (G.induce (P.block i : Set V))) →
    ErdosHajnalConjectureFor G := by
  classical
  rintro ⟨c1, hc1, hQ⟩ hBl
  obtain ⟨c2, hc2, hB⟩ := hBl i0
  set k := Fintype.card ι with hkdef
  have hk : 1 ≤ k := Fintype.card_pos_iff.2 ⟨i0⟩
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  set c' := min (min c1 1) c2 with hc'def
  have hc'pos : 0 < c' := lt_min (lt_min hc1 one_pos) hc2
  have hc'1 : c' ≤ c1 := (min_le_left _ _).trans (min_le_left _ _)
  have hc'2 : c' ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hc'3 : c' ≤ c2 := min_le_right _ _
  refine ⟨c' / (4 * k), by positivity, ?_⟩
  intro V' _ F hF
  set n := Fintype.card V' with hndef
  by_cases hn1 : n ≤ 1
  · refine ⟨Finset.univ, Or.inl ?_, ?_⟩
    · apply Set.Subsingleton.pairwise
      rw [Finset.coe_univ]
      exact Set.subsingleton_univ_iff.2 (Fintype.card_le_one_iff_subsingleton.1 hn1)
    · rw [Finset.card_univ, ← hndef]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hn1 with h0 | h0
      · rw [h0]; simp [Real.zero_rpow (by positivity : c' / (4 * k) ≠ 0)]
      · rw [h0]; simp
  push Not at hn1
  obtain ⟨m, hm1, hmpow, hmlt⟩ := floor_root n k (by omega) hk
  have hmn : m ≤ n := (Nat.le_self_pow (by omega) m).trans hmpow
  by_cases hA : ∃ M : Finset V', M.card = m ∧ ¬ P.quotient ⊴ F.induce (M : Set V')
  · obtain ⟨M, hMc, hMQ⟩ := hA
    by_cases hm2 : 2 ≤ m
    · obtain ⟨s', hs', hcard⟩ := hQ (F.induce (M : Set V')) hMQ
      obtain ⟨s, hs, hsc⟩ := lift_homog F (M : Set V') s' hs'
      refine ⟨s, hs, ?_⟩
      have hMcard : Fintype.card (M : Set V') = m := by simp [hMc]
      rw [hsc]
      rw [hMcard] at hcard
      exact (rb_caseA n m k c' c1 hk hm2 hmlt hc'pos hc'1).trans hcard
    · have hm : m = 1 := by omega
      obtain ⟨s, hs, hsc⟩ := two_homog F (by omega)
      refine ⟨s, hs, ?_⟩
      rw [hsc]
      rw [hm] at hmlt
      exact_mod_cast rb_caseA1 n k c' hk hmlt hc'pos hc'2
  · push Not at hA
    set E : Finset (ι → V') := Finset.univ.filter (fun e : ι → V' => Function.Injective e ∧
      ∀ i j, P.quotient.Adj i j ↔ F.Adj (e i) (e j)) with hEdef
    have hcov : ∀ M : Finset V', M.card = m → ∃ e ∈ E, ∀ i, e i ∈ M := by
      intro M hM
      obtain ⟨φ⟩ := hA M hM
      refine ⟨fun i => (φ i).1, ?_, fun i => (φ i).2⟩
      rw [hEdef, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · intro i j hij
        exact φ.injective (Subtype.ext hij)
      · intro i j
        have := φ.map_adj_iff (v := i) (w := j)
        simp only [comap_adj, Function.Embedding.coe_subtype] at this
        exact this.symm
    have hinj : ∀ e ∈ E, Function.Injective e := fun e he => (Finset.mem_filter.1 he).2.1
    have hcount := count_lemma E hinj m hmn hcov
    obtain ⟨M0, -, hM0⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset V'))
      (n := m) (by simpa using hmn)
    have hEne : E.Nonempty := by
      obtain ⟨e, he, -⟩ := hcov M0 hM0
      exact ⟨e, he⟩
    obtain ⟨t, hfib⟩ := fiber_lemma E hEne i0
    set Fb := E.filter (fun e => ∀ j : {j // j ≠ i0}, e j = t j) with hFb
    set S := Fb.image (fun e => e i0) with hSdef
    have hScard : S.card = Fb.card := by
      apply Finset.card_image_of_injOn
      intro e1 he1 e2 he2 h12
      have h1 := (Finset.mem_filter.1 (Finset.mem_coe.1 he1)).2
      have h2 := (Finset.mem_filter.1 (Finset.mem_coe.1 he2)).2
      funext i
      by_cases hi : i = i0
      · subst hi; exact h12
      · rw [h1 ⟨i, hi⟩, h2 ⟨i, hi⟩]
    have hSprop : ∀ x ∈ (S : Set V'), ∃ e : ι → V', Function.Injective e ∧
        (∀ i j, P.quotient.Adj i j ↔ F.Adj (e i) (e j)) ∧ e i0 = x ∧
        ∀ j : {j // j ≠ i0}, e j = t j := by
      intro x hx
      rw [Finset.mem_coe, hSdef, Finset.mem_image] at hx
      obtain ⟨e, he, rfl⟩ := hx
      obtain ⟨he1, he2⟩ := Finset.mem_filter.1 he
      obtain ⟨-, hi, ha⟩ := Finset.mem_filter.1 he1
      exact ⟨e, hi, ha, rfl, he2⟩
    have hBfree : ¬ G.induce (P.block i0 : Set V) ⊴ F.induce (S : Set V') :=
      fun hB' => hF (build_emb G P i0 h F t (S : Set V') hSprop hB')
    obtain ⟨s', hs', hcard⟩ := hB (F.induce (S : Set V')) hBfree
    obtain ⟨s, hs, hsc⟩ := lift_homog F (S : Set V') s' hs'
    refine ⟨s, hs, ?_⟩
    have hScard' : Fintype.card (S : Set V') = S.card := by simp
    rw [hsc]
    rw [hScard'] at hcard
    -- n ≤ |S|^2
    have hnpos : 0 < n := by omega
    have hA1 : n * n ^ (k - 1) ≤ (S.card * m ^ k) * n ^ (k - 1) := by
      have hnk : n ^ k = n * n ^ (k - 1) := by
        rw [← pow_succ']; congr 1; omega
      calc n * n ^ (k - 1) = n ^ k := hnk.symm
        _ ≤ m ^ k * E.card := hcount
        _ ≤ m ^ k * (Fb.card * n ^ (k - 1)) := Nat.mul_le_mul_left _ hfib
        _ = (S.card * m ^ k) * n ^ (k - 1) := by rw [hScard]; ring
    have hA2 : n ≤ S.card * m ^ k := Nat.le_of_mul_le_mul_right hA1 (by positivity)
    have hA3 : n ≤ S.card ^ 2 := by
      have h1 : n * n ≤ (S.card * m ^ k) * (S.card * m ^ k) := Nat.mul_le_mul hA2 hA2
      have h2 : (S.card * m ^ k) * (S.card * m ^ k) = S.card ^ 2 * m ^ (2 * k) := by ring
      have h3 : S.card ^ 2 * m ^ (2 * k) ≤ S.card ^ 2 * n := Nat.mul_le_mul_left _ hmpow
      have h4 : n * n ≤ S.card ^ 2 * n := by omega
      exact Nat.le_of_mul_le_mul_right h4 hnpos
    have hcc : c' / (4 * k) ≤ c2 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      nlinarith
    exact (rb_caseB n S.card _ c2 (by omega) hcc hc2 hA3).trans hcard
