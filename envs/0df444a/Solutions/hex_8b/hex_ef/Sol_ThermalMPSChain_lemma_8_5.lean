-- Prove2me | solution 1 for ThermalMPSChain.lemma_8_5
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:27:51.11992+00:00
-- url     : https://prove2.me/submissions/7d2c25e4-3165-4953-9f8c-f76511a84d78

import Mathlib
import Definitions.hex_7d.hex_96.Def_ThermalMPSChain_Chain
import Definitions.hex_28.hex_b3.Def_ThermalMPSChain_Hamiltonian
import Definitions.hex_3a.hex_a7.Def_ThermalMPSChain_GrowthSets
set_option autoImplicit false

open scoped BigOperators Matrix Nat

open ThermalMPSChain
open Classical

namespace L85Aux

variable {n : ℕ}

lemma supp_mono {X : Op n} {S T : Set (Fin n)} (hX : IsSupportedOn X S) (hST : S ⊆ T) :
    IsSupportedOn X T := by
  obtain ⟨OS, hOS⟩ := hX
  refine ⟨fun u v => if (∀ i : T, i.1 ∉ S → u i = v i) then
    OS (fun i : S => u ⟨i.1, hST i.2⟩) (fun i : S => v ⟨i.1, hST i.2⟩) else 0, fun x y => ?_⟩
  rw [hOS]
  by_cases h1 : ∀ i, i ∉ S → x i = y i
  · have h2 : ∀ i, i ∉ T → x i = y i := fun i hi => h1 i (fun hs => hi (hST hs))
    have h3 : ∀ i : T, i.1 ∉ S → x i = y i := fun i hi => h1 i hi
    rw [if_pos h1, if_pos h2]
    beta_reduce
    rw [if_pos h3]
  · rw [if_neg h1]
    by_cases h2 : ∀ i, i ∉ T → x i = y i
    · rw [if_pos h2]
      have h3 : ¬ ∀ i : T, i.1 ∉ S → x i = y i := by
        intro h
        apply h1
        intro i hi
        by_cases hiT : i ∈ T
        · exact h ⟨i, hiT⟩ hi
        · exact h2 i hiT
      beta_reduce
      rw [if_neg h3]
    · rw [if_neg h2]

lemma supp_add {X Y : Op n} {S : Set (Fin n)} (hX : IsSupportedOn X S) (hY : IsSupportedOn Y S) :
    IsSupportedOn (X + Y) S := by
  obtain ⟨OX, hOX⟩ := hX
  obtain ⟨OY, hOY⟩ := hY
  refine ⟨OX + OY, fun x y => ?_⟩
  rw [Matrix.add_apply, hOX, hOY]
  split_ifs <;> simp

lemma supp_smul {X : Op n} {S : Set (Fin n)} (c : ℂ) (hX : IsSupportedOn X S) :
    IsSupportedOn (c • X) S := by
  obtain ⟨OX, hOX⟩ := hX
  refine ⟨c • OX, fun x y => ?_⟩
  rw [Matrix.smul_apply, hOX]
  split_ifs <;> simp

lemma supp_sub {X Y : Op n} {S : Set (Fin n)} (hX : IsSupportedOn X S) (hY : IsSupportedOn Y S) :
    IsSupportedOn (X - Y) S := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ Y]
  exact supp_add hX (supp_smul _ hY)

lemma supp_zero (S : Set (Fin n)) : IsSupportedOn (0 : Op n) S :=
  ⟨0, fun x y => by split_ifs <;> simp⟩

lemma supp_sum {ι : Type} (t : Finset ι) (X : ι → Op n) {S : Set (Fin n)}
    (h : ∀ i ∈ t, IsSupportedOn (X i) S) : IsSupportedOn (∑ i ∈ t, X i) S := by
  induction t using Finset.induction_on with
  | empty => simpa using supp_zero S
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact supp_add (h a (Finset.mem_insert_self _ _)) (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

lemma supp_mul {X Y : Op n} {S : Set (Fin n)} (hX : IsSupportedOn X S) (hY : IsSupportedOn Y S) :
    IsSupportedOn (X * Y) S := by
  obtain ⟨OX, hOX⟩ := hX
  obtain ⟨OY, hOY⟩ := hY
  refine ⟨OX * OY, fun x y => ?_⟩
  set e := Equiv.piEquivPiSubtypeProd (fun i : Fin n => i ∈ S) (fun _ => Fin 2) with he
  rw [Matrix.mul_apply]
  rw [Fintype.sum_equiv e (fun z => X x z * Y z y) (fun q => X x (e.symm q) * Y (e.symm q) y)
    (fun z => by simp)]
  rw [Fintype.sum_prod_type]
  have hres : ∀ (zS : {i // i ∈ S} → Fin 2) (zSc : {i // ¬ i ∈ S} → Fin 2),
      (fun i : ↥S => (e.symm (zS, zSc)) i.1) = zS := by
    intro zS zSc; funext i
    simp [he, Equiv.piEquivPiSubtypeProd_symm_apply, i.2]
  have hoff : ∀ (zS : {i // i ∈ S} → Fin 2) (zSc : {i // ¬ i ∈ S} → Fin 2) (i : Fin n) (hi : i ∉ S),
      (e.symm (zS, zSc)) i = zSc ⟨i, hi⟩ := by
    intro zS zSc i hi
    simp [he, Equiv.piEquivPiSubtypeProd_symm_apply, hi]
  have hinner : ∀ zS : {i // i ∈ S} → Fin 2,
      ∑ zSc : {i // ¬ i ∈ S} → Fin 2, X x (e.symm (zS, zSc)) * Y (e.symm (zS, zSc)) y =
        if (∀ i, i ∉ S → x i = y i) then OX (fun i : ↥S => x i) zS * OY zS (fun i : ↥S => y i)
        else 0 := by
    intro zS
    rw [Finset.sum_eq_single (fun i : {i // ¬ i ∈ S} => x i.1)]
    · rw [hOX, hOY, hres]
      have c1 : ∀ i, i ∉ S → x i = (e.symm (zS, fun i : {i // ¬ i ∈ S} => x i.1)) i := by
        intro i hi; rw [hoff _ _ i hi]
      rw [if_pos c1]
      by_cases hxy : ∀ i, i ∉ S → x i = y i
      · have c2 : ∀ i, i ∉ S → (e.symm (zS, fun i : {i // ¬ i ∈ S} => x i.1)) i = y i := by
          intro i hi; rw [hoff _ _ i hi]; exact hxy i hi
        rw [if_pos c2, if_pos hxy]
      · have c2 : ¬ ∀ i, i ∉ S → (e.symm (zS, fun i : {i // ¬ i ∈ S} => x i.1)) i = y i := by
          intro h; apply hxy; intro i hi; have := h i hi; rwa [hoff _ _ i hi] at this
        rw [if_neg c2, if_neg hxy, mul_zero]
    · intro zSc _ hne
      rw [hOX]
      have c1 : ¬ ∀ i, i ∉ S → x i = (e.symm (zS, zSc)) i := by
        intro h; apply hne; funext i
        have := h i.1 i.2
        rw [hoff _ _ i.1 i.2] at this
        exact this.symm
      rw [if_neg c1, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp only [hinner]
  by_cases hxy : ∀ i, i ∉ S → x i = y i
  · simp only [if_pos hxy, Matrix.mul_apply]
  · simp only [if_neg hxy, Finset.sum_const_zero]

lemma supp_comm {X Y : Op n} {S T : Set (Fin n)} (hX : IsSupportedOn X S) (hY : IsSupportedOn Y T)
    (hST : Disjoint S T) : X * Y = Y * X := by
  obtain ⟨OX, hOX⟩ := hX
  obtain ⟨OY, hOY⟩ := hY
  have hdis : ∀ i, i ∈ S → i ∉ T := fun i hS hT => Set.disjoint_left.mp hST hS hT
  ext x y
  rw [Matrix.mul_apply, Matrix.mul_apply]
  set z1 : Config n := fun i => if i ∈ S then y i else x i with hz1
  set z2 : Config n := fun i => if i ∈ T then y i else x i with hz2
  have hL : ∑ z, X x z * Y z y = X x z1 * Y z1 y := by
    apply Finset.sum_eq_single z1
    · intro z _ hz
      rw [hOX, hOY]
      by_cases c1 : ∀ i, i ∉ S → x i = z i
      · by_cases c2 : ∀ i, i ∉ T → z i = y i
        · exfalso; apply hz; funext i
          by_cases hi : i ∈ S
          · simp only [hz1, if_pos hi]; exact c2 i (hdis i hi)
          · simp only [hz1, if_neg hi]; exact (c1 i hi).symm
        · rw [if_neg c2, mul_zero]
      · rw [if_neg c1, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hR : ∑ z, Y x z * X z y = Y x z2 * X z2 y := by
    apply Finset.sum_eq_single z2
    · intro z _ hz
      rw [hOY, hOX]
      by_cases c1 : ∀ i, i ∉ T → x i = z i
      · by_cases c2 : ∀ i, i ∉ S → z i = y i
        · exfalso; apply hz; funext i
          by_cases hi : i ∈ T
          · simp only [hz2, if_pos hi]; exact c2 i (fun hs => hdis i hs hi)
          · simp only [hz2, if_neg hi]; exact (c1 i hi).symm
        · rw [if_neg c2, mul_zero]
      · rw [if_neg c1, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hL, hR, hOX, hOX, hOY, hOY]
  have a1 : ∀ i, i ∉ S → x i = z1 i := by intro i hi; simp [hz1, hi]
  have a2 : ∀ i, i ∉ T → x i = z2 i := by intro i hi; simp [hz2, hi]
  rw [if_pos a1, if_pos a2]
  have r1 : (fun i : ↥S => z1 i.1) = (fun i : ↥S => y i.1) := by
    funext i; simp [hz1, i.2]
  have r2 : (fun i : ↥T => z1 i.1) = (fun i : ↥T => x i.1) := by
    funext i
    have hnS : i.1 ∉ S := fun h => hdis i.1 h i.2
    simp [hz1, hnS]
  have r3 : (fun i : ↥T => z2 i.1) = (fun i : ↥T => y i.1) := by
    funext i; simp [hz2, i.2]
  have r4 : (fun i : ↥S => z2 i.1) = (fun i : ↥S => x i.1) := by
    funext i; simp [hz2, hdis i.1 i.2]
  rw [r1, r2, r3, r4]
  by_cases hc : ∀ i, i ∉ S → i ∉ T → x i = y i
  · have c1 : ∀ i, i ∉ T → z1 i = y i := by
      intro i hi
      by_cases his : i ∈ S
      · simp [hz1, his]
      · simp [hz1, his]; exact hc i his hi
    have c2 : ∀ i, i ∉ S → z2 i = y i := by
      intro i hi
      by_cases hit : i ∈ T
      · simp [hz2, hit]
      · simp [hz2, hit]; exact hc i hi hit
    rw [if_pos c1, if_pos c2]
    ring
  · have c1 : ¬ ∀ i, i ∉ T → z1 i = y i := by
      intro h; apply hc; intro i his hit
      have := h i hit; simpa [hz1, his] using this
    have c2 : ¬ ∀ i, i ∉ S → z2 i = y i := by
      intro h; apply hc; intro i his hit
      have := h i his; simpa [hz2, hit] using this
    rw [if_neg c1, if_neg c2, mul_zero, mul_zero]

lemma opNorm_mul_le (X Y : Op n) : opNorm (X * Y) ≤ opNorm X * opNorm Y := by
  unfold opNorm; rw [map_mul]; exact norm_mul_le _ _

lemma opNorm_sub_le (X Y : Op n) : opNorm (X - Y) ≤ opNorm X + opNorm Y := by
  unfold opNorm; rw [map_sub]; exact norm_sub_le _ _

lemma opNorm_nonneg (X : Op n) : 0 ≤ opNorm X := by unfold opNorm; exact norm_nonneg _

lemma opNorm_sum_le {ι : Type} (t : Finset ι) (X : ι → Op n) :
    opNorm (∑ i ∈ t, X i) ≤ ∑ i ∈ t, opNorm (X i) := by
  unfold opNorm; rw [map_sum]; exact norm_sum_le _ _

lemma comm_bound (A B : Op n) (hA : opNorm A ≤ 1) :
    opNorm (A * B - B * A) ≤ 2 * opNorm B := by
  have h1 := opNorm_sub_le (A * B) (B * A)
  have h2 := opNorm_mul_le A B
  have h3 := opNorm_mul_le B A
  have hB := opNorm_nonneg B
  have h4 : opNorm A * opNorm B ≤ opNorm B := by nlinarith [opNorm_nonneg A]
  have h5 : opNorm B * opNorm A ≤ opNorm B := by nlinarith [opNorm_nonneg A]
  linarith

end L85Aux

namespace L85Aux

lemma Icc_union (l j K : ℕ) (hj1 : 1 ≤ j) (hjl : j ≤ l) :
    Finset.Icc 1 l ∪ Finset.Icc j (j + K - 1) = Finset.Icc 1 (max l (j + K - 1)) := by
  ext m
  simp only [Finset.mem_union, Finset.mem_Icc]
  omega

lemma union_snoc (K s N' : ℕ) (e : Fin s → Fin N') (x : Fin N') :
    growthUnion K (fun r : Fin (s + 1) => ((Fin.snoc e x : Fin (s + 1) → Fin N') r).val + 1) =
      growthUnion K (fun r => (e r).val + 1) ∪ edgeSites K (x.val + 1) := by
  ext m
  simp only [growthUnion, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
  rw [Fin.exists_fin_succ']
  simp [Fin.snoc_castSucc, Fin.snoc_last]

end L85Aux

namespace L85Aux

lemma valid_snoc (K s N' : ℕ) (hs : 1 ≤ s) (hK : 1 ≤ K) (e : Fin s → Fin N') (x : Fin N') (l : ℕ)
    (he : IsValidGrowth K (fun r => (e r).val + 1))
    (hu : growthUnion K (fun r => (e r).val + 1) = Finset.Icc 1 l) (hx1 : x.val + 1 ≤ l) :
    IsValidGrowth K (fun r : Fin (s + 1) => ((Fin.snoc e x : Fin (s + 1) → Fin N') r).val + 1) := by
  obtain ⟨_, h0, hstep⟩ := he
  refine ⟨Nat.succ_pos s, ?_, ?_⟩
  · intro r hr
    have hr' : r = Fin.castSucc ⟨0, hs⟩ := Fin.ext (by simp [hr])
    subst hr'
    simp only [Fin.snoc_castSucc]
    exact h0 ⟨0, hs⟩ rfl
  · intro r hr
    induction r using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_last]
      refine ⟨x.val + 1, ?_⟩
      rw [Finset.mem_inter]
      constructor
      · simp only [edgeSites, Finset.mem_Icc]; omega
      · have hmem : x.val + 1 ∈ growthUnion K (fun r => (e r).val + 1) := by
          rw [hu]; simp only [Finset.mem_Icc]; omega
        simp only [growthUnion, Finset.mem_biUnion, Finset.mem_univ, true_and] at hmem
        obtain ⟨r', hr'⟩ := hmem
        rw [Finset.mem_biUnion]
        refine ⟨Fin.castSucc r', ?_, ?_⟩
        · simp [Fin.castSucc_lt_last]
        · simpa [Fin.snoc_castSucc] using hr'
    | cast r' =>
      simp only [Fin.snoc_castSucc]
      have hr' : 0 < r'.val := by simpa using hr
      obtain ⟨m, hm⟩ := hstep r' hr'
      refine ⟨m, ?_⟩
      rw [Finset.mem_inter] at hm ⊢
      refine ⟨hm.1, ?_⟩
      rw [Finset.mem_biUnion] at hm ⊢
      obtain ⟨r'', hr'', hm2⟩ := hm.2
      refine ⟨Fin.castSucc r'', ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr'' ⊢
        exact Fin.castSucc_lt_castSucc_iff.mpr hr''
      · simpa [Fin.snoc_castSucc] using hm2

end L85Aux

namespace L85Aux

lemma growth_inj (K n s ℓ : ℕ) (hK : 2 ≤ K) (hs : 1 ≤ s) (J : Finset ℕ)
    (hJ : J ⊆ Finset.Icc 1 (n + 1 - K)) :
    ∑ lam ∈ Finset.Icc 1 n, ∑ j ∈ J.filter (fun j => j ≤ lam ∧ max lam (j + K - 1) = ℓ),
      growthCount K n s lam ≤ growthCount K n (s + 1) ℓ := by
  by_cases hNK : n + 1 - K = 0
  · have hJe : J = ∅ := by
      ext j
      simp only [Finset.notMem_empty, iff_false]
      intro hj
      have := Finset.mem_Icc.mp (hJ hj)
      omega
    subst hJe
    simp
  have hpos : 0 < n + 1 - K := Nat.pos_of_ne_zero hNK
  let edge : ℕ → Fin (n + 1 - K) := fun j => ⟨(j - 1) % (n + 1 - K), Nat.mod_lt _ hpos⟩
  have hedge : ∀ j ∈ J, (edge j).val = j - 1 := by
    intro j hj
    have := Finset.mem_Icc.mp (hJ hj)
    show (j - 1) % (n + 1 - K) = j - 1
    exact Nat.mod_eq_of_lt (by omega)
  set U := (Finset.Icc 1 n).sigma (fun lam =>
    (J.filter (fun j => j ≤ lam ∧ max lam (j + K - 1) = ℓ)) ×ˢ growthSeqs K n s lam) with hU
  have hcard : U.card = ∑ lam ∈ Finset.Icc 1 n,
      ∑ j ∈ J.filter (fun j => j ≤ lam ∧ max lam (j + K - 1) = ℓ), growthCount K n s lam := by
    rw [hU, Finset.card_sigma]
    apply Finset.sum_congr rfl
    intro lam _
    rw [Finset.card_product, Finset.sum_const, smul_eq_mul]
    rfl
  rw [← hcard]
  unfold growthCount
  apply Finset.card_le_card_of_injOn
    (fun x => (Fin.snoc x.2.2 (edge x.2.1) : Fin (s + 1) → Fin (n + 1 - K)))
  · intro x hx
    rw [Finset.mem_coe, hU, Finset.mem_sigma, Finset.mem_product, Finset.mem_filter] at hx
    obtain ⟨hlam, ⟨hj, hjl, hmax⟩, he⟩ := hx
    unfold growthSeqs at he ⊢
    rw [Finset.mem_filter] at he
    rw [Finset.mem_coe, Finset.mem_filter]
    have hj1 := Finset.mem_Icc.mp (hJ hj)
    have hev := hedge _ hj
    refine ⟨Finset.mem_univ _, valid_snoc K s (n + 1 - K) hs (by omega) _ _ x.1 he.2.1 he.2.2
      (by rw [hev]; omega), ?_⟩
    rw [union_snoc, he.2.2, hev, show x.2.1 - 1 + 1 = x.2.1 by omega]
    rw [edgeSites, Icc_union _ _ _ (by omega) hjl, hmax]
  · intro x hx y hy hxy
    rw [Finset.mem_coe, hU, Finset.mem_sigma, Finset.mem_product, Finset.mem_filter] at hx hy
    obtain ⟨lam, j, e⟩ := x
    obtain ⟨lam', j', e'⟩ := y
    simp only at hxy hx hy
    have hee : e = e' := by
      have := congrArg Fin.init hxy
      simpa [Fin.init_snoc] using this
    have hjj : j = j' := by
      have := congrFun hxy (Fin.last s)
      simp only [Fin.snoc_last] at this
      have h1 := hedge j hx.2.1.1
      have h2 := hedge j' hy.2.1.1
      have h3 := congrArg Fin.val this
      have hj1 := (Finset.mem_Icc.mp (hJ hx.2.1.1)).1
      have hj1' := (Finset.mem_Icc.mp (hJ hy.2.1.1)).1
      omega
    have hll : lam = lam' := by
      have e1 := hx.2.2
      have e2 := hy.2.2
      unfold growthSeqs at e1 e2
      rw [Finset.mem_filter] at e1 e2
      have u1 := e1.2.2
      have u2 := e2.2.2
      rw [hee] at u1
      rw [u1] at u2
      have hl1 := (Finset.mem_Icc.mp hx.1).1
      have hl2 := (Finset.mem_Icc.mp hy.1).1
      have m1 : lam ∈ Finset.Icc 1 lam' := by rw [← u2]; simp; omega
      have m2 : lam' ∈ Finset.Icc 1 lam := by rw [u2]; simp; omega
      simp at m1 m2
      omega
    subst hee hjj hll
    rfl

end L85Aux

/-- **Lemma 8.5 (Locality of nested commutators).** arXiv:2602.13386v2, Lemma 8.5, p. 22.

Let `H` be a geometrically `K`-local Hamiltonian on `n ≥ 1` qubits and let `H_J = ∑_{j ∈ J} H_j`
be the sum of any subfamily `J` of its terms (`J` = all terms gives `H`; `J` = all terms but
`H₁` gives `H - H₁`). Suppose, for a fixed `t ≥ 1`, `A_t = ∑_{λ=1}^n A_{t,λ}` with
`supp(A_{t,λ}) ⊆ [λ]` and `‖A_{t,λ}‖ ≤ a_t P_{t,λ}`, where `a_t ≥ 0`. Then for every integer
`τ ≥ 0`, `[H_J, A_t]_τ = ∑_{ℓ=1}^n B_{t,τ,ℓ}` with `supp(B_{t,τ,ℓ}) ⊆ [ℓ]` and
`‖B_{t,τ,ℓ}‖ ≤ a_t 2^τ P_{t+τ,ℓ}`. -/
theorem solution (n K : ℕ) (hn : 1 ≤ n) (H : KLocalLine n K) (J : Finset ℕ)
    (hJ : J ⊆ Finset.Icc 1 (n + 1 - K)) (t : ℕ) (ht : 1 ≤ t) (a : ℝ) (ha : 0 ≤ a)
    (A : ℕ → Op n)
    (hA : ∀ lam ∈ Finset.Icc 1 n,
      IsSupportedOn (A lam) (prefixSet n lam) ∧ opNorm (A lam) ≤ a * (growthCount K n t lam : ℝ)) :
    ∀ τ : ℕ, ∃ B : ℕ → Op n,
      nestedComm (∑ j ∈ J, H.term j) (∑ lam ∈ Finset.Icc 1 n, A lam) τ =
          ∑ ℓ ∈ Finset.Icc 1 n, B ℓ ∧
        ∀ ℓ ∈ Finset.Icc 1 n, IsSupportedOn (B ℓ) (prefixSet n ℓ) ∧
          opNorm (B ℓ) ≤ a * 2 ^ τ * (growthCount K n (t + τ) ℓ : ℝ) := by
  intro τ
  induction τ with
  | zero =>
    refine ⟨A, rfl, fun ℓ hℓ => ⟨(hA ℓ hℓ).1, ?_⟩⟩
    simpa using (hA ℓ hℓ).2
  | succ τ ih =>
    obtain ⟨B, hBeq, hB⟩ := ih
    have hK : 2 ≤ K := H.two_le
    -- the commutator pieces
    set C : ℕ → ℕ → Op n := fun lam j => H.term j * B lam - B lam * H.term j with hC
    have hvan : ∀ lam ∈ Finset.Icc 1 n, ∀ j ∈ J, ¬ j ≤ lam → C lam j = 0 := by
      intro lam hlam j hj hjl
      simp only [hC]
      rw [sub_eq_zero]
      apply L85Aux.supp_comm (H.supported j (hJ hj)) (hB lam hlam).1
      rw [Set.disjoint_left]
      intro i hi1 hi2
      simp only [siteSet, prefixSet, Set.mem_setOf_eq] at hi1 hi2
      omega
    refine ⟨fun ℓ => ∑ lam ∈ Finset.Icc 1 n,
      ∑ j ∈ J.filter (fun j => j ≤ lam ∧ max lam (j + K - 1) = ℓ), C lam j, ?_, ?_⟩
    · show (∑ j ∈ J, H.term j) * nestedComm (∑ j ∈ J, H.term j) (∑ lam ∈ Finset.Icc 1 n, A lam) τ -
          nestedComm (∑ j ∈ J, H.term j) (∑ lam ∈ Finset.Icc 1 n, A lam) τ * (∑ j ∈ J, H.term j) = _
      rw [hBeq]
      have h1 : (∑ j ∈ J, H.term j) * (∑ ℓ ∈ Finset.Icc 1 n, B ℓ) -
          (∑ ℓ ∈ Finset.Icc 1 n, B ℓ) * (∑ j ∈ J, H.term j) =
          ∑ lam ∈ Finset.Icc 1 n, ∑ j ∈ J, C lam j := by
        simp only [hC, Finset.sum_sub_distrib]
        rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm (s := J) (t := Finset.Icc 1 n)]
      rw [h1]
      -- regroup by the new support
      rw [Finset.sum_comm (s := Finset.Icc 1 n) (t := Finset.Icc 1 n)]
      apply Finset.sum_congr rfl
      intro lam hlam
      rw [Finset.sum_comm' (t' := J) (s' := fun j => Finset.Icc 1 n |>.filter
        (fun ℓ => j ≤ lam ∧ max lam (j + K - 1) = ℓ))]
      · apply Finset.sum_congr rfl
        intro j hj
        by_cases hjl : j ≤ lam
        · have hm : max lam (j + K - 1) ∈ Finset.Icc 1 n := by
            have := Finset.mem_Icc.mp (hJ hj)
            have := Finset.mem_Icc.mp hlam
            simp only [Finset.mem_Icc]
            omega
          rw [Finset.sum_eq_single (max lam (j + K - 1))]
          · intro ℓ hℓ hne
            simp only [Finset.mem_filter] at hℓ
            exact absurd hℓ.2.2.symm hne
          · intro hn'
            exfalso; apply hn'
            rw [Finset.mem_filter]
            exact ⟨hm, hjl, rfl⟩
        · rw [hvan lam hlam j hj hjl]
          simp
      · intro j ℓ
        simp only [Finset.mem_filter]
        tauto
    · intro ℓ hℓ
      constructor
      · apply L85Aux.supp_sum
        intro lam hlam
        apply L85Aux.supp_sum
        intro j hj
        simp only [Finset.mem_filter] at hj
        obtain ⟨hjJ, hjl, hmax⟩ := hj
        have hj1 := Finset.mem_Icc.mp (hJ hjJ)
        have hHs : IsSupportedOn (H.term j) (prefixSet n ℓ) := by
          apply L85Aux.supp_mono (H.supported j (hJ hjJ))
          intro i hi
          simp only [siteSet, prefixSet, Set.mem_setOf_eq] at hi ⊢
          omega
        have hBs : IsSupportedOn (B lam) (prefixSet n ℓ) := by
          apply L85Aux.supp_mono (hB lam hlam).1
          intro i hi
          simp only [siteSet, prefixSet, Set.mem_setOf_eq] at hi ⊢
          omega
        exact L85Aux.supp_sub (L85Aux.supp_mul hHs hBs) (L85Aux.supp_mul hBs hHs)
      · have hg := L85Aux.growth_inj K n (t + τ) ℓ hK (by omega) J hJ
        calc opNorm (∑ lam ∈ Finset.Icc 1 n,
              ∑ j ∈ J.filter (fun j => j ≤ lam ∧ max lam (j + K - 1) = ℓ), C lam j)
            ≤ ∑ lam ∈ Finset.Icc 1 n,
              ∑ j ∈ J.filter (fun j => j ≤ lam ∧ max lam (j + K - 1) = ℓ), opNorm (C lam j) := by
              refine le_trans (L85Aux.opNorm_sum_le _ _) (Finset.sum_le_sum (fun lam _ => ?_))
              exact L85Aux.opNorm_sum_le _ _
          _ ≤ ∑ lam ∈ Finset.Icc 1 n,
              ∑ j ∈ J.filter (fun j => j ≤ lam ∧ max lam (j + K - 1) = ℓ),
                2 * (a * 2 ^ τ * (growthCount K n (t + τ) lam : ℝ)) := by
              apply Finset.sum_le_sum; intro lam hlam
              apply Finset.sum_le_sum; intro j hj
              simp only [Finset.mem_filter] at hj
              have h1 := L85Aux.comm_bound (H.term j) (B lam) (H.norm_le j (hJ hj.1))
              have h2 := (hB lam hlam).2
              simp only [hC]
              linarith
          _ = a * 2 ^ (τ + 1) * ((∑ lam ∈ Finset.Icc 1 n,
              ∑ j ∈ J.filter (fun j => j ≤ lam ∧ max lam (j + K - 1) = ℓ),
                growthCount K n (t + τ) lam : ℕ) : ℝ) := by
              push_cast
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl; intro lam _
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl; intro j _
              ring
          _ ≤ a * 2 ^ (τ + 1) * (growthCount K n (t + (τ + 1)) ℓ : ℝ) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              exact_mod_cast hg
