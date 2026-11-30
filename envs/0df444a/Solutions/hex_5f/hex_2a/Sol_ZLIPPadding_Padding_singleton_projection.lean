-- Prove2me | solution 1 for ZLIPPadding.Padding.singleton_projection
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T07:33:26.347337+00:00
-- url     : https://prove2.me/submissions/ec49dfbf-977e-4c48-ac3b-19d860d321d8

import Definitions.hex_04.hex_2b.Def_ZLIPPadding_Padding_Laws

set_option autoImplicit false

open ZLIPPadding.Padding
open scoped ENNReal

namespace F1SP

abbrev Grp (N : ℕ) := Equiv.Perm (Fin N) × (Fin N → Bool)

def act {N : ℕ} (g : Grp N) (z : ZVec N) : ZVec N := signedAction g.1 g.2 z

def comp {N : ℕ} (g h : Grp N) : Grp N := (h.1 * g.1, fun i => xor (g.2 i) (h.2 (g.1 i)))

lemma sgn_mul (x y : Bool) :
    ((if x then (-1 : ℤ) else 1) * (if y then -1 else 1)) = if xor x y then -1 else 1 := by
  cases x <;> cases y <;> simp

lemma act_act {N : ℕ} (g h : Grp N) (z : ZVec N) : act g (act h z) = act (comp g h) z := by
  funext i
  simp only [act, signedAction, comp, Equiv.Perm.mul_apply]
  rw [← mul_assoc, sgn_mul]
  congr 1

lemma act_injective {N : ℕ} (g : Grp N) : Function.Injective (act g) := by
  intro w w' h
  funext j
  have := congrFun h (g.1.symm j)
  simp only [act, signedAction, Equiv.apply_symm_apply] at this
  split_ifs at this <;> linarith

lemma comp_left_injective {N : ℕ} (h : Grp N) : Function.Injective (fun g : Grp N => comp g h) := by
  intro g g' hg
  simp only [comp, Prod.mk.injEq] at hg
  obtain ⟨h1, h2⟩ := hg
  have e1 : g.1 = g'.1 := mul_left_cancel h1
  refine Prod.ext e1 ?_
  funext i
  have := congrFun h2 i
  rw [e1] at this
  revert this
  cases g.2 i <;> cases g'.2 i <;> simp

lemma comp_left_bijective {N : ℕ} (h : Grp N) : Function.Bijective (fun g : Grp N => comp g h) :=
  (comp_left_injective h).bijective_of_finite

/-- the finite orbit -/
noncomputable def orbF {N : ℕ} (a : ZVec N) : Finset (ZVec N) :=
  Finset.univ.image (fun g : Grp N => act g a)

lemma mem_orbF {N : ℕ} (a z : ZVec N) : z ∈ orbF a ↔ z ∈ signedOrbit a := by
  simp only [orbF, Finset.mem_image, Finset.mem_univ, true_and, signedOrbit, Set.mem_ofPred_eq, act]
  constructor
  · rintro ⟨g, rfl⟩; exact ⟨g.1, g.2, rfl⟩
  · rintro ⟨p, s, rfl⟩; exact ⟨(p, s), rfl⟩

lemma act_mem_orbF {N : ℕ} (a z : ZVec N) (g : Grp N) (hz : z ∈ orbF a) : act g z ∈ orbF a := by
  simp only [orbF, Finset.mem_image, Finset.mem_univ, true_and] at hz ⊢
  obtain ⟨h, rfl⟩ := hz
  exact ⟨comp g h, (act_act g h a).symm⟩

lemma image_act_orbF {N : ℕ} (a : ZVec N) (g : Grp N) : (orbF a).image (act g) = orbF a := by
  apply Finset.eq_of_subset_of_card_le
  · intro w hw
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hw
    exact act_mem_orbF a z g hz
  · rw [Finset.card_image_of_injective _ (act_injective g)]

lemma sum_orbF_act {N : ℕ} (a : ZVec N) (g : Grp N) (f : ZVec N → ℝ≥0∞) :
    ∑ z ∈ orbF a, f (act g z) = ∑ z ∈ orbF a, f z := by
  conv_rhs => rw [← image_act_orbF a g]
  rw [Finset.sum_image (fun x _ y _ h => act_injective g h)]

lemma inv_apply {N : ℕ} (μ : PMF (ZVec N)) (hinv : SignedInvariant μ) (g : Grp N) (z : ZVec N) :
    μ (act g z) = μ z := by
  have h : μ.map (act g) = μ := hinv g.1 g.2
  have : (μ.map (act g)) (act g z) = μ z := by
    rw [PMF.map_apply]
    rw [tsum_eq_single z]
    · simp
    · intro w hw
      rw [if_neg]
      intro he; exact hw ((act_injective g) he).symm
  rw [h] at this
  exact this

/-- count of group elements sending z into E -/
def cnt {N : ℕ} (E : Set (ZVec N)) [DecidablePred (· ∈ E)] (z : ZVec N) : ℕ :=
  (Finset.univ.filter (fun g : Grp N => act g z ∈ E)).card

lemma cnt_act {N : ℕ} (E : Set (ZVec N)) [DecidablePred (· ∈ E)] (a : ZVec N) (h : Grp N) :
    cnt E (act h a) = cnt E a := by
  unfold cnt
  apply Finset.card_nbij (fun g => comp g h)
  · intro g hg
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hg ⊢
    rwa [← act_act]
  · intro g _ g' _ hgg; exact comp_left_injective h hgg
  · intro g' hg'
    obtain ⟨g, rfl⟩ := (comp_left_bijective h).2 g'
    refine ⟨g, ?_, rfl⟩
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hg' ⊢
    rwa [act_act]

lemma cnt_orb {N : ℕ} (E : Set (ZVec N)) [DecidablePred (· ∈ E)] (a z : ZVec N) (hz : z ∈ orbF a) :
    cnt E z = cnt E a := by
  simp only [orbF, Finset.mem_image, Finset.mem_univ, true_and] at hz
  obtain ⟨h, rfl⟩ := hz
  exact cnt_act E a h

/-- averaging identity -/
lemma average {N : ℕ} (μ : PMF (ZVec N)) (hinv : SignedInvariant μ) (E : Set (ZVec N))
    [DecidablePred (· ∈ E)] (a : ZVec N) :
    (Fintype.card (Grp N) : ℝ≥0∞) * ∑ z ∈ orbF a, (if z ∈ E then μ z else 0) =
      (cnt E a : ℝ≥0∞) * ∑ z ∈ orbF a, μ z := by
  have step : ∀ g : Grp N, ∑ z ∈ orbF a, (if z ∈ E then μ z else 0) =
      ∑ z ∈ orbF a, (if act g z ∈ E then μ z else 0) := by
    intro g
    rw [← sum_orbF_act a g (fun z => if z ∈ E then μ z else 0)]
    apply Finset.sum_congr rfl
    intro z _
    simp only [inv_apply μ hinv]
  calc (Fintype.card (Grp N) : ℝ≥0∞) * ∑ z ∈ orbF a, (if z ∈ E then μ z else 0)
      = ∑ g : Grp N, ∑ z ∈ orbF a, (if z ∈ E then μ z else 0) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = ∑ g : Grp N, ∑ z ∈ orbF a, (if act g z ∈ E then μ z else 0) :=
        Finset.sum_congr rfl (fun g _ => step g)
    _ = ∑ z ∈ orbF a, ∑ g : Grp N, (if act g z ∈ E then μ z else 0) := Finset.sum_comm
    _ = ∑ z ∈ orbF a, (cnt E a : ℝ≥0∞) * μ z := by
        apply Finset.sum_congr rfl
        intro z hz
        rw [← cnt_orb E a z hz]
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        rfl
    _ = _ := by rw [Finset.mul_sum]

end F1SP
namespace F1SP

/-- preimage of S under the permutation -/
def fq {N : ℕ} (S : Finset (Fin N)) (q : Equiv.Perm (Fin N)) : Finset (Fin N) :=
  Finset.univ.filter (fun i => q i ∈ S)

lemma fq_mul {N : ℕ} (S : Finset (Fin N)) (q σ : Equiv.Perm (Fin N)) :
    fq S (q * σ) = (fq S q).map σ.symm.toEmbedding := by
  ext i
  rw [Finset.mem_map_equiv]
  unfold fq
  rw [Finset.mem_filter, Finset.mem_filter]
  simp

lemma card_fq {N : ℕ} (S : Finset (Fin N)) (q : Equiv.Perm (Fin N)) : (fq S q).card = S.card := by
  have : fq S q = S.map q.symm.toEmbedding := by
    ext i; simp [fq, Finset.mem_map_equiv]
  rw [this, Finset.card_map]

noncomputable def fib {N : ℕ} (S T : Finset (Fin N)) : ℕ :=
  (Finset.univ.filter (fun q : Equiv.Perm (Fin N) => fq S q = T)).card

lemma fib_le {N : ℕ} (S T T' : Finset (Fin N)) (h : T.card = T'.card) : fib S T ≤ fib S T' := by
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_map_finset_eq T' T h.symm
  unfold fib
  apply Finset.card_le_card_of_injOn (fun q => q * σ)
  · intro q hq
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hq ⊢
    rw [fq_mul, hq, ← hσ, Finset.map_map]
    ext x; simp
  · intro q _ q' _ hqq
    exact mul_right_cancel hqq

lemma fib_eq {N : ℕ} (S T T' : Finset (Fin N)) (h : T.card = T'.card) : fib S T = fib S T' :=
  le_antisymm (fib_le S T T' h) (fib_le S T' T h.symm)

lemma count_perm {N : ℕ} (S : Finset (Fin N)) (P : Finset (Fin N) → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun q : Equiv.Perm (Fin N) => P (fq S q))).card =
      ((Finset.univ.powersetCard S.card).filter P).card * fib S S := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fq S) (t := (Finset.univ.powersetCard S.card).filter P)]
  · rw [Finset.card_eq_sum_ones ((Finset.univ.powersetCard S.card).filter P), Finset.sum_mul, one_mul]
    apply Finset.sum_congr rfl
    intro T hT
    simp only [Finset.mem_filter, Finset.mem_powersetCard] at hT
    rw [fib_eq S S T hT.1.2.symm]
    unfold fib
    congr 1
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨h ▸ hT.2, h⟩
  · intro q hq
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hq
    simp only [Finset.coe_filter, Finset.mem_powersetCard, Set.mem_ofPred_eq]
    exact ⟨⟨Finset.subset_univ _, card_fq S q⟩, hq⟩

/-- k-subsets meeting the first n coordinates in exactly one point -/
lemma count_sets (n N k : ℕ) (hnN : n ≤ N) (hk : 1 ≤ k) :
    ((Finset.univ.powersetCard k : Finset (Finset (Fin N))).filter
      (fun T => (T.filter (fun i : Fin N => i.val < n)).card = 1)).card =
      n * Nat.choose (N - n) (k - 1) := by
  classical
  set L : Finset (Fin N) := Finset.univ.filter (fun i : Fin N => i.val < n) with hL
  have hLc : L.card = n := by
    rw [hL]
    have : (Finset.univ.filter (fun i : Fin N => i.val < n)) = (Finset.range n).attachFin
        (fun m hm => by simp at hm; omega) := by
      ext i; simp
    rw [this, Finset.card_attachFin, Finset.card_range]
  have hLcc : Lᶜ.card = N - n := by
    rw [Finset.card_compl, hLc, Fintype.card_fin]
  rw [show n * (N-n).choose (k-1) = L.card * (Lᶜ.powersetCard (k-1)).card by
    rw [Finset.card_powersetCard, hLc, hLcc], ← Finset.card_product]
  symm
  apply Finset.card_nbij (fun p : Fin N × Finset (Fin N) => insert p.1 p.2)
  · intro p hp
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_powersetCard] at hp
    obtain ⟨h1, h2, h3⟩ := hp
    have hpn : p.1 ∉ p.2 := fun hm => by
      have := h2 hm; simp [hL] at this h1; omega
    simp only [Finset.coe_filter, Finset.mem_powersetCard, Set.mem_ofPred_eq]
    refine ⟨⟨Finset.subset_univ _, ?_⟩, ?_⟩
    · rw [Finset.card_insert_of_notMem hpn, h3]; omega
    · rw [Finset.filter_insert]
      have hp1 : p.1.val < n := by simpa [hL] using h1
      rw [if_pos hp1]
      have : p.2.filter (fun i : Fin N => i.val < n) = ∅ := by
        ext i; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hi; have := h2 hi; simpa [hL] using this
      rw [this]; simp
  · intro p hp p' hp' he
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_powersetCard] at hp hp'
    simp only at he
    have key : ∀ q : Fin N × Finset (Fin N), q.1 ∈ L → q.2 ⊆ Lᶜ →
        (insert q.1 q.2).filter (fun i : Fin N => i.val < n) = {q.1} ∧
        (insert q.1 q.2).filter (fun i : Fin N => ¬ i.val < n) = q.2 := by
      intro q h1 h2
      constructor
      · ext i
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨h | h, hi⟩
          · exact h
          · have := h2 h; simp [hL] at this; omega
        · rintro rfl; exact ⟨Or.inl rfl, by simpa [hL] using h1⟩
      · ext i
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨h | h, hi⟩
          · subst h; simp [hL] at h1; omega
          · exact h
        · intro h; refine ⟨Or.inr h, ?_⟩; have := h2 h; simpa [hL] using this
    have e1 := key p hp.1 hp.2.1
    have e2 := key p' hp'.1 hp'.2.1
    rw [he] at e1
    have a1 : p.1 = p'.1 := by
      have := e1.1.symm.trans e2.1
      exact Finset.singleton_injective this
    have a2 : p.2 = p'.2 := e1.2.symm.trans e2.2
    exact Prod.ext a1 a2
  · intro T hT
    simp only [Finset.coe_filter, Finset.mem_powersetCard, Set.mem_ofPred_eq] at hT
    obtain ⟨⟨_, hTk⟩, hT1⟩ := hT
    obtain ⟨i, hi⟩ := Finset.card_eq_one.1 hT1
    have hiT : i ∈ T ∧ i.val < n := by
      have : i ∈ T.filter (fun i : Fin N => i.val < n) := by rw [hi]; simp
      simpa using this
    refine ⟨(i, T.filter (fun j : Fin N => ¬ j.val < n)), ?_, ?_⟩
    · simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_powersetCard]
      refine ⟨by simp [hL, hiT.2], ?_, ?_⟩
      · intro j hj; simp only [Finset.mem_filter] at hj; simp [hL]; omega
      · have hsplit := Finset.card_filter_add_card_filter_not
          (s := T) (fun j : Fin N => j.val < n)
        rw [hT1, hTk] at hsplit; omega
    · simp only
      ext j
      simp only [Finset.mem_insert, Finset.mem_filter]
      constructor
      · rintro (rfl | ⟨h, _⟩)
        · exact hiT.1
        · exact h
      · intro hj
        by_cases hjn : j.val < n
        · left
          have : j ∈ T.filter (fun i : Fin N => i.val < n) := by simp [hj, hjn]
          rw [hi] at this; simpa using this
        · right; exact ⟨hj, hjn⟩

end F1SP

namespace F1SP

lemma choose_ineq (a d j : ℕ) (hd : d ≤ a) :
    a * Nat.choose a j ≤ a * Nat.choose (a - d) j + d * j * Nat.choose a j := by
  induction d with
  | zero => simp
  | succ d ih =>
    have ih := ih (by omega)
    rcases Nat.eq_zero_or_pos j with hj | hj
    · subst hj; simp
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    have hpas : Nat.choose (a' + 1 - d) (j' + 1) =
        Nat.choose (a' + 1 - (d + 1)) (j' + 1) + Nat.choose (a' + 1 - (d + 1)) j' := by
      have : a' + 1 - d = (a' + 1 - (d + 1)) + 1 := by omega
      rw [this, Nat.choose_succ_succ', add_comm]
    have hmono : Nat.choose (a' + 1 - (d + 1)) j' ≤ Nat.choose a' j' :=
      Nat.choose_le_choose _ (by omega)
    have hid : (a' + 1) * Nat.choose a' j' = Nat.choose (a' + 1) (j' + 1) * (j' + 1) :=
      Nat.add_one_mul_choose_eq a' j'
    have h3 : (a' + 1) * Nat.choose (a' + 1 - (d + 1)) j' ≤ (j' + 1) * Nat.choose (a' + 1) (j' + 1) := by
      calc (a' + 1) * Nat.choose (a' + 1 - (d + 1)) j' ≤ (a' + 1) * Nat.choose a' j' :=
            Nat.mul_le_mul_left _ hmono
        _ = _ := by rw [hid, mul_comm]
    rw [hpas] at ih
    nlinarith [ih, h3]

lemma sumsq_ge_support {N : ℕ} (z : ZVec N) : (supportSize z : ℤ) ≤ ∑ j, z j * z j := by
  unfold supportSize
  rw [Finset.card_filter]
  push_cast
  apply Finset.sum_le_sum
  intro j _
  split_ifs with h
  · have : 0 < z j * z j := mul_self_pos.2 h
    omega
  · exact mul_self_nonneg _

lemma mass_orbit_eq {N : ℕ} (μ : PMF (ZVec N)) (a : ZVec N) (E : Set (ZVec N)) [DecidablePred (· ∈ E)] :
    mass μ {z | z ∈ signedOrbit a ∧ z ∈ E} = ∑ z ∈ orbF a, (if z ∈ E then μ z else 0) := by
  classical
  unfold mass
  rw [tsum_eq_sum (s := orbF a)]
  · apply Finset.sum_congr rfl
    intro z hz
    have hz' := (mem_orbF a z).1 hz
    by_cases hE : z ∈ E
    · rw [if_pos ⟨hz', hE⟩, if_pos hE]
    · rw [if_neg (fun h => hE h.2), if_neg hE]
  · intro z hz
    rw [if_neg]
    intro h; exact hz ((mem_orbF a z).2 h.1)

lemma mass_orbit_eq' {N : ℕ} (μ : PMF (ZVec N)) (a : ZVec N) :
    mass μ (signedOrbit a) = ∑ z ∈ orbF a, μ z := by
  classical
  have := mass_orbit_eq μ a Set.univ
  simp only [Set.mem_univ, and_true, if_true] at this
  exact this

end F1SP

namespace F1SP

lemma act_ne_zero_iff {N : ℕ} (g : Grp N) (a : ZVec N) (i : Fin N) :
    act g a i ≠ 0 ↔ g.1 i ∈ Finset.univ.filter (fun j => a j ≠ 0) := by
  simp only [act, signedAction, Finset.mem_filter, Finset.mem_univ, true_and]
  split_ifs <;> simp

lemma supportSize_act {N : ℕ} (g : Grp N) (a : ZVec N) : supportSize (act g a) = supportSize a := by
  unfold supportSize
  have : (Finset.univ.filter fun i => act g a i ≠ 0) = fq (Finset.univ.filter (fun j => a j ≠ 0)) g.1 := by
    ext i; rw [Finset.mem_filter, act_ne_zero_iff]; simp [fq]
  rw [this, card_fq]

lemma retained_act {N : ℕ} (n : ℕ) (g : Grp N) (a : ZVec N) :
    retainedSize n (act g a) =
      ((fq (Finset.univ.filter (fun j => a j ≠ 0)) g.1).filter (fun i : Fin N => i.val < n)).card := by
  unfold retainedSize
  congr 1
  ext i
  rw [Finset.mem_filter, Finset.mem_filter, act_ne_zero_iff]
  simp [fq]; tauto

lemma aux_h4 (n k N γ : ℝ) (hN : 0 < N) (hn : 0 ≤ n) (hk : k ≤ γ^2) (hpad : n*γ^2/N ≤ 1/4) :
    4*n*k ≤ N := by
  rw [div_le_iff₀ hN] at hpad
  nlinarith [mul_le_mul_of_nonneg_left hk hn]

lemma aux_ratio (a X Y D : ℝ) (h : a*Y ≤ a*X + D*Y) (hD : 4*D ≤ a) (ha : 0 < a) (hY : 0 ≤ Y) :
    3*Y ≤ 4*X := by
  nlinarith [mul_le_mul_of_nonneg_right hD hY]

lemma aux_last (n k N : ℝ) (hk : 1 ≤ k) (hn : 0 ≤ n) (hN : 0 < N) :
    3*n*k/(4*N) ≥ 3*n/(4*N) := by
  have : (0 : ℝ) < 4 * N := by positivity
  rw [ge_iff_le, div_le_div_iff_of_pos_right this]
  nlinarith

lemma aux_D (n k N : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) (h : 4*n*k ≤ N) :
    4*((n-1)*(k-1)) ≤ N-1 ∧ 4 ≤ N := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n-1, by omega⟩
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k-1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have : 4 * (n' * k') + 4 * n' + 4 * k' + 4 ≤ N := by nlinarith [h]
  omega

end F1SP

open F1SP in
theorem solution (n N : ℕ) (hn : 0 < n) (hnN : n ≤ N)
    (γ : ℝ) (hγ : 1 ≤ γ) (μ : PMF (ZVec N))
    (hinv : SignedInvariant μ)
    (hbound : ∀ z, μ z ≠ 0 → z ≠ 0 ∧ (qnorm (1 : ZMat N) z : ℝ) ≤ γ^2)
    (a : ZVec N) (horbit : mass μ (signedOrbit a) ≠ 0) :
    let k := supportSize a
    let p := prob μ ({z | z ∈ signedOrbit a ∧ retainedSize n z = 1}) /
      prob μ (signedOrbit a)
    (1 ≤ k ∧ (k : ℝ) ≤ γ^2) ∧
    p = (n : ℝ) * (Nat.choose (N-n) (k-1) : ℝ) / (Nat.choose N k : ℝ) ∧
    p = ((n : ℝ)*k/N) *
      ((Nat.choose (N-n) (k-1) : ℝ) / (Nat.choose (N-1) (k-1) : ℝ)) ∧
    ((n : ℝ)*γ^2/N ≤ 1/4 →
      p ≥ 3*(n : ℝ)*k/(4*N) ∧ 3*(n : ℝ)*k/(4*N) ≥ 3*(n : ℝ)/(4*N)) := by
  classical
  intro k p
  set S : Finset (Fin N) := Finset.univ.filter (fun j => a j ≠ 0) with hS
  have hkS : k = S.card := rfl
  have hkN : k ≤ N := by
    rw [hkS]; exact (Finset.card_le_univ S).trans (by simp)
  -- the orbit has a point of positive mass
  rw [mass_orbit_eq'] at horbit
  obtain ⟨z, hzO, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero horbit
  obtain ⟨hz0, hzq⟩ := hbound z hz
  obtain ⟨g0, rfl⟩ : ∃ g0 : Grp N, act g0 a = z := by
    simpa [orbF] using hzO
  have hsz : supportSize (act g0 a) = k := supportSize_act g0 a
  have hq : (qnorm (1 : ZMat N) (act g0 a) : ℤ) = ∑ j, act g0 a j * act g0 a j := by
    simp [qnorm]
  have hk1 : 1 ≤ k := by
    rw [← hsz]
    unfold supportSize
    rw [Nat.one_le_iff_ne_zero, Ne, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro h; apply hz0; funext i; by_contra hi; exact h (Finset.mem_univ i) hi
  have hkγ : (k : ℝ) ≤ γ ^ 2 := by
    have h1 := sumsq_ge_support (act g0 a)
    rw [hsz, ← hq] at h1
    have h2 : ((k : ℤ) : ℝ) ≤ ((qnorm (1 : ZMat N) (act g0 a) : ℤ) : ℝ) := by exact_mod_cast h1
    push_cast at h2
    linarith
  -- probability as a ratio of counts
  set E : Set (ZVec N) := {z | retainedSize n z = 1} with hE
  have hW : mass μ {z | z ∈ signedOrbit a ∧ retainedSize n z = 1} =
      ∑ z ∈ orbF a, (if z ∈ E then μ z else 0) := mass_orbit_eq μ a E
  have hM : mass μ (signedOrbit a) = ∑ z ∈ orbF a, μ z := mass_orbit_eq' μ a
  have havg := average μ hinv E a
  set W := ∑ z ∈ orbF a, (if z ∈ E then μ z else 0) with hWdef
  set M := ∑ z ∈ orbF a, μ z with hMdef
  have hMtop : M ≠ ⊤ := ENNReal.sum_ne_top.2 (fun z _ => PMF.apply_ne_top μ z)
  have hWtop : W ≠ ⊤ := ENNReal.sum_ne_top.2 (fun z _ => by split_ifs; exact PMF.apply_ne_top μ z; simp)
  have hMpos : 0 < M.toReal := ENNReal.toReal_pos horbit hMtop
  have hreal : (Fintype.card (Grp N) : ℝ) * W.toReal = (cnt E a : ℝ) * M.toReal := by
    have := congrArg ENNReal.toReal havg
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul] at this
    simpa using this
  -- count
  have hcnt : cnt E a = ((Finset.univ.filter (fun q : Equiv.Perm (Fin N) =>
      ((fq S q).filter (fun i : Fin N => i.val < n)).card = 1)).card) * 2 ^ N := by
    unfold cnt
    have : (Finset.univ.filter (fun g : Grp N => act g a ∈ E)) =
        (Finset.univ.filter (fun q : Equiv.Perm (Fin N) =>
          ((fq S q).filter (fun i : Fin N => i.val < n)).card = 1)) ×ˢ
          (Finset.univ : Finset (Fin N → Bool)) := by
      ext g
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, and_true, hE,
        Set.mem_ofPred_eq]
      rw [retained_act]
    rw [this, Finset.card_product]
    simp
  have hcount := count_perm S (fun T => (T.filter (fun i : Fin N => i.val < n)).card = 1)
  rw [← hkS, count_sets n N k hnN hk1] at hcount
  have hall := count_perm S (fun _ => True)
  rw [Finset.filter_true_of_mem (fun _ _ => trivial), Finset.filter_true_of_mem (fun _ _ => trivial),
    Finset.card_univ, Fintype.card_perm, Fintype.card_fin, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin] at hall
  rw [← hkS] at hall
  have hgrp : Fintype.card (Grp N) = Nat.factorial N * 2 ^ N := by
    simp [Grp, Fintype.card_prod, Fintype.card_perm]
  set m := fib S S with hm
  have hmpos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h, mul_zero] at hall; exact absurd hall (Nat.factorial_ne_zero N)
    · exact h
  have hCNk : 0 < Nat.choose N k := Nat.choose_pos hkN
  have hp_eq : p = (n : ℝ) * (Nat.choose (N-n) (k-1) : ℝ) / (Nat.choose N k : ℝ) := by
    show (mass μ _).toReal / (mass μ _).toReal = _
    rw [hW, hM]
    rw [hcnt, hcount, hgrp, hall] at hreal
    push_cast at hreal
    have hmR : (0 : ℝ) < m := by exact_mod_cast hmpos
    have hCR : (0 : ℝ) < Nat.choose N k := by exact_mod_cast hCNk
    have h2 : (0 : ℝ) < 2 ^ N := by positivity
    rw [div_eq_div_iff hMpos.ne' hCR.ne']
    have hpos : (0 : ℝ) < m * 2 ^ N := by positivity
    apply mul_right_cancel₀ hpos.ne'
    linear_combination hreal
  -- second formula
  have hNpos : 0 < N := lt_of_lt_of_le hn hnN
  have hident : (N : ℝ) * (Nat.choose (N-1) (k-1) : ℝ) = (Nat.choose N k : ℝ) * k := by
    have := Nat.add_one_mul_choose_eq (N-1) (k-1)
    rw [Nat.sub_add_cancel hNpos, Nat.sub_add_cancel hk1] at this
    exact_mod_cast this
  have hCN1 : 0 < Nat.choose (N-1) (k-1) := Nat.choose_pos (by omega)
  have hp_eq2 : p = ((n : ℝ)*k/N) *
      ((Nat.choose (N-n) (k-1) : ℝ) / (Nat.choose (N-1) (k-1) : ℝ)) := by
    rw [hp_eq]
    have hCR : (0 : ℝ) < Nat.choose N k := by exact_mod_cast hCNk
    have hC1R : (0 : ℝ) < Nat.choose (N-1) (k-1) := by exact_mod_cast hCN1
    have hNR : (0 : ℝ) < N := by exact_mod_cast hNpos
    field_simp
    rw [mul_assoc, hident]; ring
  refine ⟨⟨hk1, hkγ⟩, hp_eq, hp_eq2, ?_⟩
  intro hpad
  have hNR : (0 : ℝ) < N := by exact_mod_cast hNpos
  have h4 : 4 * (n : ℝ) * k ≤ N := by
    have : (n : ℝ) * γ ^ 2 ≤ N / 4 := by
      rw [div_le_iff₀ hNR] at hpad; linarith
    exact aux_h4 n k N γ hNR (by positivity) hkγ hpad
  have h4nat : 4 * n * k ≤ N := by exact_mod_cast h4
  -- ratio bound
  have hineq := choose_ineq (N-1) (n-1) (k-1) (by omega)
  have hsub : N - 1 - (n - 1) = N - n := by omega
  rw [hsub] at hineq
  obtain ⟨hD, hN4⟩ := aux_D n k N hn hk1 h4nat
  have hratio : 3 * (Nat.choose (N-1) (k-1) : ℝ) ≤ 4 * (Nat.choose (N-n) (k-1) : ℝ) := by
    have hi : ((N-1 : ℕ) : ℝ) * (Nat.choose (N-1) (k-1) : ℝ) ≤
        ((N-1 : ℕ) : ℝ) * (Nat.choose (N-n) (k-1) : ℝ) +
          (((n-1) * (k-1) : ℕ) : ℝ) * (Nat.choose (N-1) (k-1) : ℝ) := by
      have := hineq
      rw [mul_assoc (n-1)] at this
      rw [← mul_assoc] at this
      exact_mod_cast this
    have hDR : 4 * (((n-1) * (k-1) : ℕ) : ℝ) ≤ ((N-1 : ℕ) : ℝ) := by exact_mod_cast hD
    have haR : (0 : ℝ) < ((N-1 : ℕ) : ℝ) := by
      have : 0 < N - 1 := by omega
      exact_mod_cast this
    have hY : (0 : ℝ) ≤ Nat.choose (N-1) (k-1) := by positivity
    exact aux_ratio _ _ _ _ hi hDR haR hY
  constructor
  · rw [hp_eq2]
    have hC1R : (0 : ℝ) < Nat.choose (N-1) (k-1) := by exact_mod_cast hCN1
    have hr : (3 : ℝ) / 4 ≤ (Nat.choose (N-n) (k-1) : ℝ) / (Nat.choose (N-1) (k-1) : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num) hC1R]; linarith
    have hnk : (0 : ℝ) ≤ (n : ℝ) * k / N := by positivity
    calc 3 * (n : ℝ) * k / (4 * N) = ((n : ℝ) * k / N) * (3 / 4) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hr hnk
  · have hk1R : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    exact aux_last n k N hk1R (by positivity) hNR
