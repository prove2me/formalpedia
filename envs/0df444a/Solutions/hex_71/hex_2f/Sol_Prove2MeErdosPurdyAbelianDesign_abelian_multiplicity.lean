-- Prove2me | solution 1 for Prove2MeErdosPurdyAbelianDesign.abelian_multiplicity
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T10:33:36.714662+00:00
-- url     : https://prove2.me/submissions/9afefaa8-54c5-4913-a3ba-7487328c4911

import Definitions.hex_32.hex_2b.Def_Prove2MeErdosPurdyAbelianDesign

open Prove2MeErdosPurdyAbelianDesign

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace P2M_712fcb38

open Finset

variable {A : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A]

/-- An additively closed finset containing zero (a finite subgroup). -/
def AddClosed (W : Finset A) : Prop := (0 : A) ∈ W ∧ ∀ a ∈ W, ∀ b ∈ W, a + b ∈ W

lemma AddClosed.nsmul_mem {W : Finset A} (hW : AddClosed W) {a : A} (ha : a ∈ W) (n : ℕ) :
    n • a ∈ W := by
  induction n with
  | zero => simpa using hW.1
  | succ n ih => rw [succ_nsmul]; exact hW.2 _ ih _ ha

lemma AddClosed.neg_mem {W : Finset A} (hW : AddClosed W) {a : A} (ha : a ∈ W) : -a ∈ W := by
  have h := hW.nsmul_mem ha (addOrderOf a - 1)
  have hpos : 0 < addOrderOf a := addOrderOf_pos a
  have h1 : (addOrderOf a - 1) • a + a = 0 := by
    rw [← succ_nsmul, Nat.sub_add_cancel hpos, addOrderOf_nsmul_eq_zero]
  rwa [eq_neg_of_add_eq_zero_left h1] at h

lemma AddClosed.sub_mem {W : Finset A} (hW : AddClosed W) {a b : A} (ha : a ∈ W) (hb : b ∈ W) :
    a - b ∈ W := by
  rw [sub_eq_add_neg]; exact hW.2 _ ha _ (hW.neg_mem hb)

lemma sum_char_addClosed (ψ : AddChar A ℂ) {W : Finset A} (hW : AddClosed W) :
    ∑ a ∈ W, ψ a = if (∀ a ∈ W, ψ a = 1) then (W.card : ℂ) else 0 := by
  split_ifs with h
  · rw [Finset.sum_congr rfl h]; simp
  · push_neg at h
    obtain ⟨b, hb, hψb⟩ := h
    have himg : W.image (fun a => b + a) = W := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        simp only [Finset.mem_image] at hx
        obtain ⟨a, ha, rfl⟩ := hx
        exact hW.2 _ hb _ ha
      · rw [Finset.card_image_of_injective _ (add_right_injective b)]
    have hmul : ψ b * ∑ a ∈ W, ψ a = ∑ a ∈ W, ψ a := by
      rw [Finset.mul_sum]
      calc ∑ a ∈ W, ψ b * ψ a = ∑ a ∈ W, ψ (b + a) := by
              simp [AddChar.map_add_eq_mul]
        _ = ∑ a ∈ W.image (fun a => b + a), ψ a := by
              rw [Finset.sum_image]
              intro x _ y _ hxy
              exact add_left_cancel hxy
        _ = _ := by rw [himg]
    have h2 : (ψ b - 1) * ∑ a ∈ W, ψ a = 0 := by rw [sub_mul, hmul, one_mul, sub_self]
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact absurd (sub_eq_zero.1 h3) hψb
    · exact h3

/-- Number of characters trivial on `W`. -/
noncomputable def charCount (W : Finset A) : ℕ :=
  (Finset.univ.filter (fun ψ : AddChar A ℂ => ∀ a ∈ W, ψ a = 1)).card

lemma card_mul_charCount {W : Finset A} (hW : AddClosed W) :
    W.card * charCount W = Fintype.card A := by
  have key : (∑ ψ : AddChar A ℂ, ∑ a ∈ W, ψ a) = (Fintype.card A : ℂ) := by
    rw [Finset.sum_comm]
    simp_rw [AddChar.sum_apply_eq_ite]
    rw [Finset.sum_ite_eq']
    simp [hW.1]
  have key2 : (∑ ψ : AddChar A ℂ, ∑ a ∈ W, ψ a) = ((W.card * charCount W : ℕ) : ℂ) := by
    simp_rw [sum_char_addClosed _ hW]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    simp [charCount]
    ring
  exact_mod_cast key2.symm.trans key

/-- The basic counting identity for a partition of the nonzero elements into subgroups. -/
lemma partition_sum (Ps : Finset (Finset A)) (hz : ∀ P ∈ Ps, (0 : A) ∈ P)
    (hcov : ∀ a : A, a ≠ 0 → ∃ P ∈ Ps, a ∈ P)
    (hdisj : ∀ P ∈ Ps, ∀ Q ∈ Ps, P ≠ Q → ∀ a ∈ P, a ∈ Q → a = 0)
    (f : A → ℂ) :
    (∑ P ∈ Ps, ∑ a ∈ P, f a) + f 0 = (Ps.card : ℂ) * f 0 + ∑ a, f a := by
  have h1 : ∀ P ∈ Ps, ∑ a ∈ P, f a = f 0 + ∑ a ∈ P.erase 0, f a :=
    fun P hP => (Finset.add_sum_erase P f (hz P hP)).symm
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  have h2 : ∑ P ∈ Ps, ∑ a ∈ P.erase 0, f a = ∑ a ∈ (Finset.univ.erase (0 : A)), f a := by
    rw [← Finset.sum_biUnion]
    · congr 1
      ext a
      simp only [Finset.mem_biUnion, Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · rintro ⟨P, _, ha0, _⟩; exact ha0
      · intro ha0
        obtain ⟨P, hP, haP⟩ := hcov a ha0
        exact ⟨P, hP, ha0, haP⟩
    · intro P hP Q hQ hPQ
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro a ha hb
      rw [Finset.mem_erase] at ha hb
      exact ha.1 (hdisj P hP Q hQ hPQ a ha.2 hb.2)
  rw [h2]
  have h3 := Finset.add_sum_erase (Finset.univ) f (Finset.mem_univ (0 : A))
  rw [← h3]
  ring

lemma order_dvd_of_parts (Ps : Finset (Finset A)) (hcl : ∀ P ∈ Ps, AddClosed P)
    (hcov : ∀ a : A, a ≠ 0 → ∃ P ∈ Ps, a ∈ P)
    (hdisj : ∀ P ∈ Ps, ∀ Q ∈ Ps, P ≠ Q → ∀ a ∈ P, a ∈ Q → a = 0)
    {P Q : Finset A} (hP : P ∈ Ps) (hQ : Q ∈ Ps) (hPQ : P ≠ Q) {x y : A}
    (hx : x ∈ P) (hx0 : x ≠ 0) (hy : y ∈ Q) (hy0 : y ≠ 0) :
    addOrderOf x ∣ addOrderOf y := by
  have hz0 : x + y ≠ 0 := by
    intro h
    have hxy : x = -y := eq_neg_of_add_eq_zero_left h
    have hxQ : x ∈ Q := by rw [hxy]; exact (hcl Q hQ).neg_mem hy
    exact hx0 (hdisj P hP Q hQ hPQ x hx hxQ)
  obtain ⟨R, hR, hzR⟩ := hcov _ hz0
  have hRP : R ≠ P := by
    rintro rfl
    have hyR : y ∈ R := by
      have := (hcl R hR).sub_mem hzR hx
      simpa using this
    exact hy0 (hdisj R hR Q hQ hPQ y hyR hy)
  apply addOrderOf_dvd_of_nsmul_eq_zero
  have h1 : addOrderOf y • (x + y) = addOrderOf y • x := by
    rw [nsmul_add, addOrderOf_nsmul_eq_zero, add_zero]
  have h2 : addOrderOf y • x ∈ R := by
    rw [← h1]; exact (hcl R hR).nsmul_mem hzR _
  exact hdisj R hR P hP hRP _ h2 ((hcl P hP).nsmul_mem hx _)

lemma order_eq_of_parts (Ps : Finset (Finset A)) (hcl : ∀ P ∈ Ps, AddClosed P)
    (hcov : ∀ a : A, a ≠ 0 → ∃ P ∈ Ps, a ∈ P)
    (hdisj : ∀ P ∈ Ps, ∀ Q ∈ Ps, P ≠ Q → ∀ a ∈ P, a ∈ Q → a = 0)
    {P Q : Finset A} (hP : P ∈ Ps) (hQ : Q ∈ Ps) (hPQ : P ≠ Q) {x y : A}
    (hx : x ∈ P) (hx0 : x ≠ 0) (hy : y ∈ Q) (hy0 : y ≠ 0) :
    addOrderOf x = addOrderOf y :=
  Nat.dvd_antisymm (order_dvd_of_parts Ps hcl hcov hdisj hP hQ hPQ hx hx0 hy hy0)
    (order_dvd_of_parts Ps hcl hcov hdisj hQ hP hPQ.symm hy hy0 hx hx0)

/-- The sumset of two subgroups meeting trivially. -/
lemma sumset_props {P Q : Finset A} (hP : AddClosed P) (hQ : AddClosed Q)
    (hdisj : ∀ a ∈ P, a ∈ Q → a = 0) :
    AddClosed ((P ×ˢ Q).image (fun x => x.1 + x.2)) ∧
    ((P ×ˢ Q).image (fun x => x.1 + x.2)).card = P.card * Q.card ∧
    ∀ ψ : AddChar A ℂ, (∀ a ∈ (P ×ˢ Q).image (fun x => x.1 + x.2), ψ a = 1) ↔
      ((∀ a ∈ P, ψ a = 1) ∧ (∀ a ∈ Q, ψ a = 1)) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [Finset.mem_image]
    exact ⟨(0, 0), Finset.mem_product.2 ⟨hP.1, hQ.1⟩, by simp⟩
  · intro a ha b hb
    rw [Finset.mem_image] at ha hb ⊢
    obtain ⟨⟨a1, a2⟩, ha', rfl⟩ := ha
    obtain ⟨⟨b1, b2⟩, hb', rfl⟩ := hb
    rw [Finset.mem_product] at ha' hb'
    refine ⟨(a1 + b1, a2 + b2), Finset.mem_product.2 ⟨hP.2 _ ha'.1 _ hb'.1, hQ.2 _ ha'.2 _ hb'.2⟩,
      ?_⟩
    simp only
    abel
  · rw [Finset.card_image_of_injOn, Finset.card_product]
    rintro ⟨a1, a2⟩ ha ⟨b1, b2⟩ hb hab
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at ha hb hab
    have h1 : a1 - b1 = b2 - a2 := by
      rw [sub_eq_sub_iff_add_eq_add, add_comm b2 b1]
      exact hab
    have h2 : a1 - b1 = 0 := hdisj _ (hP.sub_mem ha.1 hb.1) (h1 ▸ hQ.sub_mem hb.2 ha.2)
    have h3 : b2 - a2 = 0 := h1 ▸ h2
    rw [sub_eq_zero] at h2 h3
    rw [h2, h3]
  · intro ψ
    constructor
    · intro h
      refine ⟨fun a ha => ?_, fun a ha => ?_⟩
      · have := h (a + 0) (Finset.mem_image.2 ⟨(a, 0), Finset.mem_product.2 ⟨ha, hQ.1⟩, rfl⟩)
        simpa using this
      · have := h (0 + a) (Finset.mem_image.2 ⟨(0, a), Finset.mem_product.2 ⟨hP.1, ha⟩, rfl⟩)
        simpa using this
    · rintro ⟨h1, h2⟩ a ha
      rw [Finset.mem_image] at ha
      obtain ⟨⟨a1, a2⟩, ha', rfl⟩ := ha
      rw [Finset.mem_product] at ha'
      rw [AddChar.map_add_eq_mul, h1 _ ha'.1, h2 _ ha'.2, one_mul]

/-- The tail bound: in a partition of the nonzero elements of a finite abelian group into
proper nontrivial subgroups, the smallest size `h` occurs at least `h` times. -/
theorem partition_tail (Ps : Finset (Finset A))
    (hne : Ps.Nonempty)
    (hcl : ∀ P ∈ Ps, AddClosed P)
    (h2 : ∀ P ∈ Ps, 2 ≤ P.card)
    (hlt : ∀ P ∈ Ps, P.card < Fintype.card A)
    (hcov : ∀ a : A, a ≠ 0 → ∃ P ∈ Ps, a ∈ P)
    (hdisj : ∀ P ∈ Ps, ∀ Q ∈ Ps, P ≠ Q → ∀ a ∈ P, a ∈ Q → a = 0) :
    ∃ k, 1 ≤ k ∧ k ≤ (Ps.filter (fun P => P.card = k)).card := by
  classical
  obtain ⟨P0, hP0⟩ := hne
  -- a nonzero element of `P0`
  have hx0ex : ∃ x0 ∈ P0, x0 ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    have hsub : P0 ⊆ {0} := fun x hx => Finset.mem_singleton.2 (hcon x hx)
    have h1 := Finset.card_le_card hsub
    have h2' := h2 P0 hP0
    rw [Finset.card_singleton] at h1
    omega
  obtain ⟨x0, hx0P, hx00⟩ := hx0ex
  -- an element outside `P0`
  have hcex : ∃ c, c ∉ P0 := by
    by_contra hcon
    push_neg at hcon
    have hP0u : P0 = Finset.univ := Finset.eq_univ_of_forall hcon
    have h1 := hlt P0 hP0
    rw [hP0u, Finset.card_univ] at h1
    omega
  obtain ⟨c, hcP0⟩ := hcex
  have hc0 : c ≠ 0 := fun h => hcP0 (h ▸ (hcl P0 hP0).1)
  obtain ⟨Q0, hQ0, hcQ0⟩ := hcov c hc0
  have hQP : Q0 ≠ P0 := fun h => hcP0 (h ▸ hcQ0)
  -- all nonzero elements have the same order `p`
  have hord : ∀ a : A, a ≠ 0 → addOrderOf a = addOrderOf c := by
    intro a ha
    obtain ⟨R, hR, haR⟩ := hcov a ha
    by_cases hRQ : R = Q0
    · subst hRQ
      rw [order_eq_of_parts Ps hcl hcov hdisj hR hP0 hQP haR ha hx0P hx00]
      exact order_eq_of_parts Ps hcl hcov hdisj hP0 hR hQP.symm hx0P hx00 hcQ0 hc0
    · exact order_eq_of_parts Ps hcl hcov hdisj hR hQ0 hRQ haR ha hcQ0 hc0
  obtain ⟨p, hp_def⟩ : ∃ p, addOrderOf c = p := ⟨_, rfl⟩
  rw [hp_def] at hord
  have hp_pos : 0 < p := hp_def ▸ addOrderOf_pos c
  have hp1 : p ≠ 1 := by
    intro h; rw [h, AddMonoid.addOrderOf_eq_one_iff] at hp_def; exact hc0 hp_def
  have hpprime : p.Prime := by
    rw [Nat.prime_def]
    refine ⟨by omega, fun m hm => ?_⟩
    by_contra hcon
    push_neg at hcon
    obtain ⟨v, hv⟩ := hm
    have hm0 : m ≠ 0 := by rintro rfl; simp at hv; omega
    have hv0 : v ≠ 0 := by rintro rfl; simp at hv; omega
    have hmlt : m < p := lt_of_le_of_ne (Nat.le_of_dvd hp_pos ⟨v, hv⟩) hcon.2
    have hvlt : v < p := by
      have : 2 ≤ m := by omega
      nlinarith
    have hmc : m • c ≠ 0 := by
      intro h
      have := addOrderOf_dvd_of_nsmul_eq_zero h
      rw [hp_def] at this
      exact absurd (Nat.le_of_dvd (by omega) this) (by omega)
    have h1 : v • (m • c) = 0 := by
      rw [← mul_nsmul, ← hv, ← hp_def, addOrderOf_nsmul_eq_zero]
    have h2' := addOrderOf_dvd_of_nsmul_eq_zero h1
    rw [hord _ hmc] at h2'
    exact absurd (Nat.le_of_dvd (by omega) h2') (by omega)
  -- the group order is a power of `p`
  have hn0 : Fintype.card A ≠ 0 := Fintype.card_ne_zero
  obtain ⟨M, hM⟩ : ∃ M, Fintype.card A = p ^ M := by
    refine ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd hn0 ?_⟩
    intro q hq hqn
    have : Fact q.Prime := ⟨hq⟩
    obtain ⟨a, ha⟩ := exists_prime_addOrderOf_dvd_card q hqn
    have ha0 : a ≠ 0 := by
      rintro rfl
      rw [addOrderOf_zero] at ha
      exact hq.one_lt.ne ha
    rw [← ha, hord a ha0]
  -- sizes of parts are powers of `p`
  have hsize : ∀ P ∈ Ps, ∃ j, P.card = p ^ j := by
    intro P hP
    have hdvd : P.card ∣ p ^ M := hM ▸ Dvd.intro _ (card_mul_charCount (hcl P hP))
    obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hpprime).1 hdvd
    exact ⟨j, hj⟩
  -- the smallest part
  obtain ⟨P1, hP1, hmin⟩ := Finset.exists_min_image Ps Finset.card ⟨P0, hP0⟩
  obtain ⟨h, hh⟩ : ∃ h, P1.card = h := ⟨_, rfl⟩
  obtain ⟨j1, hj1⟩ := hsize P1 hP1
  rw [hh] at hj1
  have hh2 : 2 ≤ h := hh ▸ h2 P1 hP1
  have hhpos : 0 < h := by omega
  have hp2 : 2 ≤ p := hpprime.two_le
  -- non-tail sizes and the group order are divisible by `h * p`
  have hdiv_nontail : ∀ P ∈ Ps, P.card ≠ h → h * p ∣ P.card := by
    intro P hP hne
    obtain ⟨j, hj⟩ := hsize P hP
    have hle : h ≤ P.card := hh ▸ hmin P hP
    rw [hj, hj1] at hle
    rw [hj, hj1] at hne
    have hjj : j1 ≤ j := (Nat.pow_le_pow_iff_right (by omega)).1 hle
    have hjne : j1 ≠ j := fun h' => hne (h' ▸ rfl)
    rw [hj, hj1, ← pow_succ]
    exact pow_dvd_pow p (by omega)
  have hdiv_n : h * p ∣ Fintype.card A := by
    have hlt1 : h < Fintype.card A := hh ▸ hlt P1 hP1
    rw [hM, hj1] at hlt1
    have hjM : j1 < M := (Nat.pow_lt_pow_iff_right (by omega)).1 hlt1
    rw [hM, hj1, ← pow_succ]
    exact pow_dvd_pow p (by omega)
  -- the tail `T` of smallest parts
  obtain ⟨T, hT⟩ : ∃ T, T = Ps.filter (fun P => P.card = h) := ⟨_, rfl⟩
  have hP1T : P1 ∈ T := by rw [hT]; exact Finset.mem_filter.2 ⟨hP1, hh⟩
  -- character counts
  obtain ⟨c1, hc1⟩ : ∃ c1, charCount P1 = c1 := ⟨_, rfl⟩
  have hhc1 : h * c1 = Fintype.card A := by
    rw [← hh, ← hc1]; exact card_mul_charCount (hcl P1 hP1)
  have hc1pos : 0 < c1 := by
    rcases Nat.eq_zero_or_pos c1 with h0 | h0
    · rw [h0, mul_zero] at hhc1; exact absurd hhc1.symm hn0
    · exact h0
  have hcT : ∀ P ∈ T, charCount P = c1 := by
    intro P hP
    rw [hT, Finset.mem_filter] at hP
    have := card_mul_charCount (hcl P hP.1)
    rw [hP.2, ← hhc1] at this
    exact Nat.eq_of_mul_eq_mul_left hhpos this
  obtain ⟨x, hx⟩ : ∃ x : AddChar A ℂ → ℕ,
      ∀ ψ, x ψ = (T.filter (fun P => ∀ a ∈ P, ψ a = 1)).card := ⟨_, fun _ => rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : AddChar A ℂ → ℕ,
      ∀ ψ, Y ψ = ∑ P ∈ Ps.filter (fun P => ¬ P.card = h),
        if (∀ a ∈ P, ψ a = 1) then P.card else 0 := ⟨_, fun _ => rfl⟩
  -- the basic identity
  have hX : ∀ ψ : AddChar A ℂ,
      (∑ P ∈ Ps, if (∀ a ∈ P, ψ a = 1) then P.card else 0) + 1 =
        Ps.card + (if ψ = 0 then Fintype.card A else 0) := by
    intro ψ
    have key := partition_sum Ps (fun P hP => (hcl P hP).1) hcov hdisj ψ
    rw [Finset.sum_congr rfl (fun P hP => sum_char_addClosed ψ (hcl P hP)),
      AddChar.sum_eq_ite, AddChar.map_zero_eq_one, mul_one] at key
    apply Nat.cast_injective (R := ℂ)
    push_cast
    convert key using 2
  have hsplit : ∀ ψ : AddChar A ℂ,
      (∑ P ∈ Ps, if (∀ a ∈ P, ψ a = 1) then P.card else 0) = h * x ψ + Y ψ := by
    intro ψ
    rw [hY, ← Finset.sum_filter_add_sum_filter_not Ps (fun P => P.card = h)]
    congr 1
    rw [Finset.sum_congr rfl (g := fun P => if (∀ a ∈ P, ψ a = 1) then h else 0)]
    · rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm, hx, hT,
        Finset.filter_filter]
    · intro P hP
      rw [Finset.mem_filter] at hP
      rw [hP.2]
  have hYdiv : ∀ ψ : AddChar A ℂ, h * p ∣ Y ψ := by
    intro ψ
    rw [hY]
    apply Finset.dvd_sum
    intro P hP
    rw [Finset.mem_filter] at hP
    split_ifs
    · exact hdiv_nontail P hP.1 hP.2
    · exact dvd_zero _
  have hx0 : x 0 = T.card := by
    rw [hx]
    congr 1
    apply Finset.filter_true_of_mem
    intro P _ a _
    rfl
  -- congruence modulo `p`
  have hcong : ∀ ψ : AddChar A ℂ, (p : ℤ) ∣ (x ψ : ℤ) - T.card := by
    intro ψ
    by_cases hψ : ψ = 0
    · subst hψ; rw [hx0]; simp
    · have e1 := hX ψ
      have e0 := hX 0
      rw [hsplit, if_neg hψ] at e1
      rw [hsplit, hx0, if_pos rfl] at e0
      have key : ((h : ℤ) * p) ∣ (h : ℤ) * ((x ψ : ℤ) - T.card) := by
        have eq : (h : ℤ) * ((x ψ : ℤ) - T.card) = (Y 0 : ℤ) - Y ψ - Fintype.card A := by
          have e1' := congrArg (Nat.cast : ℕ → ℤ) e1
          have e0' := congrArg (Nat.cast : ℕ → ℤ) e0
          push_cast at e1' e0'
          linarith
        rw [eq]
        have d1 : ((h * p : ℕ) : ℤ) ∣ (Y ψ : ℤ) := Int.natCast_dvd_natCast.2 (hYdiv ψ)
        have d0 : ((h * p : ℕ) : ℤ) ∣ (Y 0 : ℤ) := Int.natCast_dvd_natCast.2 (hYdiv 0)
        have dn : ((h * p : ℕ) : ℤ) ∣ (Fintype.card A : ℤ) := Int.natCast_dvd_natCast.2 hdiv_n
        push_cast at d1 d0 dn
        exact dvd_sub (dvd_sub d0 d1) dn
      exact (mul_dvd_mul_iff_left (by exact_mod_cast hhpos.ne')).1 key
  -- the sum of `x` over all characters
  have hsumx : ∑ ψ : AddChar A ℂ, x ψ = T.card * c1 := by
    simp_rw [hx, Finset.card_filter]
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl (g := fun _ => c1)]
    · rw [Finset.sum_const, smul_eq_mul]
    · intro P hP
      rw [← hcT P hP, charCount, Finset.card_filter]
  by_cases hpt : (p : ℤ) ∣ T.card
  · -- every `x ψ` is divisible by `p`
    have hxdiv : ∀ ψ, p ∣ x ψ := by
      intro ψ
      have h' : (p : ℤ) ∣ (x ψ : ℤ) := by
        have := dvd_add (hcong ψ) hpt
        simpa using this
      exact_mod_cast h'
    obtain ⟨F1, hF1⟩ : ∃ F1, F1 = Finset.univ.filter (fun ψ : AddChar A ℂ => ∀ a ∈ P1, ψ a = 1) :=
      ⟨_, rfl⟩
    have hF1card : F1.card = c1 := by rw [hF1, ← hc1]; rfl
    have hxF1 : ∀ ψ ∈ F1, 2 ≤ x ψ := by
      intro ψ hψ
      rw [hF1, Finset.mem_filter] at hψ
      have hpos : 0 < x ψ := by
        rw [hx]
        exact Finset.card_pos.2 ⟨P1, Finset.mem_filter.2 ⟨hP1T, hψ.2⟩⟩
      have := Nat.le_of_dvd hpos (hxdiv ψ)
      omega
    have hS_ge : 2 * c1 ≤ ∑ ψ ∈ F1, x ψ := by
      calc 2 * c1 = ∑ ψ ∈ F1, 2 := by rw [Finset.sum_const, smul_eq_mul, hF1card, mul_comm]
        _ ≤ _ := Finset.sum_le_sum hxF1
    have hS_eq : ∑ ψ ∈ F1, x ψ = ∑ P ∈ T, (F1.filter (fun ψ => ∀ a ∈ P, ψ a = 1)).card := by
      simp_rw [hx, Finset.card_filter]
      rw [Finset.sum_comm]
    have hd1 : (F1.filter (fun ψ => ∀ a ∈ P1, ψ a = 1)).card = c1 := by
      rw [hF1, Finset.filter_filter]
      simp only [and_self]
      rw [← hc1]; rfl
    have hd : ∀ P ∈ T, P ≠ P1 → h * (F1.filter (fun ψ => ∀ a ∈ P, ψ a = 1)).card = c1 := by
      intro P hP hPP1
      rw [hT, Finset.mem_filter] at hP
      obtain ⟨hWcl, hWcard, hWiff⟩ := sumset_props (hcl P1 hP1) (hcl P hP.1)
        (hdisj P1 hP1 P hP.1 (Ne.symm hPP1))
      have hfilt : F1.filter (fun ψ => ∀ a ∈ P, ψ a = 1) =
          Finset.univ.filter (fun ψ : AddChar A ℂ =>
            ∀ a ∈ (P1 ×ˢ P).image (fun x => x.1 + x.2), ψ a = 1) := by
        rw [hF1, Finset.filter_filter]
        apply Finset.filter_congr
        intro ψ _
        rw [hWiff]
      have hW := card_mul_charCount hWcl
      rw [hWcard, hh, hP.2] at hW
      rw [hfilt]
      apply Nat.eq_of_mul_eq_mul_left hhpos
      rw [← mul_assoc, hhc1]
      exact hW
    have hsum2 : h * ∑ ψ ∈ F1, x ψ = h * c1 + (T.card - 1) * c1 := by
      rw [hS_eq, ← Finset.add_sum_erase T _ hP1T, hd1, mul_add]
      congr 1
      rw [Finset.mul_sum, Finset.sum_congr rfl (g := fun _ => c1)]
      · rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hP1T]
      · intro P hP
        rw [Finset.mem_erase] at hP
        exact hd P hP.2 hP.1
    have h5 : h * (2 * c1) ≤ h * c1 + (T.card - 1) * c1 := by
      rw [← hsum2]; exact Nat.mul_le_mul_left h hS_ge
    have h3 : h * c1 ≤ (T.card - 1) * c1 := by nlinarith
    have h4 : h ≤ T.card - 1 := Nat.le_of_mul_le_mul_right h3 hc1pos
    refine ⟨h, by omega, ?_⟩
    rw [← hT]
    omega
  · -- every `x ψ` is positive
    have hx1 : ∀ ψ, 1 ≤ x ψ := by
      intro ψ
      by_contra hcon
      have h0 : x ψ = 0 := by omega
      have := hcong ψ
      rw [h0] at this
      apply hpt
      simpa using this
    have hge : Fintype.card A ≤ ∑ ψ : AddChar A ℂ, x ψ := by
      calc Fintype.card A = Fintype.card (AddChar A ℂ) := (AddChar.card_eq).symm
        _ = ∑ ψ : AddChar A ℂ, 1 := by simp
        _ ≤ _ := Finset.sum_le_sum (fun ψ _ => hx1 ψ)
    rw [hsumx, ← hhc1] at hge
    have h4 : h ≤ T.card := Nat.le_of_mul_le_mul_right hge hc1pos
    refine ⟨h, by omega, ?_⟩
    rw [← hT]
    exact h4

lemma image_add_image (S : Finset A) (a b : A) :
    (S.image (fun x => a + x)).image (fun x => b + x) = S.image (fun x => (b + a) + x) := by
  rw [Finset.image_image]
  congr 1
  funext x
  simp [add_assoc]

lemma image_zero_add (S : Finset A) : S.image (fun x => (0 : A) + x) = S := by
  simp

lemma mem_image_add (S : Finset A) (a y : A) : y ∈ S.image (fun x => a + x) ↔ -a + y ∈ S := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩; simpa using hx
  · intro h; exact ⟨-a + y, h, by abel⟩

/-- Double counting of blocks of a given size through the points. -/
lemma double_count (B : Finset (Finset A))
    (hAuto : ∀ a : A, ∀ T ∈ B, T.image (fun x => a + x) ∈ B) (k : ℕ) :
    k * (B.filter (fun T => T.card = k)).card =
      Fintype.card A * ((B.filter (fun T => (0 : A) ∈ T)).filter (fun T => T.card = k)).card := by
  obtain ⟨Bk, hBk⟩ : ∃ Bk, Bk = B.filter (fun T => T.card = k) := ⟨_, rfl⟩
  rw [← hBk]
  have h1 : ∑ T ∈ Bk, T.card = k * Bk.card := by
    rw [Finset.sum_congr rfl (g := fun _ => k), Finset.sum_const, smul_eq_mul, mul_comm]
    intro T hT
    rw [hBk, Finset.mem_filter] at hT
    exact hT.2
  have h2 : ∑ T ∈ Bk, T.card = ∑ a : A, (Bk.filter (fun T => a ∈ T)).card := by
    have hc : ∀ T : Finset A, T.card = ∑ a : A, if a ∈ T then 1 else 0 := by
      intro T
      rw [← Finset.card_filter]
      congr 1
      ext a
      simp
    rw [Finset.sum_congr rfl (fun T _ => hc T), Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.card_filter]
  have h3 : ∀ a : A, (Bk.filter (fun T => a ∈ T)).card =
      ((B.filter (fun T => (0 : A) ∈ T)).filter (fun T => T.card = k)).card := by
    intro a
    apply Finset.card_nbij' (fun T => T.image (fun x => -a + x)) (fun T => T.image (fun x => a + x))
    · intro T hT
      simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_filter, hBk] at hT ⊢
      refine ⟨⟨hAuto _ T hT.1.1, ?_⟩, ?_⟩
      · rw [mem_image_add]; simpa using hT.2
      · rw [Finset.card_image_of_injective _ (add_right_injective _)]; exact hT.1.2
    · intro T hT
      simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_filter, hBk] at hT ⊢
      refine ⟨⟨hAuto _ T hT.1.1, ?_⟩, ?_⟩
      · rw [Finset.card_image_of_injective _ (add_right_injective _)]; exact hT.2
      · rw [mem_image_add]; simpa using hT.1.2
    · intro T _
      simp only
      rw [image_add_image]
      simp
    · intro T _
      simp only
      rw [image_add_image]
      simp
  rw [← h1, h2, Finset.sum_congr rfl (fun a _ => h3 a), Finset.sum_const, smul_eq_mul,
    Finset.card_univ]

/-- The theorem for a translation-invariant design on a finite abelian group. -/
theorem design_core (B : Finset (Finset A)) (hV : 3 ≤ Fintype.card A) (hB : Design B)
    (hAuto : ∀ a : A, ∀ T ∈ B, T.image (fun x => a + x) ∈ B) :
    ∃ k : ℕ, Fintype.card A ≤ (B.filter (fun T => T.card = k)).card := by
  classical
  by_cases hI : ∃ T0 ∈ B, ∀ a : A, T0.image (fun x => a + x) = T0 → a = 0
  · -- a block with trivial stabilizer: its translates are distinct
    obtain ⟨T0, hT0, hstab⟩ := hI
    refine ⟨T0.card, ?_⟩
    have hle : (Finset.univ : Finset A).card ≤ (B.filter (fun T => T.card = T0.card)).card := by
      apply Finset.card_le_card_of_injOn (fun a => T0.image (fun x => a + x))
      · intro a _
        simp only [Finset.coe_filter, Set.mem_setOf_eq]
        exact ⟨hAuto a T0 hT0, Finset.card_image_of_injective _ (add_right_injective a)⟩
      · intro a _ b _ hab
        simp only at hab
        have h1 : T0.image (fun x => (-b + a) + x) = T0 := by
          have := congrArg (fun S => S.image (fun x => -b + x)) hab
          simp only [image_add_image] at this
          rw [this, neg_add_cancel, image_zero_add]
        have h2 := hstab _ h1
        have : a = b := by
          rw [neg_add_eq_zero] at h2
          exact h2.symm
        exact this
    simpa using hle
  · -- every block has a nontrivial stabilizer: blocks through `0` are subgroups
    push_neg at hI
    have hcl : ∀ T ∈ B, (0 : A) ∈ T → AddClosed T := by
      intro T hT h0
      obtain ⟨s, hs, hs0⟩ := hI T hT
      refine ⟨h0, ?_⟩
      have hsT : s ∈ T := by
        rw [← hs, mem_image_add]; simpa using h0
      intro x hx y hy
      have hT' : T.image (fun z => -x + z) = T := by
        obtain ⟨T1, _, huniq⟩ := hB.2 0 s (Ne.symm hs0)
        have e1 := huniq (T.image (fun z => -x + z)) ⟨hAuto _ T hT, by
          rw [mem_image_add]; simpa using hx, by
          rw [mem_image_add, neg_neg]
          have : x + s ∈ T := by
            rw [← hs, mem_image_add]
            have : -s + (x + s) = x := by abel
            rw [this]; exact hx
          exact this⟩
        have e2 := huniq T ⟨hT, h0, hsT⟩
        rw [e1, e2]
      have : y ∈ T.image (fun z => -x + z) := by rw [hT']; exact hy
      rw [mem_image_add, neg_neg] at this
      exact this
    -- the partition by blocks through `0`
    obtain ⟨Ps, hPs⟩ : ∃ Ps, Ps = B.filter (fun T => (0 : A) ∈ T) := ⟨_, rfl⟩
    have hmemPs : ∀ P, P ∈ Ps ↔ P ∈ B ∧ (0 : A) ∈ P := by
      intro P; rw [hPs, Finset.mem_filter]
    have hcov : ∀ a : A, a ≠ 0 → ∃ P ∈ Ps, a ∈ P := by
      intro a ha
      obtain ⟨T, ⟨hT, h0, haT⟩, _⟩ := hB.2 0 a (Ne.symm ha)
      exact ⟨T, (hmemPs T).2 ⟨hT, h0⟩, haT⟩
    have hdisj : ∀ P ∈ Ps, ∀ Q ∈ Ps, P ≠ Q → ∀ a ∈ P, a ∈ Q → a = 0 := by
      intro P hP Q hQ hPQ a haP haQ
      by_contra ha
      rw [hmemPs] at hP hQ
      obtain ⟨T, _, huniq⟩ := hB.2 0 a (Ne.symm ha)
      exact hPQ ((huniq P ⟨hP.1, hP.2, haP⟩).trans (huniq Q ⟨hQ.1, hQ.2, haQ⟩).symm)
    have hne : Ps.Nonempty := by
      have : ∃ a : A, a ≠ 0 := by
        by_contra hcon
        push_neg at hcon
        have : (Finset.univ : Finset A) ⊆ {0} := fun a _ => Finset.mem_singleton.2 (hcon a)
        have := Finset.card_le_card this
        rw [Finset.card_univ, Finset.card_singleton] at this
        omega
      obtain ⟨a, ha⟩ := this
      obtain ⟨P, hP, _⟩ := hcov a ha
      exact ⟨P, hP⟩
    obtain ⟨k, hk1, hk⟩ := partition_tail Ps hne
      (fun P hP => hcl P ((hmemPs P).1 hP).1 ((hmemPs P).1 hP).2)
      (fun P hP => (hB.1 P ((hmemPs P).1 hP).1).1)
      (fun P hP => (hB.1 P ((hmemPs P).1 hP).1).2)
      hcov hdisj
    refine ⟨k, ?_⟩
    have hdc := double_count B hAuto k
    rw [← hPs] at hdc
    have : Fintype.card A * k ≤ k * (B.filter (fun T => T.card = k)).card := by
      rw [hdc]; exact Nat.mul_le_mul_left _ hk
    rw [mul_comm] at this
    exact Nat.le_of_mul_le_mul_left this (by omega)

/-- Transport from a group action to the regular action of a finite abelian group. -/
theorem transport {V Γ : Type*} [Fintype V] [DecidableEq V] [CommGroup Γ] [MulAction Γ V]
    (eqv : A ≃ V) (hlift : ∀ a : A, ∃ g : Γ, ∀ b : A, eqv (a + b) = g • eqv b)
    (B : Finset (Finset V)) (hV : 3 ≤ Fintype.card V) (hB : Design B)
    (hAuto : ∀ g : Γ, ∀ T ∈ B, T.image (fun x => g • x) ∈ B) :
    ∃ k : ℕ, Fintype.card V ≤ (B.filter (fun T => T.card = k)).card := by
  classical
  obtain ⟨B', hB'⟩ : ∃ B' : Finset (Finset A),
      B' = B.image (fun T => T.map eqv.symm.toEmbedding) := ⟨_, rfl⟩
  have hcardA : Fintype.card A = Fintype.card V := Fintype.card_congr eqv
  have hmap_inj : Function.Injective (fun T : Finset V => T.map eqv.symm.toEmbedding) :=
    Finset.map_injective _
  have hmem : ∀ (T : Finset V) (a : A), a ∈ T.map eqv.symm.toEmbedding ↔ eqv a ∈ T := by
    intro T a
    rw [Finset.mem_map_equiv, Equiv.symm_symm]
  have hB'design : Design B' := by
    refine ⟨?_, ?_⟩
    · intro T' hT'
      rw [hB', Finset.mem_image] at hT'
      obtain ⟨T, hT, rfl⟩ := hT'
      rw [Finset.card_map, hcardA]
      exact hB.1 T hT
    · intro u v huv
      obtain ⟨T, ⟨hT, huT, hvT⟩, huniq⟩ := hB.2 (eqv u) (eqv v) (eqv.injective.ne huv)
      refine ⟨T.map eqv.symm.toEmbedding, ⟨?_, (hmem T u).2 huT, (hmem T v).2 hvT⟩, ?_⟩
      · rw [hB']; exact Finset.mem_image_of_mem _ hT
      · rintro T'' ⟨hT'', huT'', hvT''⟩
        rw [hB', Finset.mem_image] at hT''
        obtain ⟨S, hS, rfl⟩ := hT''
        rw [huniq S ⟨hS, (hmem S u).1 huT'', (hmem S v).1 hvT''⟩]
  have hB'auto : ∀ a : A, ∀ T' ∈ B', T'.image (fun x => a + x) ∈ B' := by
    intro a T' hT'
    rw [hB', Finset.mem_image] at hT'
    obtain ⟨T, hT, rfl⟩ := hT'
    obtain ⟨g, hg⟩ := hlift a
    have himg : (T.map eqv.symm.toEmbedding).image (fun x => a + x) =
        (T.image (fun x => g • x)).map eqv.symm.toEmbedding := by
      ext z
      rw [Finset.mem_image, hmem, Finset.mem_image]
      constructor
      · rintro ⟨y, hy, rfl⟩
        rw [hmem] at hy
        exact ⟨eqv y, hy, (hg y).symm⟩
      · rintro ⟨w, hw, hwz⟩
        refine ⟨eqv.symm w, ?_, ?_⟩
        · rw [hmem, Equiv.apply_symm_apply]; exact hw
        · apply eqv.injective
          rw [hg, Equiv.apply_symm_apply, hwz]
    rw [himg, hB']
    exact Finset.mem_image_of_mem _ (hAuto g T hT)
  obtain ⟨k, hk⟩ := design_core B' (hcardA ▸ hV) hB'design hB'auto
  refine ⟨k, ?_⟩
  have hfilt : B'.filter (fun T => T.card = k) =
      (B.filter (fun T => T.card = k)).image (fun T => T.map eqv.symm.toEmbedding) := by
    rw [hB', Finset.filter_image]
    congr 1
    apply Finset.filter_congr
    intro T _
    rw [Finset.card_map]
  rw [hfilt, Finset.card_image_of_injective _ hmap_inj, hcardA] at hk
  exact hk

end P2M_712fcb38

theorem solution {V Γ : Type*} [Fintype V] [DecidableEq V] [CommGroup Γ] [MulAction Γ V]
    (B : Finset (Finset V)) (hV : 3 ≤ Fintype.card V) (hB : Design B)
    (hTrans : ∀ u v : V, ∃ g : Γ, g • u=v)
    (hAuto : ∀ g : Γ, ∀ T ∈ B, T.image (fun x => g • x) ∈ B) :
    ∃ k : ℕ, Fintype.card V ≤ (B.filter (fun T => T.card=k)).card := by
  classical
  have hVpos : 0 < Fintype.card V := by omega
  obtain ⟨v0⟩ := Fintype.card_pos_iff.1 hVpos
  have he_inj : Function.Injective (MulAction.ofQuotientStabilizer Γ v0) :=
    MulAction.injective_ofQuotientStabilizer Γ v0
  have he_surj : Function.Surjective (MulAction.ofQuotientStabilizer Γ v0) := by
    intro v
    obtain ⟨g, hg⟩ := hTrans v0 v
    exact ⟨QuotientGroup.mk g, by rw [MulAction.ofQuotientStabilizer_mk, hg]⟩
  have hbij : Function.Bijective (MulAction.ofQuotientStabilizer Γ v0) := ⟨he_inj, he_surj⟩
  let eqv : Additive (Γ ⧸ MulAction.stabilizer Γ v0) ≃ V :=
    Additive.toMul.trans (Equiv.ofBijective _ hbij)
  let _ : Fintype (Additive (Γ ⧸ MulAction.stabilizer Γ v0)) := Fintype.ofEquiv V eqv.symm
  apply P2M_712fcb38.transport eqv _ B hV hB hAuto
  intro a
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (Additive.toMul a)
  refine ⟨g, fun b => ?_⟩
  obtain ⟨h, hh⟩ := QuotientGroup.mk_surjective (Additive.toMul b)
  change MulAction.ofQuotientStabilizer Γ v0 (Additive.toMul (a + b)) =
    g • MulAction.ofQuotientStabilizer Γ v0 (Additive.toMul b)
  rw [toMul_add, ← hg, ← hh, ← QuotientGroup.mk_mul, MulAction.ofQuotientStabilizer_mk,
    MulAction.ofQuotientStabilizer_mk, mul_smul]
