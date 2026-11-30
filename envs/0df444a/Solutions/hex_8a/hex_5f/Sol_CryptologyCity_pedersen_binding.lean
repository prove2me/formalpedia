-- Prove2me | solution 1 for CryptologyCity.pedersen_binding
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-11-28T22:28:06.74479+00:00
-- url     : https://prove2.me/submissions/876d0358-6e4f-4d42-882f-e84a9a700be2

import Definitions.hex_a1.hex_be.Def_CryptologyCity_DLogCommitments

open scoped ENNReal
open CryptologyCity

namespace CCCom

variable {G : Type*} [Group G] {g : G} {p : ℕ}

lemma gpow_add [NeZero p] (hg : orderOf g = p) (a b : ZMod p) :
    g ^ (a + b).val = g ^ a.val * g ^ b.val := by
  rw [← pow_add, ZMod.val_add]
  conv_rhs => rw [← pow_mod_orderOf, hg]

lemma gpow_mul [NeZero p] (hg : orderOf g = p) (a b : ZMod p) :
    (g ^ a.val) ^ b.val = g ^ (a * b).val := by
  rw [← pow_mul, ZMod.val_mul]
  conv_lhs => rw [← pow_mod_orderOf, hg]

lemma gpow_zero : g ^ (0 : ZMod p).val = 1 := by simp

lemma gpow_injective [NeZero p] (hg : orderOf g = p) :
    Function.Injective fun z : ZMod p => g ^ z.val := by
  intro a b hab
  apply ZMod.val_injective
  refine pow_injOn_Iio_orderOf ?_ ?_ hab <;> simp [Set.mem_Iio, hg, ZMod.val_lt]

lemma exists_gpow [NeZero p] (hg : IsCyclicGroupOfOrder g p) (h : G) :
    ∃ w : ZMod p, h = g ^ w.val := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hg.generates h)
  refine ⟨(k : ZMod p), ?_⟩
  rw [← zpow_natCast, ZMod.val_intCast, ← zpow_mod_orderOf, hg.orderOf_eq]

lemma pedersen_gpow [NeZero p] (hg : orderOf g = p) (w m r : ZMod p) :
    pedersen g (g ^ w.val) m r = g ^ (m + w * r).val := by
  rw [pedersen, gpow_mul hg, gpow_add hg]

/-- Two distinct openings of one Pedersen commitment give `log_g h`. -/
theorem extract [Fact p.Prime] (hg : IsCyclicGroupOfOrder g p) (h : G) (m r m' r' : ZMod p)
    (heq : pedersen g h m r = pedersen g h m' r') (hne : (m, r) ≠ (m', r')) :
    h = g ^ ((m - m') * (r' - r)⁻¹).val := by
  obtain ⟨w, rfl⟩ := exists_gpow hg h
  rw [pedersen_gpow hg.orderOf_eq, pedersen_gpow hg.orderOf_eq] at heq
  have he := gpow_injective hg.orderOf_eq heq
  have hr : r' - r ≠ 0 := by
    intro h0
    have : r = r' := (sub_eq_zero.1 h0).symm
    subst this
    exact hne (by simp_all)
  suffices hw : (m - m') * (r' - r)⁻¹ = w by rw [hw]
  have hr' : (r' - r) * (r' - r)⁻¹ = 1 := mul_inv_cancel₀ hr
  linear_combination (r' - r)⁻¹ * he + w * hr'

/-- Pedersen commitments are perfectly hiding for every `h ≠ 1`. -/
theorem hiding_thm [Fact p.Prime] (hg : IsCyclicGroupOfOrder g p) (h : G) (hh : h ≠ 1)
    (m m' : ZMod p) :
    (PMF.uniformOfFintype (ZMod p)).map (fun r => pedersen g h m r) =
      (PMF.uniformOfFintype (ZMod p)).map (fun r => pedersen g h m' r) := by
  obtain ⟨w, rfl⟩ := exists_gpow hg h
  have hw : w ≠ 0 := by rintro rfl; exact hh (by simp)
  -- `r ↦ r + (m - m')/w` turns the second law into the first
  have key : (fun r => pedersen g (g ^ w.val) m r) =
      (fun r => pedersen g (g ^ w.val) m' r) ∘ fun r => r + (m - m') * w⁻¹ := by
    funext r
    simp only [Function.comp_apply, pedersen_gpow hg.orderOf_eq]
    congr 2
    have hw' : w * w⁻¹ = 1 := mul_inv_cancel₀ hw
    linear_combination (m' - m) * hw'
  rw [key, ← PMF.map_comp]
  congr 1
  ext r
  rw [PMF.map_apply]
  rw [tsum_eq_single (r - (m - m') * w⁻¹)]
  · simp [PMF.uniformOfFintype_apply]
  · intro b hb
    have : r ≠ b + (m - m') * w⁻¹ := fun h' => hb (by rw [h']; ring)
    simp [this]


/-! ## KR00 algebra -/

theorem kr00_correct [Fact p.Prime] (hg : IsCyclicGroupOfOrder g p) (x : ZMod p) (hx : x ≠ 0)
    (m r m' : ZMod p) :
    pedersen g (g ^ x.val) m' (kr00TCol x m r m') = pedersen g (g ^ x.val) m r := by
  rw [pedersen_gpow hg.orderOf_eq, pedersen_gpow hg.orderOf_eq, kr00TCol]
  have hx' : x * x⁻¹ = 1 := mul_inv_cancel₀ hx
  congr 2
  linear_combination (m - m') * hx'

theorem kr00_tcol_bijective (x m m' : ZMod p) :
    Function.Bijective fun r => kr00TCol x m r m' := by
  unfold kr00TCol
  exact (Equiv.addRight _).bijective

lemma map_uniform_of_bijective {α β : Type*} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    {f : α → β} (hf : Function.Bijective f) :
    (PMF.uniformOfFintype α).map f = PMF.uniformOfFintype β := by
  classical
  let e := Equiv.ofBijective f hf
  ext b
  rw [PMF.map_apply, tsum_eq_single (e.symm b)]
  · have hb : f (e.symm b) = b := e.apply_symm_apply b
    simp [PMF.uniformOfFintype_apply, Fintype.card_congr e, hb]
  · intro a ha
    have : b ≠ f a := fun h => ha (by rw [h]; exact (e.symm_apply_apply a).symm)
    simp [this]

lemma card_eq [Fintype G] (hg : IsCyclicGroupOfOrder g p) : Fintype.card G = p := by
  rw [← hg.orderOf_eq, orderOf_eq_card_of_forall_mem_zpowers hg.generates, Nat.card_eq_fintype_card]

lemma gpow_bijective [Fintype G] [NeZero p] (hg : IsCyclicGroupOfOrder g p) :
    Function.Bijective fun z : ZMod p => g ^ z.val := by
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨gpow_injective hg.orderOf_eq, by rw [ZMod.card, card_eq hg]⟩

theorem kr00_uniform [Fintype G] [Fact p.Prime] (hg : IsCyclicGroupOfOrder g p) (x : ZMod p)
    (hx : x ≠ 0) (m : ZMod p) :
    (PMF.uniformOfFintype (ZMod p)).map (fun r => pedersen g (g ^ x.val) m r) =
      PMF.uniformOfFintype G := by
  have : (fun r => pedersen g (g ^ x.val) m r) =
      (fun z : ZMod p => g ^ z.val) ∘ fun r => m + x * r := by
    funext r; simp [pedersen_gpow hg.orderOf_eq]
  rw [this]
  refine map_uniform_of_bijective ((gpow_bijective hg).comp ?_)
  have hx' : x * x⁻¹ = 1 := mul_inv_cancel₀ hx
  refine Function.bijective_iff_has_inverse.2 ⟨fun z => (z - m) * x⁻¹, fun r => ?_, fun z => ?_⟩
  · simp only; linear_combination r * hx'
  · simp only; linear_combination (z - m) * hx'

/-! ## The averaging argument shared by the three DLOG reductions -/

lemma bind_true_eq_sum {α : Type*} [Fintype α] [Nonempty α] (f : α → PMF Bool) :
    (PMF.uniformOfFintype α).bind f true = ∑ a, (Fintype.card α : ℝ≥0∞)⁻¹ * f a true := by
  simp [PMF.bind_apply, tsum_fintype, PMF.uniformOfFintype_apply]

lemma bind_finset_eq_sum {α β : Type*} (s : Finset α) (hs : s.Nonempty) (f : α → PMF β) (b : β) :
    (PMF.uniformOfFinset s hs).bind f b = ∑ a ∈ s, (s.card : ℝ≥0∞)⁻¹ * f a b := by
  classical
  rw [PMF.bind_apply, tsum_eq_sum (s := s)]
  · exact Finset.sum_congr rfl fun a ha => by rw [PMF.uniformOfFinset_apply_of_mem hs ha]
  · intro a ha; rw [PMF.uniformOfFinset_apply_of_notMem hs ha, zero_mul]

lemma prob_mono {α : Type*} (μ : PMF α) {P Q : α → Prop} [DecidablePred P] [DecidablePred Q]
    (h : ∀ a ∈ μ.support, P a → Q a) :
    μ.bind (fun a => PMF.pure (decide (P a))) true ≤
      μ.bind (fun a => PMF.pure (decide (Q a))) true := by
  rw [PMF.bind_apply, PMF.bind_apply]
  refine ENNReal.tsum_le_tsum fun a => ?_
  by_cases ha : a ∈ μ.support
  · by_cases hP : P a
    · simp [hP, h a ha hP]
    · simp [hP]
  · rw [PMF.mem_support_iff, not_not] at ha; simp [ha]

/-- If a DLOG adversary `B` answers `0` on `X = 1` and, on `X = g^x ≠ 1`, is correct with
probability at least `W x ≤ 1`, then its advantage is at least the average of `W` over
`x ∈ ℤ_p^*`. -/
lemma dlog_bound [Fact p.Prime] (hg : IsCyclicGroupOfOrder g p) (B : DLogAdversary G p)
    (W : ZMod p → ℝ≥0∞) (hW1 : ∀ x, W x ≤ 1) (hB0 : B 1 = PMF.pure 0)
    (hB : ∀ x, x ≠ 0 → W x ≤ (B (g ^ x.val)).bind (fun x' => PMF.pure (decide (x' = x))) true) :
    ∑ x ∈ Finset.univ.erase (0 : ZMod p), ((p - 1 : ℕ) : ℝ≥0∞)⁻¹ * W x ≤ dlogAdv g p B := by
  classical
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  set q := p - 1 with hq
  have hpq : p = q + 1 := by omega
  have hq0 : (q : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have hqt : (q : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top q
  set S := ∑ x ∈ Finset.univ.erase (0 : ZMod p), W x with hS
  have hcard : (Finset.univ.erase (0 : ZMod p)).card = q := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  have hSq : S ≤ q := by
    calc S ≤ ∑ _x ∈ Finset.univ.erase (0 : ZMod p), (1 : ℝ≥0∞) := Finset.sum_le_sum fun x _ => hW1 x
      _ = q := by simp [hcard]
  rw [← Finset.mul_sum]
  set a := (q : ℝ≥0∞)⁻¹ * S with ha
  have ha1 : a ≤ 1 := by
    calc a = (q : ℝ≥0∞)⁻¹ * S := rfl
      _ ≤ (q : ℝ≥0∞)⁻¹ * q := mul_le_mul_of_nonneg_left hSq zero_le
      _ = 1 := ENNReal.inv_mul_cancel hq0 hqt
  have hSa : S = q * a := by
    rw [ha, ← mul_assoc, ENNReal.mul_inv_cancel hq0 hqt, one_mul]
  -- the advantage as a sum
  unfold dlogAdv dlogGame
  rw [bind_true_eq_sum, ZMod.card, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
  have h0 : (B (g ^ (0 : ZMod p).val)).bind (fun x' => PMF.pure (decide (x' = 0))) true = 1 := by
    simp [hB0]
  rw [h0, mul_one, ← Finset.mul_sum]
  calc a = (p : ℝ≥0∞)⁻¹ * (p * a) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel (by exact_mod_cast (NeZero.ne p))
            (ENNReal.natCast_ne_top p), one_mul]
    _ = (p : ℝ≥0∞)⁻¹ * (a + S) := by rw [hSa, hpq]; push_cast; ring
    _ ≤ (p : ℝ≥0∞)⁻¹ * (1 + S) := mul_le_mul_of_nonneg_left (add_le_add ha1 le_rfl) zero_le
    _ ≤ (p : ℝ≥0∞)⁻¹ + (p : ℝ≥0∞)⁻¹ * ∑ x ∈ Finset.univ.erase 0,
          (B (g ^ x.val)).bind (fun x' => PMF.pure (decide (x' = x))) true := by
        rw [mul_add, mul_one]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun x hx => hB x (Finset.ne_of_mem_erase hx)) zero_le)

/-- The uniform average over `G ∖ {1}` equals the average over `x ∈ ℤ_p^*` of `g^x`. -/
lemma avg_nonOne [Fintype G] [DecidableEq G] [Fact p.Prime] (hg : IsCyclicGroupOfOrder g p)
    (V : G → ℝ≥0∞) :
    ∑ h ∈ Finset.univ.erase (1 : G), ((Finset.univ.erase (1 : G)).card : ℝ≥0∞)⁻¹ * V h =
      ∑ x ∈ Finset.univ.erase (0 : ZMod p), ((p - 1 : ℕ) : ℝ≥0∞)⁻¹ * V (g ^ x.val) := by
  have hc : (Finset.univ.erase (1 : G)).card = p - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, card_eq hg]
  rw [hc]
  symm
  refine Finset.sum_nbij (fun x => g ^ x.val) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro x hx
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hx ⊢
    intro h1; exact hx (gpow_injective hg.orderOf_eq (by simpa using h1))
  · intro x _ y _ hxy; exact gpow_injective hg.orderOf_eq hxy
  · intro h hh
    obtain ⟨w, rfl⟩ := exists_gpow hg h
    refine ⟨w, ?_, rfl⟩
    simp only [Finset.coe_erase, Finset.coe_univ, Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff,
      true_and] at hh ⊢
    rintro rfl; exact hh (by simp)

lemma card_erase_zmod [NeZero p] : (Finset.univ.erase (0 : ZMod p)).card = p - 1 := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]

lemma nonOne_bind [Fintype G] [DecidableEq G] [Fact p.Prime] (hg : IsCyclicGroupOfOrder g p)
    (f : G → PMF Bool) :
    (uniformNonOne G).bind f true =
      ∑ x ∈ Finset.univ.erase (0 : ZMod p), ((p - 1 : ℕ) : ℝ≥0∞)⁻¹ * f (g ^ x.val) true := by
  have hne : (Finset.univ.erase (1 : G)).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      card_eq hg]
    have := (Fact.out : p.Prime).two_le; omega
  rw [uniformNonOne, dif_pos hne, bind_finset_eq_sum, avg_nonOne hg (fun h => f h true)]

lemma nonZero_bind [Fact p.Prime] (f : ZMod p → PMF Bool) :
    (uniformNonZero p).bind f true =
      ∑ x ∈ Finset.univ.erase (0 : ZMod p), ((p - 1 : ℕ) : ℝ≥0∞)⁻¹ * f x true := by
  have hne : (Finset.univ.erase (0 : ZMod p)).Nonempty := by
    rw [← Finset.card_pos, card_erase_zmod]
    have := (Fact.out : p.Prime).two_le; omega
  rw [uniformNonZero, dif_pos hne, bind_finset_eq_sum, card_erase_zmod]

lemma gpow_ne_one [Fact p.Prime] (hg : IsCyclicGroupOfOrder g p) {x : ZMod p} (hx : x ≠ 0) :
    g ^ x.val ≠ 1 := fun h =>
  hx (gpow_injective hg.orderOf_eq (show g ^ x.val = g ^ (0 : ZMod p).val by simpa using h))

/-- From two openings with distinct messages of a commitment under `h = g^x`, the reduction's
output equals `x`. -/
lemma extract_eq [Fact p.Prime] (hg : IsCyclicGroupOfOrder g p) (x m r m' r' : ZMod p)
    (heq : pedersen g (g ^ x.val) m r = pedersen g (g ^ x.val) m' r')
    (hne : (m, r) ≠ (m', r')) : (m - m') * (r' - r)⁻¹ = x :=
  (gpow_injective hg.orderOf_eq (extract hg _ m r m' r' heq hne)).symm

end CCCom

open CCCom

theorem solution {G : Type*} [Group G] [Fintype G] [DecidableEq G] (g : G) (p : ℕ)
    [Fact p.Prime] (hg : IsCyclicGroupOfOrder g p) (A : PedersenBindingAdversary G p) :
    pedersenBindingAdv g p A ≤
      dlogAdv g p (fun X => if X = 1 then PMF.pure 0 else
        (A X).map fun out => (out.2.1.1 - out.2.2.1) * (out.2.2.2 - out.2.1.2)⁻¹) := by
  unfold pedersenBindingAdv pedersenBindingGame
  rw [nonOne_bind hg]
  refine dlog_bound hg _ _ (fun _ => PMF.coe_le_one _ _) (by simp) fun x hx => ?_
  rw [if_neg (gpow_ne_one hg hx), PMF.bind_map]
  refine prob_mono _ fun out _ hw => ?_
  obtain ⟨h0, h1, hm⟩ := hw
  exact extract_eq hg x _ _ _ _ (h0.symm.trans h1) fun h => hm (Prod.ext_iff.1 h).1
