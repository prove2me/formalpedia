-- Prove2me | solution 1 for CryptologyCity.schnorr_passive_security
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-11-28T22:28:20.874716+00:00
-- url     : https://prove2.me/submissions/511fef39-99ba-4915-b1d8-12cc1f9517b1

import Definitions.hex_74.hex_6d.Def_CryptologyCity_DLogIdentification

open scoped ENNReal
open CryptologyCity

namespace CCId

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


lemma gpow_neg [NeZero p] (hg : orderOf g = p) (a : ZMod p) : g ^ (-a).val = (g ^ a.val)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← gpow_add hg, neg_add_cancel, ZMod.val_zero, pow_zero]

theorem schnorr_correct [NeZero p] (hg : IsCyclicGroupOfOrder g p) [DecidableEq G] (x r e : ZMod p) :
    schnorrAccepts g (g ^ x.val) (g ^ r.val) e (r + e * x) = true := by
  simp only [schnorrAccepts, decide_eq_true_eq, gpow_mul hg.orderOf_eq, ← gpow_add hg.orderOf_eq]
  ring_nf

theorem schnorr_special_soundness [Fact p.Prime] [DecidableEq G] (hg : IsCyclicGroupOfOrder g p)
    (h a : G) (e z e' z' : ZMod p) (h₁ : schnorrAccepts g h a e z = true)
    (h₂ : schnorrAccepts g h a e' z' = true) (hne : e ≠ e') :
    h = g ^ ((z - z') * (e - e')⁻¹).val := by
  obtain ⟨w, rfl⟩ := exists_gpow hg h
  obtain ⟨v, rfl⟩ := exists_gpow hg a
  simp only [schnorrAccepts, decide_eq_true_eq, gpow_mul hg.orderOf_eq,
    ← gpow_add hg.orderOf_eq] at h₁ h₂
  have e₁ := gpow_injective hg.orderOf_eq h₁
  have e₂ := gpow_injective hg.orderOf_eq h₂
  have hd : e - e' ≠ 0 := sub_ne_zero.2 hne
  have hd' : (e - e') * (e - e')⁻¹ = 1 := mul_inv_cancel₀ hd
  suffices hw : (z - z') * (e - e')⁻¹ = w by rw [hw]
  linear_combination (e - e')⁻¹ * (e₁ - e₂) + w * hd'

theorem schnorr_hvzk [NeZero p] (hg : IsCyclicGroupOfOrder g p) (C : Finset (ZMod p))
    (hC : C.Nonempty) (x : ZMod p) :
    schnorrHonestTranscript g p C hC x = schnorrSimTranscript g p C hC (g ^ x.val) := by
  unfold schnorrHonestTranscript schnorrSimTranscript
  rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod p)), PMF.bind_comm (PMF.uniformOfFintype (ZMod p))]
  congr 1; funext e
  -- reparametrize `z = r + e x`
  have hbij : Function.Bijective fun r : ZMod p => r + e * x := (Equiv.addRight _).bijective
  have hU := map_uniform_of_bijective hbij
  conv_rhs => rw [← hU, PMF.bind_map]
  congr 1; funext r
  simp only [Function.comp_apply]
  congr 2
  rw [gpow_mul hg.orderOf_eq, ← gpow_neg hg.orderOf_eq, ← gpow_add hg.orderOf_eq]
  congr 2; ring

theorem schnorr_commitment_uniform [Fintype G] [Fact p.Prime] (hg : IsCyclicGroupOfOrder g p)
    (C : Finset (ZMod p)) (hC : C.Nonempty) (x : ZMod p) (a : G) :
    (schnorrHonestTranscript g p C hC x).map Prod.fst a = (p : ℝ≥0∞)⁻¹ := by
  unfold schnorrHonestTranscript
  rw [PMF.map_bind]
  simp only [PMF.map_bind, PMF.pure_map, PMF.bind_const]
  rw [show (fun r : ZMod p => PMF.pure (g ^ r.val)) = PMF.pure ∘ (fun r : ZMod p => g ^ r.val) from rfl,
    PMF.bind_pure_comp, map_uniform_of_bijective (gpow_bijective hg), PMF.uniformOfFintype_apply,
    card_eq hg]

theorem okamoto_correct [NeZero p] [DecidableEq G] (hg : IsCyclicGroupOfOrder g p) (g₂ : G)
    (x₁ x₂ r₁ r₂ e : ZMod p) :
    okamotoAccepts g g₂ (g ^ x₁.val * g₂ ^ x₂.val) (g ^ r₁.val * g₂ ^ r₂.val) e
      (r₁ + e * x₁) (r₂ + e * x₂) = true := by
  obtain ⟨w, rfl⟩ := exists_gpow hg g₂
  simp only [okamotoAccepts, decide_eq_true_eq, gpow_mul hg.orderOf_eq, ← gpow_add hg.orderOf_eq]
  congr 2; ring

theorem okamoto_special_soundness [Fact p.Prime] [DecidableEq G] (hg : IsCyclicGroupOfOrder g p)
    (g₂ X A : G) (e z₁ z₂ e' z₁' z₂' : ZMod p)
    (h₁ : okamotoAccepts g g₂ X A e z₁ z₂ = true) (h₂ : okamotoAccepts g g₂ X A e' z₁' z₂' = true)
    (hne : e ≠ e') :
    X = g ^ ((z₁ - z₁') * (e - e')⁻¹).val * g₂ ^ ((z₂ - z₂') * (e - e')⁻¹).val := by
  obtain ⟨w, rfl⟩ := exists_gpow hg g₂
  obtain ⟨u, rfl⟩ := exists_gpow hg X
  obtain ⟨v, rfl⟩ := exists_gpow hg A
  simp only [okamotoAccepts, decide_eq_true_eq, gpow_mul hg.orderOf_eq,
    ← gpow_add hg.orderOf_eq] at h₁ h₂ ⊢
  have e₁ := gpow_injective hg.orderOf_eq h₁
  have e₂ := gpow_injective hg.orderOf_eq h₂
  have hd : e - e' ≠ 0 := sub_ne_zero.2 hne
  have hd' : (e - e') * (e - e')⁻¹ = 1 := mul_inv_cancel₀ hd
  congr 2
  linear_combination (-(e - e')⁻¹) * (e₁ - e₂) - u * hd'

theorem okamoto_commitment_uniform [Fintype G] [Fact p.Prime] (hg : IsCyclicGroupOfOrder g p)
    (g₂ : G) (a : G) :
    ((PMF.uniformOfFintype (ZMod p)).bind fun r₁ =>
      (PMF.uniformOfFintype (ZMod p)).bind fun r₂ =>
        PMF.pure (g ^ r₁.val * g₂ ^ r₂.val)) a = (p : ℝ≥0∞)⁻¹ := by
  rw [PMF.bind_comm]
  have : ∀ r₂ : ZMod p, ((PMF.uniformOfFintype (ZMod p)).bind fun r₁ =>
      PMF.pure (g ^ r₁.val * g₂ ^ r₂.val)) = PMF.uniformOfFintype G := by
    intro r₂
    obtain ⟨w, rfl⟩ := exists_gpow hg g₂
    have hb : Function.Bijective fun r₁ : ZMod p => g ^ r₁.val * (g ^ w.val) ^ r₂.val := by
      have : (fun r₁ : ZMod p => g ^ r₁.val * (g ^ w.val) ^ r₂.val) =
          (fun z : ZMod p => g ^ z.val) ∘ fun r₁ => r₁ + w * r₂ := by
        funext r₁; simp [gpow_mul hg.orderOf_eq, gpow_add hg.orderOf_eq]
      rw [this]; exact (gpow_bijective hg).comp (Equiv.addRight _).bijective
    rw [show (fun r₁ : ZMod p => PMF.pure (g ^ r₁.val * (g ^ w.val) ^ r₂.val)) =
      PMF.pure ∘ (fun r₁ : ZMod p => g ^ r₁.val * (g ^ w.val) ^ r₂.val) from rfl,
      PMF.bind_pure_comp, map_uniform_of_bijective hb]
  simp only [this, PMF.bind_const, PMF.uniformOfFintype_apply, card_eq hg]


/-! ## The Reset Lemma and passive security of Schnorr -/

lemma two_mul_le_sq_add_sq {a b : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤) :
    2 * (a * b) ≤ a ^ 2 + b ^ 2 := by
  lift a to NNReal using ha
  lift b to NNReal using hb
  have : (2 * (a * b) : NNReal) ≤ a ^ 2 + b ^ 2 := by
    rw [← NNReal.coe_le_coe]; push_cast; nlinarith [sq_nonneg ((a : ℝ) - b)]
  exact_mod_cast this

/-- Jensen for `t ↦ t²` over a `PMF`, for `[0, 1]`-valued functions. -/
lemma sq_tsum_le {Ω : Type*} (ν : PMF Ω) (s : Ω → ℝ≥0∞) (hs : ∀ ω, s ω ≤ 1) :
    (∑' ω, ν ω * s ω) ^ 2 ≤ ∑' ω, ν ω * s ω ^ 2 := by
  have hsum : ∑' ω, ν ω = 1 := ν.tsum_coe
  have hfin : ∀ ω, s ω ≠ ⊤ := fun ω => ne_top_of_le_ne_top ENNReal.one_ne_top (hs ω)
  have hL : (∑' ω, ν ω * s ω) ^ 2 = ∑' ω, ∑' ω', ν ω * ν ω' * (s ω * s ω') := by
    rw [sq, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun ω => ?_
    rw [← ENNReal.tsum_mul_left]
    exact tsum_congr fun ω' => by ring
  have hR1 : ∑' ω, ν ω * s ω ^ 2 = ∑' ω, ∑' ω', ν ω * ν ω' * s ω ^ 2 := by
    refine tsum_congr fun ω => ?_
    rw [show (fun ω' => ν ω * ν ω' * s ω ^ 2) = fun ω' => ν ω * s ω ^ 2 * ν ω' from
      funext fun ω' => by ring, ENNReal.tsum_mul_left, hsum, mul_one]
  have hR2 : ∑' ω, ν ω * s ω ^ 2 = ∑' ω, ∑' ω', ν ω * ν ω' * s ω' ^ 2 := by
    rw [hR1, ENNReal.tsum_comm]
    exact tsum_congr fun ω => tsum_congr fun ω' => by ring
  have h2 : (2 : ℝ≥0∞) * (∑' ω, ν ω * s ω) ^ 2 ≤ 2 * ∑' ω, ν ω * s ω ^ 2 := by
    calc (2 : ℝ≥0∞) * (∑' ω, ν ω * s ω) ^ 2
        = ∑' ω, ∑' ω', ν ω * ν ω' * (2 * (s ω * s ω')) := by
          rw [hL, ← ENNReal.tsum_mul_left]
          exact tsum_congr fun ω => by
            rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun ω' => by ring
      _ ≤ ∑' ω, ∑' ω', ν ω * ν ω' * (s ω ^ 2 + s ω' ^ 2) :=
          ENNReal.tsum_le_tsum fun ω => ENNReal.tsum_le_tsum fun ω' =>
            by gcongr; exact two_mul_le_sq_add_sq (hfin ω) (hfin ω')
      _ = ∑' ω, ν ω * s ω ^ 2 + ∑' ω, ν ω * s ω ^ 2 := by
          nth_rewrite 2 [hR2]
          rw [hR1, ← ENNReal.tsum_add]
          exact tsum_congr fun ω => by rw [← ENNReal.tsum_add]; exact tsum_congr fun ω' => by ring
      _ = 2 * ∑' ω, ν ω * s ω ^ 2 := by rw [two_mul]
  exact (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).1 h2

/-- The counting step of the Reset Lemma: with `k = 1/|C|` and `s = k Σ_{e ∈ C} f(e)`,
`s² ≤ k² Σ_{e ≠ e'} f(e) f(e') + k s`. -/
lemma pair_bound {ι : Type*} [DecidableEq ι] (C : Finset ι) (f : ι → ℝ≥0∞) (hf : ∀ e, f e ≤ 1) :
    (∑ e ∈ C, (C.card : ℝ≥0∞)⁻¹ * f e) ^ 2 ≤
      (∑ e ∈ C, ∑ e' ∈ C, (C.card : ℝ≥0∞)⁻¹ * (C.card : ℝ≥0∞)⁻¹ *
        (if e ≠ e' then f e * f e' else 0)) +
      (C.card : ℝ≥0∞)⁻¹ * ∑ e ∈ C, (C.card : ℝ≥0∞)⁻¹ * f e := by
  set k := (C.card : ℝ≥0∞)⁻¹
  rw [sq, Finset.sum_mul_sum]
  calc ∑ e ∈ C, ∑ e' ∈ C, k * f e * (k * f e')
      = ∑ e ∈ C, ∑ e' ∈ C, (k * k * (if e ≠ e' then f e * f e' else 0) +
          (if e = e' then k * k * (f e * f e') else 0)) := by
        refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun e' _ => ?_
        by_cases h : e = e'
        · subst h; simp only [ne_eq, not_true_eq_false, if_false, mul_zero, zero_add, if_true]; ring
        · simp only [ne_eq, h, not_false_eq_true, if_true, if_false, add_zero]; ring
    _ = (∑ e ∈ C, ∑ e' ∈ C, k * k * (if e ≠ e' then f e * f e' else 0)) +
          ∑ e ∈ C, k * k * (f e * f e) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun e he => ?_
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq, if_pos he]
    _ ≤ _ := by
        gcongr
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun e _ => ?_
        calc k * k * (f e * f e) = k * (k * (f e * f e)) := by ring
          _ ≤ k * (k * (f e * 1)) := by gcongr; exact hf e
          _ = k * (k * f e) := by rw [mul_one]

lemma pure_true (b : Bool) : (PMF.pure b) true = if b then 1 else 0 := by
  cases b <;> simp

variable [DecidableEq G]

/-- The common prefix of the passive game (after HVZK) and of the rewinding reduction:
`x ← ℤ_p`, simulated transcripts for `g^x`, and the commit phase. -/
noncomputable def resetPrefix (g : G) (p : ℕ) [NeZero p] (C : Finset (ZMod p)) (hC : C.Nonempty)
    {St : Type*} (A : SchnorrPassiveImpersonator G p St) : PMF (ZMod p × (G × St)) :=
  (PMF.uniformOfFintype (ZMod p)).bind fun x =>
    ((iidPMF (schnorrSimTranscript g p C hC (g ^ x.val)) A.n).bind fun ts =>
      A.commit (g ^ x.val) ts).map fun aSt => (x, aSt)

lemma game_eq [NeZero p] (hg : IsCyclicGroupOfOrder g p) (C : Finset (ZMod p)) (hC : C.Nonempty)
    {St : Type*} (A : SchnorrPassiveImpersonator G p St) :
    schnorrPassiveGame g p C hC A = (resetPrefix g p C hC A).bind fun ω =>
      (PMF.uniformOfFinset C hC).bind fun e => (A.respond ω.2.2 e).bind fun z =>
        PMF.pure (schnorrAccepts g (g ^ ω.1.val) ω.2.1 e z) := by
  unfold schnorrPassiveGame resetPrefix
  simp only [schnorr_hvzk hg C hC, PMF.bind_bind, PMF.bind_map, Function.comp_def]

lemma rewind_eq [NeZero p] (C : Finset (ZMod p)) (hC : C.Nonempty)
    {St : Type*} (A : SchnorrPassiveImpersonator G p St) :
    dlogGame g p (schnorrRewind g p C hC A) = (resetPrefix g p C hC A).bind fun ω =>
      (PMF.uniformOfFinset C hC).bind fun e => (PMF.uniformOfFinset C hC).bind fun e' =>
        (A.respond ω.2.2 e).bind fun z => (A.respond ω.2.2 e').bind fun z' =>
          PMF.pure (decide ((if schnorrAccepts g (g ^ ω.1.val) ω.2.1 e z ∧
            schnorrAccepts g (g ^ ω.1.val) ω.2.1 e' z' ∧ e ≠ e'
              then (z - z') * (e - e')⁻¹ else 0) = ω.1)) := by
  unfold dlogGame schnorrRewind resetPrefix
  simp only [PMF.bind_bind, PMF.bind_map, PMF.pure_bind, Function.comp_def]


lemma bind_finset_eq_sum {α β : Type*} (s : Finset α) (hs : s.Nonempty) (f : α → PMF β) (b : β) :
    (PMF.uniformOfFinset s hs).bind f b = ∑ a ∈ s, (s.card : ℝ≥0∞)⁻¹ * f a b := by
  classical
  rw [PMF.bind_apply, tsum_eq_sum (s := s)]
  · exact Finset.sum_congr rfl fun a ha => by rw [PMF.uniformOfFinset_apply_of_mem hs ha]
  · intro a ha; rw [PMF.uniformOfFinset_apply_of_notMem hs ha, zero_mul]

/-- From one shared state, two accepting answers to distinct challenges give `x`; so the
probability that the rewound runs extract `x` is at least the product of the two acceptance
probabilities. -/
lemma extract_ge [Fact p.Prime] (hg : IsCyclicGroupOfOrder g p) {St : Type*}
    (A : SchnorrPassiveImpersonator G p St) (x : ZMod p) (a : G) (st : St) (e e' : ZMod p)
    (hne : e ≠ e') :
    (A.respond st e).bind (fun z => PMF.pure (schnorrAccepts g (g ^ x.val) a e z)) true *
      (A.respond st e').bind (fun z => PMF.pure (schnorrAccepts g (g ^ x.val) a e' z)) true ≤
    (A.respond st e).bind (fun z => (A.respond st e').bind fun z' =>
      PMF.pure (decide ((if schnorrAccepts g (g ^ x.val) a e z ∧
            schnorrAccepts g (g ^ x.val) a e' z' ∧ e ≠ e'
              then (z - z') * (e - e')⁻¹ else 0) = x))) true := by
  simp only [PMF.bind_apply, pure_true]
  rw [← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun z => ?_
  rw [mul_assoc]
  gcongr
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun z' => ?_
  by_cases h1 : schnorrAccepts g (g ^ x.val) a e z = true
  · by_cases h2 : schnorrAccepts g (g ^ x.val) a e' z' = true
    · have hw : (z - z') * (e - e')⁻¹ = x :=
        (gpow_injective hg.orderOf_eq (show (fun w : ZMod p => g ^ w.val) x =
          (fun w : ZMod p => g ^ w.val) ((z - z') * (e - e')⁻¹) from
            schnorr_special_soundness hg _ a e z e' z' h1 h2 hne)).symm
      simp [h1, h2, hne, hw]
    · simp [h2]
  · simp [h1]

/-- **Reset Lemma** for the Schnorr protocol under passive attack, in its sharp form:
`ε² - ε/|C| ≤ Adv^dl(schnorrRewind A)`, where `ε = Adv^{imp-pa}(A)`. -/
theorem schnorr_reset [Fact p.Prime] (hg : IsCyclicGroupOfOrder g p) (C : Finset (ZMod p))
    (hC : C.Nonempty) {St : Type*} (A : SchnorrPassiveImpersonator G p St) :
    (schnorrPassiveAdv g p C hC A).toReal ^ 2 - (schnorrPassiveAdv g p C hC A).toReal / C.card ≤
      (dlogAdv g p (schnorrRewind g p C hC A)).toReal := by
  set ν := resetPrefix g p C hC A
  let f : ZMod p × (G × St) → ZMod p → ℝ≥0∞ := fun ω e =>
    (A.respond ω.2.2 e).bind (fun z => PMF.pure (schnorrAccepts g (g ^ ω.1.val) ω.2.1 e z)) true
  have hf : ∀ ω e, f ω e ≤ 1 := fun _ _ => PMF.coe_le_one _ _
  let s : ZMod p × (G × St) → ℝ≥0∞ := fun ω =>
    (PMF.uniformOfFinset C hC).bind (fun e => (A.respond ω.2.2 e).bind fun z =>
      PMF.pure (schnorrAccepts g (g ^ ω.1.val) ω.2.1 e z)) true
  have hs1 : ∀ ω, s ω ≤ 1 := fun _ => PMF.coe_le_one _ _
  have hsω : ∀ ω, s ω = ∑ e ∈ C, (C.card : ℝ≥0∞)⁻¹ * f ω e := fun ω => bind_finset_eq_sum _ _ _ _
  let P : ZMod p × (G × St) → ℝ≥0∞ := fun ω => ∑ e ∈ C, ∑ e' ∈ C,
    (C.card : ℝ≥0∞)⁻¹ * (C.card : ℝ≥0∞)⁻¹ * (if e ≠ e' then f ω e * f ω e' else 0)
  have hε : schnorrPassiveAdv g p C hC A = ∑' ω, ν ω * s ω := by
    rw [schnorrPassiveAdv, game_eq hg, PMF.bind_apply]
  have hD : ∑' ω, ν ω * P ω ≤ dlogAdv g p (schnorrRewind g p C hC A) := by
    rw [dlogAdv, rewind_eq, PMF.bind_apply]
    refine ENNReal.tsum_le_tsum fun ω => ?_
    gcongr
    simp only [bind_finset_eq_sum, P]
    refine Finset.sum_le_sum fun e _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun e' _ => ?_
    split_ifs with h
    · rw [mul_assoc]
      gcongr
      exact extract_ge hg A ω.1 ω.2.1 ω.2.2 e e' h
    · simp
  have key : (∑' ω, ν ω * s ω) ^ 2 ≤
      dlogAdv g p (schnorrRewind g p C hC A) + (C.card : ℝ≥0∞)⁻¹ * ∑' ω, ν ω * s ω := by
    calc (∑' ω, ν ω * s ω) ^ 2 ≤ ∑' ω, ν ω * s ω ^ 2 := sq_tsum_le ν s hs1
      _ ≤ ∑' ω, ν ω * (P ω + (C.card : ℝ≥0∞)⁻¹ * s ω) := by
          refine ENNReal.tsum_le_tsum fun ω => ?_
          gcongr
          rw [hsω ω]
          exact pair_bound C (f ω) (hf ω)
      _ = ∑' ω, ν ω * P ω + (C.card : ℝ≥0∞)⁻¹ * ∑' ω, ν ω * s ω := by
          rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
          exact tsum_congr fun ω => by ring
      _ ≤ _ := by gcongr
  rw [← hε] at key
  have hε1 : schnorrPassiveAdv g p C hC A ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _)
  have hD1 : dlogAdv g p (schnorrRewind g p C hC A) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _)
  have hk : (C.card : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (by exact_mod_cast hC.card_pos.ne')
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hD1, ENNReal.mul_ne_top hk hε1⟩) key
  rw [ENNReal.toReal_pow, ENNReal.toReal_add hD1 (ENNReal.mul_ne_top hk hε1), ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_natCast] at h
  rw [div_eq_mul_inv]
  linarith

/-- **Passive security of the Schnorr identification protocol** [BP02, Reset Lemma]: if the
impersonator wins with probability `ε ≥ 1/|C|`, the rewinding reduction solves DLOG with
probability at least `(ε - 1/|C|)²`. -/
theorem schnorr_passive_security [Fact p.Prime] (hg : IsCyclicGroupOfOrder g p)
    (C : Finset (ZMod p)) (hC : C.Nonempty) {St : Type*} (A : SchnorrPassiveImpersonator G p St)
    (hε : 1 / (C.card : ℝ) ≤ (schnorrPassiveAdv g p C hC A).toReal) :
    ((schnorrPassiveAdv g p C hC A).toReal - 1 / C.card) ^ 2 ≤
      (dlogAdv g p (schnorrRewind g p C hC A)).toReal := by
  have h := schnorr_reset hg C hC A
  set ε := (schnorrPassiveAdv g p C hC A).toReal
  set c := (C.card : ℝ)
  have hc : 0 ≤ 1 / c := by positivity
  have h1 : 1 / c * (1 / c) ≤ ε * (1 / c) := mul_le_mul_of_nonneg_right hε hc
  have h2 : ε / c = ε * (1 / c) := by ring
  nlinarith

end CCId

open CCId

theorem solution {G : Type*} [Group G] [DecidableEq G] (g : G) (p : ℕ)
    [Fact p.Prime] (hg : IsCyclicGroupOfOrder g p) (C : Finset (ZMod p)) (hC : C.Nonempty)
    {St : Type*} (A : SchnorrPassiveImpersonator G p St)
    (hε : 1 / (C.card : ℝ) ≤ (schnorrPassiveAdv g p C hC A).toReal) :
    ((schnorrPassiveAdv g p C hC A).toReal - 1 / C.card) ^ 2 ≤
      (dlogAdv g p (schnorrRewind g p C hC A)).toReal :=
  CCId.schnorr_passive_security hg C hC A hε
