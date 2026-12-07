-- Prove2me | solution 1 for CityOkamoto.okamoto_reset
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-04T22:27:04.676162+00:00
-- url     : https://prove2.me/submissions/f56ac374-4899-4e97-a36c-923aa6953be0

import Mathlib
import Definitions.hex_81.hex_cb.Def_CityOkamoto

open scoped ENNReal
open CryptologyCity CityOkamoto

namespace OkaPfReset

variable {G : Type*} [Group G] {g : G} {p : ℕ}

lemma gpow_add [NeZero p] (hg : orderOf g = p) (a b : ZMod p) :
    g ^ (a + b).val = g ^ a.val * g ^ b.val := by
  rw [← pow_add, ZMod.val_add]
  conv_rhs => rw [← pow_mod_orderOf, hg]

lemma gpow_mul [NeZero p] (hg : orderOf g = p) (a b : ZMod p) :
    (g ^ a.val) ^ b.val = g ^ (a * b).val := by
  rw [← pow_mul, ZMod.val_mul]
  conv_lhs => rw [← pow_mod_orderOf, hg]

lemma gpow_neg [NeZero p] (hg : orderOf g = p) (a : ZMod p) : g ^ (-a).val = (g ^ a.val)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← gpow_add hg, neg_add_cancel, ZMod.val_zero, pow_zero]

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

lemma bind_reparam {α β : Type*} [Fintype α] [Nonempty α] {σ : α → α}
    (hσ : Function.Bijective σ) (f : α → PMF β) :
    (PMF.uniformOfFintype α).bind f = (PMF.uniformOfFintype α).bind (fun a => f (σ a)) := by
  conv_lhs => rw [← map_uniform_of_bijective hσ]
  rw [PMF.bind_map]; rfl


lemma gpow_injective [NeZero p] (hg : orderOf g = p) :
    Function.Injective fun z : ZMod p => g ^ z.val := by
  intro a b hab
  apply ZMod.val_injective
  refine pow_injOn_Iio_orderOf ?_ ?_ hab <;> simp [Set.mem_Iio, hg, ZMod.val_lt]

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

lemma bind_finset_eq_sum {α β : Type*} (s : Finset α) (hs : s.Nonempty) (f : α → PMF β) (b : β) :
    (PMF.uniformOfFinset s hs).bind f b = ∑ a ∈ s, (s.card : ℝ≥0∞)⁻¹ * f a b := by
  classical
  rw [PMF.bind_apply, tsum_eq_sum (s := s)]
  · exact Finset.sum_congr rfl fun a ha => by rw [PMF.uniformOfFinset_apply_of_mem hs ha]
  · intro a ha; rw [PMF.uniformOfFinset_apply_of_notMem hs ha, zero_mul]


variable {St : Type*} [DecidableEq G]

/-- Common prefix: `w, x₁, x₂ ← ℤ_p`, active phase, commit. -/
noncomputable def resetPrefix (g : G) (p : ℕ) [NeZero p]
    (A : OkamotoActiveImpersonator G p St) : PMF (ZMod p × ZMod p × ZMod p × (G × St)) :=
  (PMF.uniformOfFintype (ZMod p)).bind fun w =>
    (PMF.uniformOfFintype (ZMod p)).bind fun x₁ =>
      (PMF.uniformOfFintype (ZMod p)).bind fun x₂ =>
        ((okaView g (g ^ w.val) x₁ x₂ A).bind A.commit).map fun aSt => (w, x₁, x₂, aSt)

/-- Acceptance of a response in the impersonation phase from prefix `ω`. -/
def accω (g : G) (ω : ZMod p × ZMod p × ZMod p × (G × St)) (e : ZMod p)
    (z : ZMod p × ZMod p) : Bool :=
  okamotoAccepts g (g ^ ω.1.val) (g ^ ω.2.1.val * (g ^ ω.1.val) ^ ω.2.2.1.val) ω.2.2.2.1 e z.1 z.2

lemma game_eq [NeZero p] (C : Finset (ZMod p)) (hC : C.Nonempty)
    (A : OkamotoActiveImpersonator G p St) :
    okaActiveGame g p C hC A = (resetPrefix g p A).bind fun ω =>
      (PMF.uniformOfFinset C hC).bind fun e => (A.respond ω.2.2.2.2 e).bind fun z =>
        PMF.pure (accω g ω e z) := by
  unfold okaActiveGame resetPrefix accω
  simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]

lemma fork_eq [NeZero p] (C : Finset (ZMod p)) (hC : C.Nonempty)
    (A : OkamotoActiveImpersonator G p St) :
    okaForkGame g p C hC A = (resetPrefix g p A).bind fun ω =>
      (PMF.uniformOfFinset C hC).bind fun e => (PMF.uniformOfFinset C hC).bind fun e' =>
        (A.respond ω.2.2.2.2 e).bind fun z => (A.respond ω.2.2.2.2 e').bind fun z' =>
          PMF.pure (decide (accω g ω e z = true ∧ accω g ω e' z' = true ∧ e ≠ e')) := by
  unfold okaForkGame resetPrefix okaRewind accω
  simp only [PMF.bind_bind, PMF.bind_map, PMF.map_bind, PMF.pure_map, Function.comp_def]
  congr; funext w; congr; funext x₁; congr; funext x₂; congr; funext st; congr; funext aSt
  congr; funext e; congr; funext e'; congr; funext z; congr; funext z'
  congr 1
  split_ifs with h <;> simp [h]

lemma pair_ge (A : OkamotoActiveImpersonator G p St) (ω : ZMod p × ZMod p × ZMod p × (G × St))
    (e e' : ZMod p) (hne : e ≠ e') :
    (A.respond ω.2.2.2.2 e).bind (fun z => PMF.pure (accω g ω e z)) true *
      (A.respond ω.2.2.2.2 e').bind (fun z => PMF.pure (accω g ω e' z)) true ≤
    (A.respond ω.2.2.2.2 e).bind (fun z => (A.respond ω.2.2.2.2 e').bind fun z' =>
      PMF.pure (decide (accω g ω e z = true ∧ accω g ω e' z' = true ∧ e ≠ e'))) true := by
  simp only [PMF.bind_apply, pure_true]
  rw [← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun z => ?_
  rw [mul_assoc]
  gcongr
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun z' => ?_
  by_cases h1 : accω g ω e z = true
  · by_cases h2 : accω g ω e' z' = true
    · simp [h1, h2, hne]
    · simp [h2]
  · simp [h1]

theorem okamoto_reset [NeZero p] (C : Finset (ZMod p)) (hC : C.Nonempty)
    (A : OkamotoActiveImpersonator G p St) :
    (okaActiveAdv g p C hC A).toReal ^ 2 - (okaActiveAdv g p C hC A).toReal / C.card ≤
      (okaForkGame g p C hC A true).toReal := by
  set ν := resetPrefix g p A
  let f : ZMod p × ZMod p × ZMod p × (G × St) → ZMod p → ℝ≥0∞ := fun ω e =>
    (A.respond ω.2.2.2.2 e).bind (fun z => PMF.pure (accω g ω e z)) true
  have hf : ∀ ω e, f ω e ≤ 1 := fun _ _ => PMF.coe_le_one _ _
  let s : ZMod p × ZMod p × ZMod p × (G × St) → ℝ≥0∞ := fun ω =>
    (PMF.uniformOfFinset C hC).bind (fun e => (A.respond ω.2.2.2.2 e).bind fun z =>
      PMF.pure (accω g ω e z)) true
  have hs1 : ∀ ω, s ω ≤ 1 := fun _ => PMF.coe_le_one _ _
  have hsω : ∀ ω, s ω = ∑ e ∈ C, (C.card : ℝ≥0∞)⁻¹ * f ω e := fun ω => bind_finset_eq_sum _ _ _ _
  let P : ZMod p × ZMod p × ZMod p × (G × St) → ℝ≥0∞ := fun ω => ∑ e ∈ C, ∑ e' ∈ C,
    (C.card : ℝ≥0∞)⁻¹ * (C.card : ℝ≥0∞)⁻¹ * (if e ≠ e' then f ω e * f ω e' else 0)
  have hε : okaActiveAdv g p C hC A = ∑' ω, ν ω * s ω := by
    rw [okaActiveAdv, game_eq, PMF.bind_apply]
  have hD : ∑' ω, ν ω * P ω ≤ okaForkGame g p C hC A true := by
    rw [fork_eq, PMF.bind_apply]
    refine ENNReal.tsum_le_tsum fun ω => ?_
    gcongr
    simp only [bind_finset_eq_sum, P]
    refine Finset.sum_le_sum fun e _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun e' _ => ?_
    split_ifs with h
    · rw [mul_assoc]
      gcongr
      exact pair_ge A ω e e' h
    · simp
  have key : (∑' ω, ν ω * s ω) ^ 2 ≤
      okaForkGame g p C hC A true + (C.card : ℝ≥0∞)⁻¹ * ∑' ω, ν ω * s ω := by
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
  have hε1 : okaActiveAdv g p C hC A ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _)
  have hD1 : okaForkGame g p C hC A true ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _)
  have hk : (C.card : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (by exact_mod_cast hC.card_pos.ne')
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hD1, ENNReal.mul_ne_top hk hε1⟩) key
  rw [ENNReal.toReal_pow, ENNReal.toReal_add hD1 (ENNReal.mul_ne_top hk hε1), ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_natCast] at h
  rw [div_eq_mul_inv]
  linarith

end OkaPfReset

open CityOkamoto CryptologyCity

theorem solution {G : Type*} [Group G] [DecidableEq G] (g : G) (p : ℕ) [Fact p.Prime]
    (hg : IsCyclicGroupOfOrder g p) (C : Finset (ZMod p)) (hC : C.Nonempty)
    {St : Type*} (A : OkamotoActiveImpersonator G p St) :
    (okaActiveAdv g p C hC A).toReal ^ 2 - (okaActiveAdv g p C hC A).toReal / C.card ≤
      (okaForkGame g p C hC A true).toReal :=
  OkaPfReset.okamoto_reset C hC A

