-- Prove2me | solution 1 for P06_AffineNormSeparator
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T21:44:30.903604+00:00
-- url     : https://prove2.me/submissions/0c625f11-eef2-4faf-a8f9-42eaeda97ba4

import Definitions.hex_b6.hex_cd.Def_P06_AffineNormSeparatorModel

namespace AffineNorm
open MvPolynomial

variable {K E σ ι J : Type} [Field K] [AddCommGroup E] [Module K E]

lemma separate (S : Submodule K E) (c : E) (hc : c ∉ S) :
    ∃ ℓ : E →ₗ[K] K, (∀ v ∈ S, ℓ v = 0) ∧ ℓ c = 1 := by
  have hq : S.mkQ c ≠ 0 := by
    rw [Submodule.mkQ_apply, Ne, Submodule.Quotient.mk_eq_zero]
    exact hc
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one K hq
  refine ⟨f.comp S.mkQ, ?_, hf⟩
  intro v hv
  rw [LinearMap.comp_apply, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero S).mpr hv, map_zero]

lemma project [Fintype J] {H : (σ →₀ ℕ) → E} {c : E} {a : J → E}
    {G : J → MvPolynomial σ K} (h : Presents H c a G) :
    ∃ ℓ : E →ₗ[K] K, (∀ j, ℓ (a j) = 0) ∧ ℓ c = 1 ∧
      ∀ d, ℓ (H d) = coeff d (1 : MvPolynomial σ K) := by
  obtain ⟨ℓ, hS, hc⟩ := separate _ _ h.1
  have ha : ∀ j, ℓ (a j) = 0 := fun j => hS _ (Submodule.subset_span ⟨j, rfl⟩)
  refine ⟨ℓ, ha, hc, fun d => ?_⟩
  rw [h.2 d]
  simp [mix, map_sum, ha, hc]

lemma formula (w : ι → K) (s : Finset ι) :
    ∃ p : Formula K ι, p.gates = 4 * s.card + 1 ∧
      ∀ Y : ι → MvPolynomial σ K, p.run Y = ∑ i ∈ s, C (w i) * Y i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨.scalar 0, by simp [Formula.gates], by simp [Formula.run]⟩
  | @insert i s hi ih =>
    obtain ⟨p, hp, he⟩ := ih
    refine ⟨.add (.mul (.scalar (w i)) (.source i)) p, ?_, fun Y => ?_⟩
    · simp only [Formula.gates, hp, Finset.card_insert_of_notMem hi]
      omega
    · simp [Formula.run, he, Finset.sum_insert hi]

variable [Fintype ι] (α : ι → E) (F : ι → MvPolynomial σ K)

lemma extract [Fintype J] (c : E) (a : J → E) (G : J → MvPolynomial σ K)
    (h : Presents (mix α F) c a G) :
    ∃ ℓ : E →ₗ[K] K, (∀ j, ℓ (a j) = 0) ∧ ℓ c = 1 ∧ Certificate (ℓ ∘ α) F := by
  obtain ⟨ℓ, ha, hc, he⟩ := project h
  have iden : (∑ i, C ((ℓ ∘ α) i) * F i) = 1 := by
    apply MvPolynomial.ext
    intro d
    simp only [coeff_sum, coeff_C_mul, Function.comp_apply]
    simpa only [mix, map_sum, map_smul, smul_eq_mul, mul_comm] using he d
  obtain ⟨p, hp, ev⟩ := formula (σ := σ) (ℓ ∘ α) Finset.univ
  exact ⟨ℓ, ha, hc, iden, p, hp, ev, by rw [ev]; simp, (ev F).trans iden⟩

lemma outside {H : (σ →₀ ℕ) → E} (ℓ : E →ₗ[K] K)
    (he : ∀ d, ℓ (H d) = coeff d (1 : MvPolynomial σ K)) :
    H 0 ∉ Submodule.span K (H '' {d | d ≠ 0}) := by
  classical
  have hk : Submodule.span K (H '' {d | d ≠ 0}) ≤ LinearMap.ker ℓ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨d, hd, rfl⟩
    change d ≠ 0 at hd
    rw [SetLike.mem_coe, LinearMap.mem_ker, he, coeff_one, if_neg (Ne.symm hd)]
  intro h0
  have eq := LinearMap.mem_ker.mp (hk h0)
  simp [he, coeff_one] at eq

lemma collect (hc : mix α F 0 ∉ Submodule.span K (mix α F '' {d | d ≠ 0})) :
    Admits K (mix α F) := by
  classical
  let s := (Finset.univ.biUnion fun i => (F i).support).erase 0
  let a : s → E := fun j => mix α F j.val
  let G : s → MvPolynomial σ K := fun j => monomial j.val 1
  refine ⟨s, inferInstance, mix α F 0, a, G, fun h => hc (Submodule.span_mono ?_ h), ?_⟩
  · rintro _ ⟨j, rfl⟩
    exact ⟨j.val, (Finset.mem_erase.mp j.property).1, rfl⟩
  intro d
  by_cases hd : d ∈ s
  · have hn := (Finset.mem_erase.mp hd).1
    rw [coeff_one, if_neg (Ne.symm hn), zero_smul, zero_add]
    unfold mix
    rw [Finset.sum_eq_single (s := Finset.univ) (f := fun j : s => coeff d (G j) • a j) ⟨d, hd⟩]
    · simp [G, coeff_monomial, a, mix]
    · intro j _ hj
      have hne : j.val ≠ d := fun e => hj (Subtype.ext e)
      simp [G, coeff_monomial, hne]
    · simp
  · have hz : mix a G d = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      have hne : j.val ≠ d := fun e => hd (e ▸ j.property)
      simp [G, coeff_monomial, hne]
    rw [hz, add_zero, coeff_one]
    by_cases h0 : d = 0
    · simp [h0]
    rw [if_neg (Ne.symm h0), zero_smul]
    apply Finset.sum_eq_zero
    intro i hi
    have hni : d ∉ (F i).support := fun hm => hd (Finset.mem_erase.mpr
      ⟨h0, Finset.mem_biUnion.mpr ⟨i, hi, hm⟩⟩)
    rw [notMem_support_iff.mp hni, zero_smul]

end AffineNorm

open AffineNorm MvPolynomial

theorem solution : AffineNorm.Statement := by
  intro K E σ ι _ _ _ _ α F
  have forward : Admits K (mix α F) → ∃ ℓ : E →ₗ[K] K,
      ∀ d, ℓ (mix α F d) = coeff d (1 : MvPolynomial σ K) := by
    rintro ⟨J, inst, c, a, G, h⟩
    obtain ⟨ℓ, _, _, he⟩ := project h
    exact ⟨ℓ, he⟩
  refine ⟨fun c a G h => extract α F c a G h, ⟨?_, collect α F⟩, forward, ?_⟩
  · intro h
    obtain ⟨ℓ, he⟩ := forward h
    exact outside ℓ he
  · rintro ⟨ℓ, he⟩
    exact collect α F (outside ℓ he)
