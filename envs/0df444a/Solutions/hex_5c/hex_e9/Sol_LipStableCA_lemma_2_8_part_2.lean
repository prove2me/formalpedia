-- Prove2me | solution 1 for LipStableCA.lemma_2_8_part_2
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:33:08.871062+00:00
-- url     : https://prove2.me/submissions/92b6f0d9-cbe2-422e-bc53-d2fd4e451375

import Definitions.hex_cc.hex_d8.Def_LipStableCA_emd
open MeasureTheory

open LipStableCA

private theorem costs_nonneg {n m : ℕ} (p q : Alloc n m → ℝ) :
    BddBelow {c | ∃ γ, IsCoupling p q γ ∧ c = couplingCost γ} := by
  refine ⟨0, ?_⟩
  rintro _ ⟨γ,hγ,rfl⟩
  exact Finset.sum_nonneg fun x _ => mul_nonneg (hγ.1 x) (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => abs_nonneg _)

private theorem costs_ne {n m : ℕ} {p q : Alloc n m → ℝ} (hp : IsLaw p) (hq : IsLaw q) :
    Set.Nonempty {c | ∃ γ, IsCoupling p q γ ∧ c = couplingCost γ} := by
  refine ⟨_, fun x => p x.1 * q x.2, ⟨fun x => mul_nonneg (hp.1 _) (hq.1 _), ?_, ?_⟩, rfl⟩
  · intro S; simp only [← Finset.mul_sum, hq.2, mul_one]
  · intro T; simp only [← Finset.sum_mul, hp.2, one_mul]

private abbrev Joint (n m : ℕ) := Alloc n m × Alloc n m → ℝ
private abbrev LawPair (n m : ℕ) := (Alloc n m → ℝ) × (Alloc n m → ℝ)

private noncomputable def transport (n m : ℕ) : Joint n m →ₗ[ℝ] (LawPair n m × ℝ) where
  toFun γ := ((fun S => ∑ T, γ (S,T),fun T => ∑ S, γ (S,T)),couplingCost γ)
  map_add' γ δ := by
    ext <;> simp [couplingCost, add_mul, Finset.sum_add_distrib]
  map_smul' c γ := by
    ext <;> simp [couplingCost,Finset.mul_sum,mul_assoc]

private def attainable (n m : ℕ) : Set (LawPair n m × ℝ) := transport n m '' Set.Icc 0 1

private theorem compact_attain (n m : ℕ) : IsCompact (attainable n m) :=
  isCompact_Icc.image (transport n m).continuous_of_finiteDimensional

private theorem cost_set {n m : ℕ} {p q : Alloc n m → ℝ} (hp : IsLaw p) :
    {c | ∃ γ, IsCoupling p q γ ∧ c = couplingCost γ} =
      Prod.snd '' (attainable n m ∩ {x | x.1 = (p,q)}) := by
  ext c
  constructor
  · rintro ⟨γ,hγ,rfl⟩
    have hu : γ ≤ 1 := by
      rintro ⟨S,T⟩
      have hl := Finset.single_le_sum (f := fun T => γ (S,T)) (fun _ _ => hγ.1 _) (Finset.mem_univ T)
      rw [hγ.2.1] at hl
      exact hl.trans ((Finset.single_le_sum (f := p) (fun _ _ => hp.1 _) (Finset.mem_univ S)).trans hp.2.le)
    exact ⟨transport n m γ,⟨⟨γ,⟨hγ.1,hu⟩,rfl⟩,Prod.ext (funext hγ.2.1) (funext hγ.2.2)⟩,rfl⟩
  · rintro ⟨x,⟨⟨γ,hγ,rfl⟩,hx⟩,rfl⟩
    have hh : (transport n m γ).1 = (p,q) := hx
    exact ⟨γ,⟨hγ.1,congrFun (congrArg Prod.fst hh),congrFun (congrArg Prod.snd hh)⟩,rfl⟩

private theorem optimal_attained {n m : ℕ} {p q : Alloc n m → ℝ} (hp : IsLaw p) (hq : IsLaw q) :
    ((p,q),emd p q) ∈ attainable n m := by
  have hcompact : IsCompact {c | ∃ γ, IsCoupling p q γ ∧ c = couplingCost γ} := by
    rw [cost_set hp]
    exact ((compact_attain n m).inter_right (isClosed_eq continuous_fst continuous_const)).image continuous_snd
  have h := hcompact.sInf_mem (costs_ne hp hq)
  rw [cost_set hp] at h
  obtain ⟨⟨r,c⟩,⟨hr,hpq⟩,hc⟩ := h
  change r = (p,q) at hpq
  subst r
  change c = _ at hc
  rw [← cost_set hp] at hc
  rwa [show emd p q = c from hc.symm]

private theorem attainable_cost {n m : ℕ} (p q : Alloc n m → ℝ) (c : ℝ)
    (h : ((p,q),c) ∈ attainable n m) : emd p q ≤ c := by
  obtain ⟨γ,hγ,h⟩ := h
  refine csInf_le (costs_nonneg _ _) ⟨γ,⟨hγ.1,?_,?_⟩,?_⟩
  · exact congrFun (congrArg (fun x => x.1.1) h)
  · exact congrFun (congrArg (fun x => x.1.2) h)
  · exact (congrArg Prod.snd h).symm

private theorem measurable_emd {n m : ℕ} {Λ : Type*} [MeasurableSpace Λ]
    (μ ν : Λ → Alloc n m → ℝ) (hμ : ∀ l, IsLaw (μ l)) (hν : ∀ l, IsLaw (ν l))
    (hp : Measurable (fun l => (μ l,ν l))) : Measurable fun l => emd (μ l) (ν l) := by
  apply measurable_of_Iic
  intro c
  let K := Prod.fst '' (attainable n m ∩ {x | x.2 ≤ c})
  have hk : IsCompact K := ((compact_attain n m).inter_right
    (isClosed_le continuous_snd continuous_const)).image continuous_fst
  have he : (fun l => emd (μ l) (ν l)) ⁻¹' Set.Iic c = (fun l => (μ l,ν l)) ⁻¹' K := by
    ext l
    constructor
    · intro h; exact ⟨_,⟨optimal_attained (hμ l) (hν l),h⟩,rfl⟩
    · rintro ⟨⟨p,b⟩,⟨hh,hb⟩,he⟩
      change p = (μ l,ν l) at he
      subst p
      exact (attainable_cost _ _ b hh).trans hb
  rw [he]
  exact hp hk.isClosed.measurableSet

theorem solution {n m : ℕ} {Λ : Type*} [MeasurableSpace Λ] (ρ : Measure Λ)
    [IsProbabilityMeasure ρ] (μ ν : Λ → Alloc n m → ℝ) (hμ : ∀ l, IsLaw (μ l)) (hν : ∀ l, IsLaw (ν l))
    (hμm : ∀ T, Measurable fun l => μ l T) (hνm : ∀ T, Measurable fun l => ν l T) :
    Integrable (fun l => emd (μ l) (ν l)) ρ ∧
      emd (fun T => ∫ l, μ l T ∂ρ) (fun T => ∫ l, ν l T ∂ρ) ≤ ∫ l, emd (μ l) (ν l) ∂ρ := by
  let F := fun l => ((μ l,ν l),emd (μ l) (ν l))
  have hp : Measurable (fun l => (μ l,ν l)) := (measurable_pi_lambda _ hμm).prodMk (measurable_pi_lambda _ hνm)
  have hf : Measurable F := hp.prodMk (measurable_emd μ ν hμ hν hp)
  have hall : ∀ l, F l ∈ attainable n m := fun l => optimal_attained (hμ l) (hν l)
  have hcompact := compact_attain n m
  obtain ⟨C,hC⟩ := hcompact.exists_bound_of_continuousOn (f := id) continuousOn_id
  have hi : Integrable F ρ := (integrable_const C).mono' hf.aestronglyMeasurable
    (Filter.Eventually.of_forall fun l => hC _ (hall l))
  have hc : Convex ℝ (attainable n m) := (convex_Icc _ _).linear_image (transport n m)
  have h := hc.integral_mem hcompact.isClosed (Filter.Eventually.of_forall hall) hi
  have hμi : Integrable μ ρ := hi.fst.fst
  have hνi : Integrable ν ρ := hi.fst.snd
  have hp' : (∫ l, μ l ∂ρ) = fun T => ∫ l, μ l T ∂ρ := by
    funext T; exact eval_integral (f := μ) (integrable_pi_iff.mp hμi) T
  have hq' : (∫ l, ν l ∂ρ) = fun T => ∫ l, ν l T ∂ρ := by
    funext T; exact eval_integral (f := ν) (integrable_pi_iff.mp hνi) T
  have hd : Integrable (fun l => emd (μ l) (ν l)) ρ := hi.snd
  unfold F at h
  rw [integral_pair (hμi.prodMk hνi) hd,integral_pair hμi hνi,hp',hq'] at h
  exact ⟨hd,attainable_cost _ _ _ h⟩
