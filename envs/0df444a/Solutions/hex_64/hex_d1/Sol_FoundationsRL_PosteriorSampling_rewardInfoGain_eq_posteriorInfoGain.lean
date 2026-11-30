-- Prove2me | solution 1 for FoundationsRL.PosteriorSampling.rewardInfoGain_eq_posteriorInfoGain
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T06:33:56.370226+00:00
-- url     : https://prove2.me/submissions/e2dc96b2-125a-4e2c-8ca8-e1d62299b853

import Mathlib
import Definitions.hex_67.hex_a5.Def_FoundationsRL_PosteriorSampling_infoGain
import Theorems.hex_6a.hex_c0.Thm_FoundationsRL_PosteriorSampling_roundLaw_select_posterior
import Theorems.hex_81.hex_48.Thm_FoundationsRL_PosteriorSampling_roundLaw_chain
import Theorems.hex_6f.hex_86.Thm_FoundationsRL_PosteriorSampling_kl_symmetry

open MeasureTheory ProbabilityTheory BanditAlgorithm InformationTheory
open scoped ENNReal

namespace FoundationsRL.PosteriorSampling.CSym

/-! ### KL divergence on a finite type -/

lemma ac_iff_fin {A : ℕ} (μ ν : Measure (Fin A)) :
    μ ≪ ν ↔ ∀ x, ν {x} = 0 → μ {x} = 0 := by
  constructor
  · intro h x hx; exact h hx
  · intro h
    refine Measure.AbsolutelyContinuous.mk fun s _ hs => ?_
    have hs' : s = ⋃ x ∈ s, ({x} : Set (Fin A)) := by simp
    rw [hs', measure_biUnion_null_iff (Set.to_countable s)]
    intro x hx
    exact h x (measure_mono_null (Set.singleton_subset_iff.2 hx) hs)

lemma rnDeriv_fin {A : ℕ} (μ ν : Measure (Fin A)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμν : μ ≪ ν) (x : Fin A) (hx : ν {x} ≠ 0) : μ.rnDeriv ν x = μ {x} / ν {x} := by
  have h1 := Measure.setLIntegral_rnDeriv hμν ({x} : Set (Fin A))
  rw [lintegral_singleton] at h1
  rw [ENNReal.eq_div_iff hx (measure_ne_top _ _), mul_comm, h1]

lemma klDiv_fin {A : ℕ} (μ ν : Measure (Fin A)) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    klDiv μ ν = if ∀ x, ν {x} = 0 → μ {x} = 0 then
      ∑ x, ν {x} * ENNReal.ofReal (klFun (μ {x} / ν {x}).toReal) else ∞ := by
  classical
  rw [klDiv_eq_lintegral_klFun]
  by_cases h : ∀ x, ν {x} = 0 → μ {x} = 0
  · have hac : μ ≪ ν := (ac_iff_fin μ ν).2 h
    rw [if_pos hac, if_pos h, lintegral_fintype]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : ν {x} = 0
    · simp [hx]
    · rw [rnDeriv_fin μ ν hac x hx, mul_comm]
  · have hac : ¬ μ ≪ ν := fun hh => h ((ac_iff_fin μ ν).1 hh)
    rw [if_neg hac, if_neg h]

lemma measurable_klDiv_fin {β : Type*} [MeasurableSpace β] {A : ℕ} (κ : Kernel β (Fin A))
    [IsFiniteKernel κ] (ν : Measure (Fin A)) [IsFiniteMeasure ν] :
    Measurable fun b => klDiv (κ b) ν := by
  classical
  have : (fun b => klDiv (κ b) ν) = fun b => if ∀ x, ν {x} = 0 → κ b {x} = 0 then
      ∑ x, ν {x} * ENNReal.ofReal (klFun (κ b {x} / ν {x}).toReal) else ∞ := by
    funext b; exact klDiv_fin _ _
  rw [this]
  refine Measurable.ite ?_ ?_ measurable_const
  · have : {b | ∀ x, ν {x} = 0 → κ b {x} = 0} = ⋂ x, {b | ν {x} = 0 → κ b {x} = 0} := by
      ext b; simp
    rw [this]
    refine MeasurableSet.iInter fun x => ?_
    by_cases hx : ν {x} = 0
    · simp only [hx, true_implies]
      exact (Kernel.measurable_coe κ (measurableSet_singleton x)) (measurableSet_singleton 0)
    · simp [hx]
  · refine Finset.measurable_sum _ fun x _ => ?_
    refine Measurable.const_mul ?_ _
    refine ENNReal.measurable_ofReal.comp ?_
    refine measurable_klFun.comp ?_
    exact ((Kernel.measurable_coe κ (measurableSet_singleton x)).div_const _).ennreal_toReal

/-! ### Finite partitions -/

lemma lintegral_partition {α ι : Type*} [MeasurableSpace α] [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (P : Measure α)
    (g : α → ι) (hg : Measurable g) (f : α → ℝ≥0∞) :
    ∫⁻ z, f z ∂P = ∑ i, ∫⁻ z in {z | g z = i}, f z ∂P := by
  have hU : (⋃ i, g ⁻¹' {i}) = Set.univ := by ext z; simp
  have hd : Pairwise (Function.onFun Disjoint fun i => {z | g z = i}) := by
    intro i j hij
    exact Set.disjoint_left.2 fun z hi hj => hij (hi.symm.trans hj)
  have := lintegral_iUnion (μ := P) (fun i => hg (measurableSet_singleton i)) hd f
  rw [hU, Measure.restrict_univ, tsum_fintype] at this
  exact this

abbrev W (A : ℕ) : Type := Fin A × (Fin A → ℝ)

lemma cond_lintegral {α : Type*} [MeasurableSpace α] (P : Measure α) (S : Set α)
    (f : α → ℝ≥0∞) : ∫⁻ z, f z ∂(ProbabilityTheory.cond P S) = (P S)⁻¹ * ∫⁻ z in S, f z ∂P := by
  rw [ProbabilityTheory.cond, lintegral_smul_measure, smul_eq_mul]

/-! ### The per-decision symmetry identity -/

lemma per_decision {A : ℕ} [NeZero A] (P : Measure (RoundOutcome A)) [IsProbabilityMeasure P]
    (a : Fin A) (hS : P {z | z.1 = a} ≠ 0) (q : Measure (Fin A)) [IsProbabilityMeasure q]
    (κa : Kernel ℝ (Fin A)) [IsMarkovKernel κa]
    (hq : ∀ B : Set (Fin A), MeasurableSet B →
      P ({z | z.1 = a} ∩ {z | z.2.2.1 ∈ B}) = P {z | z.1 = a} * q B)
    (hk : ∀ B : Set (ℝ × Fin A), MeasurableSet B →
      P ({z | z.1 = a} ∩ {z | (z.2.1, z.2.2.1) ∈ B}) =
        ∫⁻ z in {z | z.1 = a}, κa z.2.1 (Prod.mk z.2.1 ⁻¹' B) ∂P) :
    ∑ a', P {z : RoundOutcome A | z.1 = a ∧ z.2.2.1 = a'} *
        klDiv ((ProbabilityTheory.cond P {z : RoundOutcome A | z.1 = a ∧ z.2.2.1 = a'}).map (fun z => z.2.1))
          ((ProbabilityTheory.cond P {z : RoundOutcome A | z.1 = a}).map (fun z => z.2.1)) =
      ∫⁻ z in {z | z.1 = a}, klDiv (κa z.2.1) q ∂P := by
  set S : Set (RoundOutcome A) := {z | z.1 = a} with hSdef
  have hSm : MeasurableSet S := measurable_fst (measurableSet_singleton a)
  set c := P S with hc
  have hct : c ≠ ∞ := measure_ne_top _ _
  set Pc := ProbabilityTheory.cond P S
  haveI : IsProbabilityMeasure Pc := cond_isProbabilityMeasure hS
  set φ : RoundOutcome A → Fin A × ℝ := fun z => (z.2.2.1, z.2.1) with hφ
  have hφm : Measurable φ := by fun_prop
  set ρ := Pc.map φ with hρ
  haveI : IsProbabilityMeasure ρ := Measure.isProbabilityMeasure_map hφm.aemeasurable
  have hsnd : ρ.snd = Pc.map (fun z => z.2.1) := by
    rw [Measure.snd, hρ, Measure.map_map measurable_snd hφm]; rfl
  have hfst : ρ.fst = q := by
    ext B hB
    rw [Measure.fst_apply hB, hρ, Measure.map_apply hφm (measurable_fst hB),
      cond_apply hSm]
    have : S ∩ φ ⁻¹' (Prod.fst ⁻¹' B) = S ∩ {z | z.2.2.1 ∈ B} := rfl
    rw [this, hq B hB, ← mul_assoc, ENNReal.inv_mul_cancel hS hct, one_mul]
  have hT : ∀ a', MeasurableSet {z : RoundOutcome A | z.1 = a ∧ z.2.2.1 = a'} := fun a' =>
    hSm.inter ((measurable_fst.comp (measurable_snd.comp measurable_snd))
      (measurableSet_singleton a'))
  have hPT : ∀ a', P {z : RoundOutcome A | z.1 = a ∧ z.2.2.1 = a'} = c * q {a'} := fun a' =>
    hq {a'} (measurableSet_singleton a')
  -- conditional kernel at atoms
  have hck : ∀ a', q {a'} ≠ 0 → ρ.condKernel a' =
      (ProbabilityTheory.cond P {z : RoundOutcome A | z.1 = a ∧ z.2.2.1 = a'}).map (fun z => z.2.1) := by
    intro a' ha'
    ext s hs
    have hfa : ρ.fst {a'} ≠ 0 := by rwa [hfst]
    rw [Measure.IsCondKernel.apply_of_ne_zero _ _ hfa, hfst,
      Measure.map_apply (by fun_prop) hs, cond_apply (hT a'), hρ,
      Measure.map_apply hφm ((measurableSet_singleton a').prod hs), cond_apply hSm, hPT]
    have hset : S ∩ φ ⁻¹' ({a'} ×ˢ s) =
        {z : RoundOutcome A | z.1 = a ∧ z.2.2.1 = a'} ∩ (fun z => z.2.1) ⁻¹' s := by
      ext z; simp [hφ, S, and_assoc]
    rw [hset, ENNReal.mul_inv (Or.inl hS) (Or.inl hct)]
    ring
  -- LHS as an integral against ρ.fst
  have hL : ∑ a', P {z : RoundOutcome A | z.1 = a ∧ z.2.2.1 = a'} *
        klDiv ((ProbabilityTheory.cond P {z : RoundOutcome A | z.1 = a ∧ z.2.2.1 = a'}).map (fun z => z.2.1))
          ((ProbabilityTheory.cond P {z : RoundOutcome A | z.1 = a}).map (fun z => z.2.1)) =
      c * ∫⁻ x, klDiv (ρ.condKernel x) ρ.snd ∂ρ.fst := by
    rw [lintegral_fintype, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [hPT, hfst]
    by_cases ha' : q {a'} = 0
    · simp [ha']
    · rw [hck a' ha', hsnd]; ring
  -- disintegration of the swapped law
  have hsw : ρ.map Prod.swap = (ρ.map Prod.swap).fst ⊗ₘ (κa.map id) := by
    rw [Measure.fst_map_swap, Kernel.map_id]
    ext B hB
    rw [Measure.map_apply measurable_swap hB, Measure.compProd_apply hB, hρ,
      Measure.map_apply hφm (measurable_swap hB), hsnd,
      lintegral_map (Kernel.measurable_kernel_prodMk_left hB) (by fun_prop),
      cond_apply hSm, cond_lintegral]
    have : S ∩ φ ⁻¹' (Prod.swap ⁻¹' B) = S ∩ {z | (z.2.1, z.2.2.1) ∈ B} := rfl
    rw [this, hk B hB]
  have hae := ProbabilityTheory.eq_condKernel_of_measure_eq_compProd (κa.map id) hsw
  rw [Measure.fst_map_swap, Kernel.map_id] at hae
  have hsymm := kl_symmetry ρ
  rw [hL, hsymm, lintegral_congr_ae (hae.mono fun r hr => by rw [← hr]), hfst, hsnd,
    lintegral_map (measurable_klDiv_fin κa q) (by fun_prop), cond_lintegral, ← mul_assoc,
    ENNReal.mul_inv_cancel hS hct, one_mul]

/-! ### The identity at a fixed history -/

lemma fixed_history {A : ℕ} [NeZero A] (P : Measure (RoundOutcome A)) [IsProbabilityMeasure P]
    (K : Measure (Fin A)) [IsProbabilityMeasure K] (post : Measure (W A))
    [IsProbabilityMeasure post] (η : Kernel (Fin A × ℝ) (W A)) [IsMarkovKernel η]
    (H1 : P.map (fun z => (z.1, z.2.2)) = K.prod post)
    (H2 : P.map (fun z => ((z.1, z.2.1), z.2.2)) = (P.map (fun z => (z.1, z.2.1))) ⊗ₘ η) :
    ∫⁻ z, klDiv ((ProbabilityTheory.cond P {z' : RoundOutcome A | z'.1 = z.1 ∧ z'.2.2.1 = z.2.2.1}).map
        (fun z => z.2.1)) ((ProbabilityTheory.cond P {z' : RoundOutcome A | z'.1 = z.1}).map (fun z => z.2.1)) ∂P =
      ∫⁻ z, klDiv ((η (z.1, z.2.1)).map Prod.fst) (post.map Prod.fst) ∂P := by
  set q := post.map Prod.fst with hqdef
  haveI : IsProbabilityMeasure q := Measure.isProbabilityMeasure_map measurable_fst.aemeasurable
  have hm1 : Measurable (fun z : RoundOutcome A => (z.1, z.2.2)) := by fun_prop
  have hF : Measurable (fun z : RoundOutcome A => ((z.1, z.2.1), z.2.2)) := by fun_prop
  have hY : Measurable (fun z : RoundOutcome A => (z.1, z.2.1)) := by fun_prop
  rw [lintegral_partition P Prod.fst measurable_fst, lintegral_partition P Prod.fst measurable_fst]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hSm : MeasurableSet {z : RoundOutcome A | z.1 = a} :=
    measurable_fst (measurableSet_singleton a)
  -- LHS on the slice
  have hLHS : ∫⁻ z in {z | z.1 = a}, klDiv ((ProbabilityTheory.cond P {z' : RoundOutcome A | z'.1 = z.1 ∧
        z'.2.2.1 = z.2.2.1}).map (fun z => z.2.1))
        ((ProbabilityTheory.cond P {z' : RoundOutcome A | z'.1 = z.1}).map (fun z => z.2.1)) ∂P =
      ∑ a', P {z : RoundOutcome A | z.1 = a ∧ z.2.2.1 = a'} *
        klDiv ((ProbabilityTheory.cond P {z : RoundOutcome A | z.1 = a ∧ z.2.2.1 = a'}).map (fun z => z.2.1))
          ((ProbabilityTheory.cond P {z : RoundOutcome A | z.1 = a}).map (fun z => z.2.1)) := by
    rw [lintegral_partition _ (fun z : RoundOutcome A => z.2.2.1) (by fun_prop)]
    refine Finset.sum_congr rfl fun a' _ => ?_
    have hT : MeasurableSet {z : RoundOutcome A | z.2.2.1 = a'} :=
      (measurable_fst.comp (measurable_snd.comp measurable_snd)) (measurableSet_singleton a')
    rw [Measure.restrict_restrict hT]
    rw [setLIntegral_congr_fun (hT.inter hSm) (fun z hz => by
      simp only [Set.mem_inter_iff, Set.mem_setOf_eq] at hz
      rw [hz.1, hz.2]), setLIntegral_const, mul_comm]
    congr 2
    ext z; simp [and_comm]
  rw [hLHS]
  -- RHS on the slice
  set κa : Kernel ℝ (Fin A) :=
    (η.comap (fun r => (a, r)) (measurable_const.prodMk measurable_id)).map Prod.fst with hκa
  rw [setLIntegral_congr_fun hSm (g := fun z => klDiv (κa z.2.1) q) (fun z hz => by
    simp only [Set.mem_setOf_eq] at hz
    dsimp only
    rw [hκa, Kernel.map_apply _ measurable_fst, Kernel.comap_apply, hz])]
  haveI : IsMarkovKernel κa := by rw [hκa]; exact Kernel.IsMarkovKernel.map _ measurable_fst
  have hPS : P {z : RoundOutcome A | z.1 = a} = K {a} := by
    have := congrArg (fun m => m ({a} ×ˢ Set.univ)) H1
    try dsimp only at this
    rw [Measure.map_apply hm1 ((measurableSet_singleton a).prod MeasurableSet.univ),
      Measure.prod_prod, measure_univ, mul_one] at this
    rw [← this]; congr 1; ext z; simp
  by_cases hS : P {z : RoundOutcome A | z.1 = a} = 0
  · rw [Measure.restrict_eq_zero.2 hS, lintegral_zero_measure]
    refine Finset.sum_eq_zero fun a' _ => ?_
    rw [measure_mono_null (fun z hz => hz.1) hS, zero_mul]
  refine per_decision P a hS q κa ?_ ?_
  · intro B hB
    have := congrArg (fun m => m ({a} ×ˢ (Prod.fst ⁻¹' B))) H1
    try dsimp only at this
    rw [Measure.map_apply hm1 ((measurableSet_singleton a).prod (measurable_fst hB)),
      Measure.prod_prod] at this
    rw [hPS, hqdef, Measure.map_apply measurable_fst hB, ← this]
    congr 1
  · intro B hB
    set E : Set ((Fin A × ℝ) × W A) := {x | x.1.1 = a ∧ (x.1.2, x.2.1) ∈ B} with hE
    have hEm : MeasurableSet E :=
      (measurable_fst.comp measurable_fst (measurableSet_singleton a)).inter
        (((measurable_snd.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)) hB)
    have := congrArg (fun m => m E) H2
    try dsimp only at this
    rw [Measure.map_apply hF hEm, Measure.compProd_apply hEm,
      lintegral_map (Kernel.measurable_kernel_prodMk_left hEm) hY] at this
    have hset : {z : RoundOutcome A | z.1 = a} ∩ {z | (z.2.1, z.2.2.1) ∈ B} =
        (fun z : RoundOutcome A => ((z.1, z.2.1), z.2.2)) ⁻¹' E := by
      ext z; simp [hE]
    rw [hset, this, ← lintegral_indicator hSm]
    refine lintegral_congr fun z => ?_
    by_cases hz : z.1 = a
    · rw [Set.indicator_of_mem (show z ∈ {z : RoundOutcome A | z.1 = a} from hz), hκa,
        Kernel.map_apply' _ measurable_fst _ (measurable_prodMk_left hB), Kernel.comap_apply]
      congr 1
      · rw [hz]
      · ext w; simp [hE, hz]
    · rw [Set.indicator_of_notMem (show z ∉ {z : RoundOutcome A | z.1 = a} from hz)]
      have : Prod.mk (z.1, z.2.1) ⁻¹' E = ∅ := by
        ext w; simp [hE, hz]
      rw [this, measure_empty]

end FoundationsRL.PosteriorSampling.CSym

open FoundationsRL.PosteriorSampling FoundationsRL.PosteriorSampling.CSym

theorem solution {A : ℕ} [NeZero A] (μ : Measure (BanditModel A)) [IsProbabilityMeasure μ] (sel : OptimalSelection A) (π : BanditPolicy A) (t : ℕ) :
    ∀ᵐ h ∂histLaw μ π t, rewardInfoGain μ sel π t h = posteriorInfoGain μ sel π t h := by
  filter_upwards [roundLaw_select_posterior μ sel π t, roundLaw_chain μ sel π t] with h h1 h2
  exact fixed_history (roundLaw μ sel π t h) (π.select t h) (posterior μ sel π t h)
    ((posterior μ sel π (t + 1)).comap (fun y => appendRound h y)
      (measurable_appendRound.comp (measurable_const.prodMk measurable_id))) h1 h2
