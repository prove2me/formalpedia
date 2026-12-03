-- Prove2me | solution 1 for HellingerSubadd.termII_after_lemmaA11
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T20:40:22.986926+00:00
-- url     : https://prove2.me/submissions/183fdcc5-fa45-4b44-93a1-f8eb11a125f0

import Mathlib
import Definitions.hex_5d.hex_ee.Def_HellingerSubadd_hellinger
import Definitions.hex_a7.hex_e3.Def_HellingerSubadd_seqLaw
import Definitions.hex_2a.hex_e8.Def_HellingerSubadd_condKLSum
import Definitions.hex_b5.hex_fe.Def_HellingerSubadd_hellingerSq
import Definitions.hex_9e.hex_0f.Def_HellingerSubadd_mixKernel
import Definitions.hex_f0.hex_41.Def_HellingerSubadd_condHellingerSum



open MeasureTheory ProbabilityTheory
open scoped ENNReal
open InformationTheory

private noncomputable def pushAt {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (κ : Kernel α β) (r : α × β → γ) (hr : Measurable r) : Kernel α γ :=
  (κ ⊗ₖ Kernel.deterministic r hr).map Prod.snd

private theorem pushAt_apply {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSingletonClass γ] (κ : Kernel α β) [IsSFiniteKernel κ]
    (r : α × β → γ) (hr : Measurable r) (a : α) :
    pushAt κ r hr a = (κ a).map (fun b => r (a,b)) := by
  have hra : Measurable (fun b => r (a,b)) := hr.comp measurable_prodMk_left
  ext s hs
  rw [pushAt, Kernel.map_apply' _ measurable_snd _ hs, Kernel.compProd_deterministic_apply hr (measurable_snd hs),
    Measure.map_apply hra hs]
  rfl

private theorem markov_pushAt {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSingletonClass γ] (κ : Kernel α β) [IsMarkovKernel κ]
    (r : α × β → γ) (hr : Measurable r) : IsMarkovKernel (pushAt κ r hr) := by
  constructor
  intro a
  rw [pushAt_apply κ r hr a]
  exact Measure.isProbabilityMeasure_map (hr.comp measurable_prodMk_left).aemeasurable

private theorem joint_pushAt {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSingletonClass γ] (μ : Measure α) [IsFiniteMeasure μ]
    (κ : Kernel α β) [IsMarkovKernel κ] (r : α × β → γ) (hr : Measurable r) :
    μ ⊗ₘ pushAt κ r hr = (μ ⊗ₘ κ).map (fun p => (p.1,r p)) := by
  have : IsMarkovKernel (pushAt κ r hr) := markov_pushAt κ r hr
  have hf : Measurable (fun p : α × β => (p.1,r p)) := measurable_fst.prodMk hr
  ext s hs
  rw [Measure.compProd_apply hs, Measure.map_apply hf hs, Measure.compProd_apply (hf hs)]
  congr with a
  have hra : Measurable (fun b => r (a,b)) := hr.comp measurable_prodMk_left
  rw [pushAt_apply κ r hr a, Measure.map_apply hra (measurable_prodMk_left hs)]
  rfl

private theorem joint_density_countably_generated
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace.CountableOrCountablyGenerated α β]
    (μ : Measure α) [IsFiniteMeasure μ] (κ η : Kernel α β)
    [IsMarkovKernel κ] [IsMarkovKernel η] (h : μ ⊗ₘ κ ≪ μ ⊗ₘ η) :
    (μ ⊗ₘ κ).rnDeriv (μ ⊗ₘ η) =ᵐ[μ ⊗ₘ η] fun p => κ.rnDeriv η p.1 p.2 := by
  have hae : ∀ᵐ a ∂μ, κ a = (η.withDensity (κ.rnDeriv η)) a := by
    filter_upwards [h.kernel_of_compProd] with a ha
    exact (Kernel.withDensity_rnDeriv_eq ha).symm
  have heq := Measure.compProd_congr hae
  rw [Measure.compProd_withDensity (Kernel.measurable_rnDeriv κ η)] at heq
  rw [heq]
  exact Measure.rnDeriv_withDensity _ (Kernel.measurable_rnDeriv κ η)

private theorem bounded_integral_kl_of_compProd_countably_generated
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace.CountableOrCountablyGenerated α β]
    (μ : Measure α) [IsFiniteMeasure μ] (κ η : Kernel α β)
    [IsMarkovKernel κ] [IsMarkovKernel η] (h : μ ⊗ₘ κ ≪ μ ⊗ₘ η)
    (G : α → ℝ≥0∞) (hG : ∀ᵐ x ∂μ, klDiv (κ x) (η x) ≤ G x) :
    klDiv (μ ⊗ₘ κ) (μ ⊗ₘ η) ≤ ∫⁻ x, G x ∂μ := by
  rw [klDiv_eq_lintegral_klFun_of_ac h]
  have hd := joint_density_countably_generated μ κ η h
  calc
    _ = ∫⁻ p, ENNReal.ofReal (klFun ((κ.rnDeriv η p.1 p.2).toReal)) ∂(μ ⊗ₘ η) := by
      apply lintegral_congr_ae
      filter_upwards [hd] with x hx using by rw [hx]
    _ = ∫⁻ x, ∫⁻ y, ENNReal.ofReal (klFun ((κ.rnDeriv η x y).toReal)) ∂(η x) ∂μ := by
      exact Measure.lintegral_compProd (by fun_prop)
    _ ≤ _ := by
      apply lintegral_mono_ae
      filter_upwards [hG, h.kernel_of_compProd] with x hx ha
      rw [klDiv_eq_lintegral_klFun_of_ac ha] at hx
      refine le_trans (le_of_eq ?_) hx
      apply lintegral_congr_ae
      filter_upwards [Kernel.rnDeriv_eq_rnDeriv_measure (κ := κ) (η := η) (a := x)] with y hy
      rw [hy]

private theorem klDiv_map_preserve_rnDeriv
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (P Q : Measure α) [IsFiniteMeasure P] [IsFiniteMeasure Q] (h : P ≪ Q)
    (f : α → β) (hf : Measurable f) (s : β → ℝ≥0∞) (hs : Measurable s)
    (he : ∀ x, s (f x) = P.rnDeriv Q x) :
    klDiv (P.map f) (Q.map f) = klDiv P Q := by
  have hw : P.map f = (Q.map f).withDensity s := by
    ext t ht
    rw [Measure.map_apply hf ht, ← Measure.withDensity_rnDeriv_eq P Q h, withDensity_apply _ (hf ht),
      withDensity_apply _ ht, ← lintegral_indicator ht, lintegral_map (hs.indicator ht) hf,
      ← lintegral_indicator (hf ht)]
    congr 1
    funext x
    by_cases hx : f x ∈ t <;> simp [hx, he, Set.mem_preimage]
  have hd : (P.map f).rnDeriv (Q.map f) =ᵐ[Q.map f] s := by
    rw [hw]
    exact Measure.rnDeriv_withDensity _ hs
  rw [klDiv_eq_lintegral_klFun_of_ac (h.map hf), klDiv_eq_lintegral_klFun_of_ac h]
  calc
    _ = ∫⁻ y, ENNReal.ofReal (klFun (s y).toReal) ∂(Q.map f) := by
      apply lintegral_congr_ae
      filter_upwards [hd] with y hy using by rw [hy]
    _ = _ := by
      have hg : Measurable (fun y => ENNReal.ofReal (klFun (s y).toReal)) :=
        (measurable_klFun.comp hs.ennreal_toReal).ennreal_ofReal
      rw [lintegral_map hg hf]
      simp_rw [he]

/-- One-step Kullback-Leibler bound with a measurable envelope; no countable-generation condition on the original output. -/
theorem klDiv_compProd_le_envelope
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [IsFiniteMeasure μ] (κ η : Kernel α β)
    [IsMarkovKernel κ] [IsMarkovKernel η]
    (G : α → ℝ≥0∞) (hm : Measurable G) (hG : ∀ᵐ x ∂μ, klDiv (κ x) (η x) ≤ G x) :
    klDiv (μ ⊗ₘ κ) (μ ⊗ₘ η) ≤ ∫⁻ x, G x ∂μ := by
  by_cases htop : (∫⁻ x, G x ∂μ) = ∞
  · rw [htop]
    exact le_top
  have hac : ∀ᵐ x ∂μ, κ x ≪ η x := by
    filter_upwards [hG, ae_lt_top hm htop] with x hx hx'
    by_contra hh
    rw [klDiv_of_not_ac hh] at hx
    exact (not_lt_of_ge hx) hx'
  have hj := Measure.AbsolutelyContinuous.compProd_right hac
  let r := (μ ⊗ₘ κ).rnDeriv (μ ⊗ₘ η)
  have hr : Measurable r := Measure.measurable_rnDeriv _ _
  let K := pushAt κ r hr
  let H := pushAt η r hr
  have : IsMarkovKernel K := markov_pushAt κ r hr
  have : IsMarkovKernel H := markov_pushAt η r hr
  have hK : μ ⊗ₘ K = (μ ⊗ₘ κ).map (fun p => (p.1,r p)) := joint_pushAt μ κ r hr
  have hH : μ ⊗ₘ H = (μ ⊗ₘ η).map (fun p => (p.1,r p)) := joint_pushAt μ η r hr
  have hf : Measurable (fun p : α × β => (p.1,r p)) := measurable_fst.prodMk hr
  have hKH : μ ⊗ₘ K ≪ μ ⊗ₘ H := by rw [hK,hH]; exact hj.map hf
  have hG' : ∀ᵐ x ∂μ, klDiv (K x) (H x) ≤ G x := by
    filter_upwards [hG] with x hx
    have hrx : Measurable (fun y => r (x,y)) := hr.comp measurable_prodMk_left
    dsimp only [K,H]
    rw [pushAt_apply κ r hr,pushAt_apply η r hr]
    exact (klDiv_map_le _ _ hrx).trans hx
  have hEq := klDiv_map_preserve_rnDeriv _ _ hj _ hf Prod.snd measurable_snd (fun _ => rfl)
  rw [← hEq, ← hK, ← hH]
  exact bounded_integral_kl_of_compProd_countably_generated μ K H hKH G hG'



open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal



open MeasureTheory ProbabilityTheory InformationTheory Finset Preorder
open scoped ENNReal

section Sequential

variable {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
  (κ η : (k : ℕ) → Kernel (Π i : Iic k, X i) (X (k + 1)))
  [∀ k, IsMarkovKernel (κ k)] [∀ k, IsMarkovKernel (η k)]

private theorem seqLaw_succ_map (x₀ : Π i : Iic 0, X i) (n : ℕ) :
    HellingerSubadd.seqLaw κ (n+1) x₀ =
      (HellingerSubadd.seqLaw κ n x₀ ⊗ₘ κ n).map
        ((IicProdIoc n (n+1)) ∘ Prod.map id (MeasurableEquiv.piSingleton n)) := by
  have hpi : Measurable (MeasurableEquiv.piSingleton (X := X) n) := by fun_prop
  have hi : Measurable (IicProdIoc (X := X) n (n+1)) := by fun_prop
  have hp : Measurable (Prod.map (id : (Π i : Iic n, X i) → (Π i : Iic n, X i))
      (MeasurableEquiv.piSingleton (X := X) n)) := measurable_id.prodMap hpi
  simp only [HellingerSubadd.seqLaw]
  rw [Kernel.partialTraj_succ_of_le (κ := κ) (Nat.zero_le n), Kernel.map_apply _ hi,
    Kernel.comp_apply, ← Measure.compProd_eq_comp_prod, Measure.compProd_map hpi,
    Measure.map_map hi hp]

private theorem measurable_prefix (n k : ℕ) (hk : k ≤ n)
    (G : (k : ℕ) → (Π i : Iic k, X i) → ℝ≥0∞) (hg : Measurable (G k)) :
    Measurable (fun x : Π i : Iic n, X i => G k (frestrictLe₂ hk x)) :=
  hg.comp (by fun_prop)

theorem seqKL_le_sum_envelope (x₀ : Π i : Iic 0, X i) (n : ℕ)
    (G : (k : ℕ) → (Π i : Iic k, X i) → ℝ≥0∞)
    (hGm : ∀ k < n, Measurable (G k))
    (hG : ∀ k < n, ∀ x, klDiv (κ k x) (η k x) ≤ G k x) :
    klDiv (HellingerSubadd.seqLaw κ n x₀) (HellingerSubadd.seqLaw η n x₀) ≤
      ∑ k : Fin n, ∫⁻ x, G k x ∂(HellingerSubadd.seqLaw κ k x₀) := by
  induction n with
  | zero => simp [HellingerSubadd.seqLaw, Kernel.partialTraj_self]
  | succ n ih =>
    have hf : Measurable ((IicProdIoc (X := X) n (n+1)) ∘ Prod.map id (MeasurableEquiv.piSingleton (X := X) n)) := by
      exact (by fun_prop : Measurable (IicProdIoc (X := X) n (n+1))).comp
        (measurable_id.prodMap (by fun_prop))
    have hm : Measurable (G n) := hGm n (Nat.lt_succ_self n)
    have hk : ∀ᵐ x ∂(HellingerSubadd.seqLaw κ n x₀), klDiv (κ n x) (η n x) ≤ G n x :=
      Filter.Eventually.of_forall (hG n (Nat.lt_succ_self n))
    have hi := ih (fun k hk => hGm k (Nat.lt_succ_of_lt hk)) (fun k hk => hG k (Nat.lt_succ_of_lt hk))
    have hfinκ : IsFiniteMeasure (HellingerSubadd.seqLaw κ n x₀) := by
      unfold HellingerSubadd.seqLaw; infer_instance
    have hfinη : IsFiniteMeasure (HellingerSubadd.seqLaw η n x₀) := by
      unfold HellingerSubadd.seqLaw; infer_instance
    have he := klDiv_compProd_le_envelope (HellingerSubadd.seqLaw κ n x₀) (κ n) (η n) (G n) hm hk
    rw [seqLaw_succ_map κ x₀ n, seqLaw_succ_map η x₀ n, Fin.sum_univ_castSucc]
    refine (klDiv_map_le _ _ hf).trans ?_
    rw [klDiv_compProd_eq_add]
    exact add_le_add hi he

end Sequential

open HellingerSubadd

theorem verified_seq_chain {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    (κ η : (k : ℕ) → Kernel (Π i : Iic k, X i) (X (k + 1)))
    [∀ k, IsMarkovKernel (κ k)] [∀ k, IsMarkovKernel (η k)]
    (x₀ : Π i : Iic 0, X i) (n : ℕ)
    (hmeas : ∀ k < n, Measurable (fun y => klDiv (κ k y) (η k y))) :
    klDiv (seqLaw κ n x₀) (seqLaw η n x₀)
      ≤ ∫⁻ x, condKLSum κ η n x ∂(seqLaw κ n x₀) := by
  let G := fun (k : ℕ) (x : Π i : Iic k, X i) => klDiv (κ k x) (η k x)
  refine (seqKL_le_sum_envelope κ η x₀ n G hmeas (fun _ _ _ => le_rfl)).trans (le_of_eq ?_)
  unfold condKLSum
  have hmeas' (k : Fin n) :
      Measurable (fun x : Π i : Iic n, X i => G k (frestrictLe₂ k.2.le x)) :=
    measurable_prefix n k k.2.le G (hmeas k k.2)
  rw [lintegral_finsetSum _ (fun k _ => hmeas' k)]
  apply Finset.sum_congr rfl
  intro k _
  have hmap := Kernel.partialTraj_map_frestrictLe₂_apply (κ := κ) x₀ (show (k : ℕ) ≤ n from k.2.le)
  change (seqLaw κ n x₀).map (frestrictLe₂ k.2.le) = seqLaw κ k x₀ at hmap
  rw [← hmap, lintegral_map (show Measurable (G k) from hmeas k k.2) (by fun_prop)]


open MeasureTheory
open scoped ENNReal

private noncomputable def amp {α : Type*} [MeasurableSpace α] (μ τ : Measure α) (x : α) : ℝ :=
  Real.sqrt (μ.rnDeriv τ x).toReal

private theorem meas_amp {α : Type*} [MeasurableSpace α] (μ τ : Measure α) :
    Measurable (amp μ τ) :=
  (Measure.measurable_rnDeriv μ τ).ennreal_toReal.sqrt

private theorem hellingerSq_dom {α : Type*} [MeasurableSpace α]
    (μ ν τ : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure τ]
    (h : μ + ν ≪ τ) :
    HellingerSubadd.hellingerSq μ ν =
      ∫⁻ x, ENNReal.ofReal ((amp μ τ x - amp ν τ x) ^ 2) ∂τ := by
  let σ := μ + ν
  have hμ : μ ≪ σ := Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)
  have hν : ν ≪ σ := Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
  let f : α → ℝ≥0∞ := fun x => ENNReal.ofReal ((amp μ σ x - amp ν σ x) ^ 2)
  have hf : Measurable f := ((meas_amp μ σ).sub (meas_amp ν σ) |>.pow_const 2).ennreal_ofReal
  change (∫⁻ x, f x ∂σ) = _
  rw [← lintegral_rnDeriv_mul h hf.aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [Measure.rnDeriv_mul_rnDeriv (κ := τ) hμ, Measure.rnDeriv_mul_rnDeriv (κ := τ) hν,
    Measure.rnDeriv_ne_top σ τ] with x hx hy hz
  change μ.rnDeriv σ x * σ.rnDeriv τ x = μ.rnDeriv τ x at hx
  change ν.rnDeriv σ x * σ.rnDeriv τ x = ν.rnDeriv τ x at hy
  dsimp [f, amp]
  rw [← hx, ← hy, ENNReal.toReal_mul, ENNReal.toReal_mul,
    Real.sqrt_mul ENNReal.toReal_nonneg, Real.sqrt_mul ENNReal.toReal_nonneg]
  calc
    _ = ENNReal.ofReal ((σ.rnDeriv τ x).toReal *
        (Real.sqrt (μ.rnDeriv σ x).toReal - Real.sqrt (ν.rnDeriv σ x).toReal) ^ 2) := by
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hz]
    _ = _ := by
      congr 1
      rw [← sub_mul, mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
      ring


open InformationTheory

private theorem sqrt_sq_le_klFun (t : ℝ) (ht : 0 ≤ t) :
    (Real.sqrt t-1)^2 ≤ klFun t := by
  let u := Real.sqrt t
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have hs : u^2=t := Real.sq_sqrt ht
  have hlog : Real.log t = 2*Real.log u := by
    dsimp [u]
    rw [Real.log_sqrt ht]
    ring
  change (u-1)^2 ≤ klFun t
  have he : klFun t-(u-1)^2 = 2*u*klFun u := by
    unfold klFun
    rw [hlog]
    linear_combination -(2*Real.log u-1)*hs
  have hnonneg : 0 ≤ 2*u*klFun u := mul_nonneg (by positivity) (klFun_nonneg hu)
  linarith

theorem hellingerSq_le_klDiv {α : Type*} [MeasurableSpace α] (μ ν : Measure α)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    HellingerSubadd.hellingerSq μ ν ≤ klDiv μ ν := by
  by_cases h : μ ≪ ν
  · rw [hellingerSq_dom μ ν ν (h.add_left Measure.AbsolutelyContinuous.rfl),
      klDiv_eq_lintegral_klFun_of_ac h]
    apply lintegral_mono_ae
    filter_upwards [Measure.rnDeriv_self (μ := ν)] with x hx
    change ν.rnDeriv ν x = 1 at hx
    apply ENNReal.ofReal_le_ofReal
    rw [amp, amp, hx]
    simpa using sqrt_sq_le_klFun (μ.rnDeriv ν x).toReal ENNReal.toReal_nonneg
  · simp [klDiv_of_not_ac h]

/-- A pointwise comparison of KL and squared Hellinger generators on a bounded likelihood ratio. -/
theorem klFun_le_bounded_sqrt (B t : ℝ) (hB : 1 ≤ B) (ht : 0 ≤ t) (htB : t ≤ B) :
    klFun t ≤ (2 + Real.log B) * (Real.sqrt t - 1)^2 := by
  let u := Real.sqrt t
  let v := Real.sqrt B
  let C := 2 + Real.log B
  let g : ℝ → ℝ := fun x => C * (x - 1)^2 - klFun (x^2)
  have hB0 : 0 ≤ B := by linarith
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have huv : u ≤ v := Real.sqrt_le_sqrt htB
  have hv1 : 1 ≤ v := by simpa [v] using Real.sqrt_le_sqrt hB
  have hv0 : 0 < v := by linarith
  have hlog : Real.log B = 2 * Real.log v := by
    dsimp [v]
    rw [Real.log_sqrt hB0]
    ring
  have hc : 2 ≤ C := by
    dsimp [C]
    linarith [Real.log_nonneg hB]
  have hg0 : g 1 = 0 := by simp [g, klFun]
  have hgc : Continuous g := by
    dsimp [g]
    exact (continuous_const.mul ((continuous_id.sub continuous_const).pow 2)).sub
      (continuous_klFun.comp (continuous_id.pow 2))
  have hgd (x : ℝ) (hx : 0 < x) :
      HasDerivAt g (2*C*(x-1) - 4*x*Real.log x) x := by
    have ha := ((((hasDerivAt_id x).sub_const 1).pow 2).const_mul C)
    have hs : HasDerivAt (fun y : ℝ => y^2) (2*x) x := by
      simpa [id] using (hasDerivAt_id x).fun_pow 2
    have hb := (hasDerivAt_klFun (x := x^2) (show x^2 ≠ 0 by positivity)).comp x (h := fun y : ℝ => y^2) hs
    have hd : 2 * C * (x - 1) - 4 * x * Real.log x =
        C * (↑(2 : ℕ) * (id x - 1) ^ (2-1) * 1) - Real.log (x^2) * (2*x) := by
      rw [Real.log_pow]
      simp [id]
      ring
    rw [hd]
    exact ha.sub hb
  have hlow : AntitoneOn g (Set.Icc 0 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hgc.continuousOn
    · intro x hx
      rw [interior_Icc] at hx
      exact (hgd x hx.1).differentiableAt.differentiableWithinAt
    intro x hx
    rw [interior_Icc] at hx
    rw [(hgd x hx.1).deriv]
    have hk : x - 1 ≤ x * Real.log x := by
      have hh := klFun_nonneg hx.1.le
      unfold klFun at hh
      linarith
    have hp := mul_nonneg (show 0 ≤ C - 2 by linarith) (show 0 ≤ 1 - x by linarith [hx.2])
    nlinarith
  have hhigh : MonotoneOn g (Set.Icc 1 v) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hgc.continuousOn
    · intro x hx
      rw [interior_Icc] at hx
      exact (hgd x (by linarith [hx.1])).differentiableAt.differentiableWithinAt
    intro x hx
    rw [interior_Icc] at hx
    have hxp : 0 < x := by linarith [hx.1]
    rw [(hgd x hxp).deriv]
    have ha := Real.log_le_sub_one_of_pos hxp
    have hb := Real.log_le_log hxp hx.2.le
    have hp := mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ x - 1 by linarith [hx.1])
    dsimp [C]
    rw [hlog]
    nlinarith
  have hg : 0 ≤ g u := by
    rw [← hg0]
    by_cases hu : u ≤ 1
    · exact hlow ⟨hu0, hu⟩ (by simp) hu
    · exact hhigh ⟨le_rfl, hv1⟩ ⟨le_of_not_ge hu, huv⟩ (le_of_not_ge hu)
  change 0 ≤ C * (u - 1)^2 - klFun (u^2) at hg
  rw [show u^2 = t from Real.sq_sqrt ht] at hg
  exact sub_nonneg.mp hg


/-- Upper bound for the divergence when the likelihood ratio is essentially bounded. -/
theorem klDiv_le_bounded_hellingerSq {α : Type*} [MeasurableSpace α] (μ ν : Measure α)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : μ ≪ ν) (B : ℝ) (hB : 1 ≤ B)
    (hbound : ∀ᵐ x ∂ν, (μ.rnDeriv ν x).toReal ≤ B) :
    klDiv μ ν ≤ ENNReal.ofReal (2 + Real.log B) * HellingerSubadd.hellingerSq μ ν := by
  have hm : Measurable (fun x => ENNReal.ofReal ((amp μ ν x - amp ν ν x)^2)) :=
    ((meas_amp μ ν).sub (meas_amp ν ν) |>.pow_const 2).ennreal_ofReal
  rw [hellingerSq_dom μ ν ν (h.add_left Measure.AbsolutelyContinuous.rfl),
    klDiv_eq_lintegral_klFun_of_ac h, ← lintegral_const_mul _ hm]
  apply lintegral_mono_ae
  filter_upwards [Measure.rnDeriv_self (μ := ν), hbound] with x hx hb
  change ν.rnDeriv ν x = 1 at hx
  rw [← ENNReal.ofReal_mul (by linarith [Real.log_nonneg hB] : 0 ≤ 2 + Real.log B)]
  apply ENNReal.ofReal_le_ofReal
  rw [amp, amp, hx]
  simpa using klFun_le_bounded_sqrt B (μ.rnDeriv ν x).toReal hB ENNReal.toReal_nonneg hb


private theorem weighted_sq_distance_le (a b c d u v : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (Real.sqrt (u*a+v*b)-Real.sqrt (u*c+v*d))^2 ≤
      u*(Real.sqrt a-Real.sqrt c)^2+v*(Real.sqrt b-Real.sqrt d)^2 := by
  let x := Real.sqrt a
  let y := Real.sqrt b
  let z := Real.sqrt c
  let w := Real.sqrt d
  let A := Real.sqrt (u*a+v*b)
  let B := Real.sqrt (u*c+v*d)
  change (A-B)^2 ≤ u*(x-z)^2+v*(y-w)^2
  have hx : x^2 = a := Real.sq_sqrt ha
  have hy : y^2 = b := Real.sq_sqrt hb
  have hz : z^2 = c := Real.sq_sqrt hc
  have hw : w^2 = d := Real.sq_sqrt hd
  have hA : A^2 = u*a+v*b := Real.sq_sqrt (by positivity)
  have hB : B^2 = u*c+v*d := Real.sq_sqrt (by positivity)
  have hcs : u*x*z+v*y*w ≤ A*B := by
    refine le_of_sq_le_sq ?_ (by dsimp [A, B]; positivity)
    calc
      (u*x*z+v*y*w)^2 ≤ (u*x^2+v*y^2)*(u*z^2+v*w^2) := by
        have h := mul_nonneg (mul_nonneg hu hv) (sq_nonneg (x*w-y*z))
        nlinarith only [h]
      _ = (A*B)^2 := by rw [hx,hy,hz,hw,mul_pow,hA,hB]
  calc
    (A-B)^2 = (u*a+v*b)+(u*c+v*d)-2*(A*B) := by
      calc
        _ = A^2+B^2-2*(A*B) := by ring
        _ = _ := by rw [hA,hB]
    _ ≤ (u*a+v*b)+(u*c+v*d)-2*(u*x*z+v*y*w) := by linarith only [hcs]
    _ = u*(x-z)^2+v*(y-w)^2 := by
      calc
        _ = u*(x^2+z^2-2*x*z)+v*(y^2+w^2-2*y*w) := by rw [hx,hy,hz,hw]; ring
        _ = _ := by ring

private theorem mix_density {α : Type*} [MeasurableSpace α]
    (μ ν τ : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure τ]
    (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ∀ᵐ x ∂τ, (((ENNReal.ofReal u • μ + ENNReal.ofReal v • ν).rnDeriv τ x).toReal) =
      u*(μ.rnDeriv τ x).toReal + v*(ν.rnDeriv τ x).toReal := by
  let M := ENNReal.ofReal u • μ
  let N := ENNReal.ofReal v • ν
  let : IsFiniteMeasure M := μ.smul_finite ENNReal.ofReal_ne_top
  let : IsFiniteMeasure N := ν.smul_finite ENNReal.ofReal_ne_top
  filter_upwards [Measure.rnDeriv_add M N τ, Measure.rnDeriv_smul_left_of_ne_top μ τ
    (r := ENNReal.ofReal u) ENNReal.ofReal_ne_top, Measure.rnDeriv_smul_left_of_ne_top ν τ
    (r := ENNReal.ofReal v) ENNReal.ofReal_ne_top, Measure.rnDeriv_ne_top μ τ,
    Measure.rnDeriv_ne_top ν τ] with x hs hμ hν hx hy
  change (M+N).rnDeriv τ x = M.rnDeriv τ x + N.rnDeriv τ x at hs
  change M.rnDeriv τ x = ENNReal.ofReal u * μ.rnDeriv τ x at hμ
  change N.rnDeriv τ x = ENNReal.ofReal v * ν.rnDeriv τ x at hν
  change ((M+N).rnDeriv τ x).toReal = _
  rw [hs, hμ, hν, ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hx)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hy),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hu, ENNReal.toReal_ofReal hv]

theorem hellinger_joint_convex {α : Type*} [MeasurableSpace α] (μ₁ μ₂ ν₁ ν₂ : Measure α)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    HellingerSubadd.hellingerSq (ENNReal.ofReal (1 - t) • μ₁ + ENNReal.ofReal t • μ₂)
        (ENNReal.ofReal (1 - t) • ν₁ + ENNReal.ofReal t • ν₂)
      ≤ ENNReal.ofReal (1 - t) * HellingerSubadd.hellingerSq μ₁ ν₁
          + ENNReal.ofReal t * HellingerSubadd.hellingerSq μ₂ ν₂ := by
  let τ := (μ₁ + μ₂) + (ν₁ + ν₂)
  let u := 1 - t
  have hu : 0 ≤ u := sub_nonneg.mpr ht1
  let M₁ := ENNReal.ofReal u • μ₁
  let M₂ := ENNReal.ofReal t • μ₂
  let N₁ := ENNReal.ofReal u • ν₁
  let N₂ := ENNReal.ofReal t • ν₂
  let : IsFiniteMeasure M₁ := μ₁.smul_finite ENNReal.ofReal_ne_top
  let : IsFiniteMeasure M₂ := μ₂.smul_finite ENNReal.ofReal_ne_top
  let : IsFiniteMeasure N₁ := ν₁.smul_finite ENNReal.ofReal_ne_top
  let : IsFiniteMeasure N₂ := ν₂.smul_finite ENNReal.ofReal_ne_top
  have hμ₁ : μ₁ ≪ τ := (Measure.le_add_right (Measure.le_add_right le_rfl)).absolutelyContinuous
  have hμ₂ : μ₂ ≪ τ := (Measure.le_add_right (Measure.le_add_left le_rfl)).absolutelyContinuous
  have hν₁ : ν₁ ≪ τ := (Measure.le_add_left (Measure.le_add_right le_rfl)).absolutelyContinuous
  have hν₂ : ν₂ ≪ τ := (Measure.le_add_left (Measure.le_add_left le_rfl)).absolutelyContinuous
  let mixM := M₁ + M₂
  let mixN := N₁ + N₂
  have hm : mixM ≪ τ := (hμ₁.smul_left _).add_left (hμ₂.smul_left _)
  have hn : mixN ≪ τ := (hν₁.smul_left _).add_left (hν₂.smul_left _)
  change HellingerSubadd.hellingerSq mixM mixN ≤ _
  rw [hellingerSq_dom mixM mixN τ (hm.add_left hn), hellingerSq_dom μ₁ ν₁ τ (hμ₁.add_left hν₁),
    hellingerSq_dom μ₂ ν₂ τ (hμ₂.add_left hν₂)]
  let g (μ ν : Measure α) : α → ℝ≥0∞ := fun x => ENNReal.ofReal ((amp μ τ x - amp ν τ x)^2)
  have hg (μ ν : Measure α) : Measurable (g μ ν) :=
    ((meas_amp μ τ).sub (meas_amp ν τ) |>.pow_const 2).ennreal_ofReal
  change (∫⁻ x, g mixM mixN x ∂τ) ≤ ENNReal.ofReal u * (∫⁻ x, g μ₁ ν₁ x ∂τ) +
      ENNReal.ofReal t * (∫⁻ x, g μ₂ ν₂ x ∂τ)
  rw [← lintegral_const_mul _ (hg μ₁ ν₁), ← lintegral_const_mul _ (hg μ₂ ν₂),
    ← lintegral_add_left ((hg μ₁ ν₁).const_mul _) ]
  apply lintegral_mono_ae
  filter_upwards [mix_density μ₁ μ₂ τ u t hu ht0, mix_density ν₁ ν₂ τ u t hu ht0] with x hx hy
  change (mixM.rnDeriv τ x).toReal = _ at hx
  change (mixN.rnDeriv τ x).toReal = _ at hy
  dsimp [g, amp]
  rw [hx, hy, ← ENNReal.ofReal_mul hu, ← ENNReal.ofReal_mul ht0, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (weighted_sq_distance_le _ _ _ _ u t ENNReal.toReal_nonneg
    ENNReal.toReal_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg hu ht0)

private theorem hellingerSq_symm_free {α : Type*} [MeasurableSpace α] (μ ν : Measure α) :
    HellingerSubadd.hellingerSq μ ν = HellingerSubadd.hellingerSq ν μ := by
  simp only [HellingerSubadd.hellingerSq, add_comm μ ν]
  congr with x
  congr 1
  ring

private theorem hellingerSq_self_free {α : Type*} [MeasurableSpace α] (μ : Measure α) :
    HellingerSubadd.hellingerSq μ μ = 0 := by simp [HellingerSubadd.hellingerSq]

private theorem kl_mixture_one_side {α : Type*} [MeasurableSpace α] (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (t : ℝ) (h0 : 0 ≤ t) (h1 : t < 1) :
    klDiv μ (ENNReal.ofReal (1-t) • μ + ENNReal.ofReal t • ν) ≤
      ENNReal.ofReal (2 + Real.log (1/(1-t))) * ENNReal.ofReal t * HellingerSubadd.hellingerSq μ ν := by
  let c := ENNReal.ofReal (1-t)
  let V := ENNReal.ofReal t • ν
  let U := c • μ
  let M := U + V
  have cpos : 0 < c := ENNReal.ofReal_pos.mpr (sub_pos.mpr h1)
  have cne : c ≠ ∞ := ENNReal.ofReal_ne_top
  have hm : μ ≪ M := (Measure.absolutelyContinuous_smul cpos.ne').trans
    (Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl))
  have hs : U ≤ M := Measure.le_add_right le_rfl
  have : IsFiniteMeasure U := μ.smul_finite cne
  have : IsFiniteMeasure V := ν.smul_finite ENNReal.ofReal_ne_top
  have : IsFiniteMeasure M := by unfold M; infer_instance
  have ha : 1 ≤ 1/(1-t) := by
    apply (le_div_iff₀ (sub_pos.mpr h1)).2
    linarith
  have hr : ∀ᵐ x ∂M, U.rnDeriv M x ≤ 1 := by
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv _ _)
    intro z hz _
    rw [Measure.setLIntegral_rnDeriv hs.absolutelyContinuous, lintegral_const]
    simpa [Measure.restrict_apply hz] using hs z
  have hb : ∀ᵐ x ∂M, (μ.rnDeriv M x).toReal ≤ 1/(1-t) := by
    filter_upwards [Measure.rnDeriv_smul_left_of_ne_top μ M cne,
      hr] with x hx hy
    change U.rnDeriv M x = c * μ.rnDeriv M x at hx
    change U.rnDeriv M x ≤ 1 at hy
    rw [hx] at hy
    have hh := ENNReal.toReal_mono ENNReal.one_ne_top hy
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr h1.le), ENNReal.toReal_one] at hh
    exact (le_div_iff₀ (sub_pos.mpr h1)).2 (by linarith only [hh])
  have hsame : c • μ + ENNReal.ofReal t • μ = μ := by
    change ENNReal.ofReal (1-t) • μ + ENNReal.ofReal t • μ = μ
    rw [← add_smul, ← ENNReal.ofReal_add (sub_nonneg.mpr h1.le) h0]
    simp
  have hh := hellinger_joint_convex μ ν μ μ t h0 h1.le
  change HellingerSubadd.hellingerSq M (c • μ + ENNReal.ofReal t • μ) ≤ _ at hh
  rw [hsame, hellingerSq_self_free μ, mul_zero, zero_add] at hh
  rw [hellingerSq_symm_free M μ, hellingerSq_symm_free ν μ] at hh
  exact (klDiv_le_bounded_hellingerSq μ M hm (1/(1-t)) ha hb).trans
    (by rw [mul_assoc]; exact mul_le_mul_right hh _)


open MeasureTheory ProbabilityTheory Finset HellingerSubadd
open scoped ENNReal

theorem isMarkovKernel_mix {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    (κ η : (k : ℕ) → Kernel (Π i : Iic k, X i) (X (k + 1))) [∀ k, IsMarkovKernel (κ k)]
    [∀ k, IsMarkovKernel (η k)] (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (k : ℕ) :
    IsMarkovKernel (mixKernel κ η lam k) := by
  constructor
  intro x
  constructor
  change (ENNReal.ofReal (1-lam) • κ k x + ENNReal.ofReal lam • η k x) Set.univ = 1
  simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr h1) h0]
  simp

open MeasureTheory ProbabilityTheory InformationTheory Finset Preorder HellingerSubadd
open scoped ENNReal

private theorem eta_coeff (lam : ℝ) (h0 : 0 < lam) (h1 : lam < Real.exp (-1)) :
    0 < 1-lam ∧ (2 + Real.log (1/lam)) * (1-lam) ≤ 3 * Real.log (1/lam) := by
  have hl : Real.log lam < -1 := (Real.log_lt_iff_lt_exp h0).2 h1
  have hb : 1 < Real.log (1/lam) := by rw [one_div, Real.log_inv]; linarith
  have hhalf : lam < 1/2 := by
    have he := Real.exp_one_gt_two
    have hh : (Real.exp 1)⁻¹ < 1/2 := by rw [← one_div]; exact one_div_lt_one_div_of_lt (by norm_num) he
    exact h1.trans (by simpa only [Real.exp_neg, neg_neg] using hh)
  refine ⟨by linarith, ?_⟩
  nlinarith [mul_nonneg (show 0 ≤ 2 + Real.log (1/lam) by linarith) h0.le]

private theorem kappa_coeff (lam : ℝ) (h0 : 0 < lam) (h1 : lam < Real.exp (-1)) :
    lam < 1 ∧ (2 + Real.log (1/(1-lam))) * lam ≤ 3 * lam := by
  have hhalf : lam < 1/2 := by
    have hh : (Real.exp 1)⁻¹ < 1/2 := by
      rw [← one_div]
      exact one_div_lt_one_div_of_lt (by norm_num) Real.exp_one_gt_two
    exact h1.trans (by simpa only [Real.exp_neg, neg_neg] using hh)
  have hb : 1/(1-lam) < Real.exp 1 := by
    apply lt_trans _ Real.exp_one_gt_two
    apply (div_lt_iff₀ (show 0 < 1-lam by linarith)).2
    linarith
  have hlog := (Real.log_lt_iff_lt_exp (show 0 < 1/(1-lam) from div_pos zero_lt_one (by linarith [hhalf]))).2 hb
  exact ⟨by linarith, mul_le_mul_of_nonneg_right (by linarith) h0.le⟩

private theorem KL_mix_kappa {α : Type*} [MeasurableSpace α] (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (lam : ℝ)
    (h0 : 0 < lam) (h1 : lam < Real.exp (-1)) :
    klDiv μ (ENNReal.ofReal (1-lam) • μ + ENNReal.ofReal lam • ν) ≤
      ENNReal.ofReal (3*lam) * hellingerSq μ ν := by
  obtain ⟨ha,hb⟩ := kappa_coeff lam h0 h1
  have hB : 1 ≤ 1/(1-lam) := by
    apply (le_div_iff₀ (sub_pos.mpr ha)).2
    linarith
  apply (kl_mixture_one_side μ ν lam h0.le ha).trans
  rw [← ENNReal.ofReal_mul (by linarith [Real.log_nonneg hB] : 0 ≤ 2 + Real.log (1/(1-lam)))]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hb) _

private theorem KL_mix_eta {α : Type*} [MeasurableSpace α] (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (lam : ℝ)
    (h0 : 0 < lam) (h1 : lam < Real.exp (-1)) :
    klDiv ν (ENNReal.ofReal (1-lam) • μ + ENNReal.ofReal lam • ν) ≤
      ENNReal.ofReal (3*Real.log (1/lam)) * hellingerSq ν μ := by
  obtain ⟨ha, hb⟩ := eta_coeff lam h0 h1
  have hl : 1 < Real.log (1/lam) := by
    have h := (Real.log_lt_iff_lt_exp h0).2 h1
    rw [one_div, Real.log_inv]; linarith
  have hmix := kl_mixture_one_side ν μ (1-lam) ha.le (by linarith)
  rw [show 1 - (1-lam) = lam by ring, add_comm] at hmix
  exact hmix.trans (by
    rw [← ENNReal.ofReal_mul (by linarith : 0 ≤ 2 + Real.log (1/lam))]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hb) _)

private theorem seqLaw_probability {Y : ℕ → Type*} [∀ i, MeasurableSpace (Y i)]
    (K : (k : ℕ) → Kernel (Π i : Iic k, Y i) (Y (k + 1))) [∀ k, IsMarkovKernel (K k)]
    (n : ℕ) (x₀ : Π i : Iic 0, Y i) : IsProbabilityMeasure (seqLaw K n x₀) := by
  unfold seqLaw
  infer_instance

section Terms

variable {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
  (κ η : (k : ℕ) → Kernel (Π i : Iic k, X i) (X (k + 1)))
  [∀ k, IsMarkovKernel (κ k)] [∀ k, IsMarkovKernel (η k)]

omit [∀ k, IsMarkovKernel (η k)] in
private theorem lintegral_seq_hellinger (x₀ : Π i : Iic 0, X i) (n : ℕ)
    (a : ℝ≥0∞) (hmeas : ∀ k < n, Measurable (fun y => hellingerSq (κ k y) (η k y))) :
    (∑ k : Fin n, ∫⁻ x, a * hellingerSq (κ k x) (η k x) ∂(seqLaw κ k x₀)) =
      a * ∫⁻ x, condHellingerSum κ η n x ∂(seqLaw κ n x₀) := by
  let G := fun (k : ℕ) (x : Π i : Iic k, X i) => hellingerSq (κ k x) (η k x)
  have hmeas' (k : Fin n) :
      Measurable (fun x : Π i : Iic n, X i => G k (frestrictLe₂ k.2.le x)) :=
    measurable_prefix n k k.2.le G (hmeas k k.2)
  unfold condHellingerSum
  rw [lintegral_finsetSum _ (fun k _ => hmeas' k), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  have hmap := Kernel.partialTraj_map_frestrictLe₂_apply (κ := κ) x₀ (show (k : ℕ) ≤ n from k.2.le)
  change (seqLaw κ n x₀).map (frestrictLe₂ k.2.le) = seqLaw κ k x₀ at hmap
  rw [lintegral_const_mul _ (hmeas k k.2), ← hmap,
    lintegral_map (show Measurable (G k) from hmeas k k.2) (by fun_prop)]

theorem termII_proof (x₀ : Π i : Iic 0, X i) (n : ℕ) (lam : ℝ)
    (hlam0 : 0 < lam) (hlam1 : lam < Real.exp (-1))
    (hmeas : ∀ k < n, Measurable (fun y => hellingerSq (κ k y) (η k y))) :
    hellingerSq (seqLaw (mixKernel κ η lam) n x₀) (seqLaw κ n x₀)
      ≤ ENNReal.ofReal (3 * lam) * ∫⁻ x, condHellingerSum κ η n x ∂(seqLaw κ n x₀) := by
  have hle := (kappa_coeff lam hlam0 hlam1).1.le
  have : ∀ k, IsMarkovKernel (mixKernel κ η lam k) := fun k =>
    isMarkovKernel_mix κ η lam hlam0.le hle k
  have : IsProbabilityMeasure (seqLaw κ n x₀) := seqLaw_probability κ n x₀
  have : IsProbabilityMeasure (seqLaw (mixKernel κ η lam) n x₀) := seqLaw_probability _ n x₀
  rw [hellingerSq_symm_free (seqLaw (mixKernel κ η lam) n x₀) (seqLaw κ n x₀),
    ← lintegral_seq_hellinger κ η x₀ n _ hmeas]
  apply (hellingerSq_le_klDiv _ _).trans
  refine seqKL_le_sum_envelope κ (mixKernel κ η lam) x₀ n
    (fun k x => ENNReal.ofReal (3*lam) * hellingerSq (κ k x) (η k x))
    (fun k hk => (hmeas k hk).const_mul _) ?_
  intro k _ x
  exact KL_mix_kappa (κ k x) (η k x) lam hlam0 hlam1

theorem termI_proof (x₀ : Π i : Iic 0, X i) (n : ℕ) (lam : ℝ)
    (hlam0 : 0 < lam) (hlam1 : lam < Real.exp (-1))
    (hmeas : ∀ k < n, Measurable (fun y => hellingerSq (η k y) (κ k y))) :
    hellingerSq (seqLaw (mixKernel κ η lam) n x₀) (seqLaw η n x₀)
      ≤ ENNReal.ofReal (3 * Real.log (1 / lam)) *
        ∫⁻ x, condHellingerSum η κ n x ∂(seqLaw η n x₀) := by
  have hle := (kappa_coeff lam hlam0 hlam1).1.le
  have : ∀ k, IsMarkovKernel (mixKernel κ η lam k) := fun k =>
    isMarkovKernel_mix κ η lam hlam0.le hle k
  have : IsProbabilityMeasure (seqLaw η n x₀) := seqLaw_probability η n x₀
  have : IsProbabilityMeasure (seqLaw (mixKernel κ η lam) n x₀) := seqLaw_probability _ n x₀
  rw [hellingerSq_symm_free (seqLaw (mixKernel κ η lam) n x₀) (seqLaw η n x₀),
    ← lintegral_seq_hellinger η κ x₀ n _ hmeas]
  apply (hellingerSq_le_klDiv _ _).trans
  refine seqKL_le_sum_envelope η (mixKernel κ η lam) x₀ n
    (fun k x => ENNReal.ofReal (3*Real.log (1/lam)) * hellingerSq (η k x) (κ k x))
    (fun k hk => (hmeas k hk).const_mul _) ?_
  intro k _ x
  exact KL_mix_eta (κ k x) (η k x) lam hlam0 hlam1

end Terms

private theorem amp_L2 {α : Type*} [MeasurableSpace α] (μ τ : Measure α)
    [IsFiniteMeasure μ] : MemLp (amp μ τ) 2 τ := by
  rw [memLp_two_iff_integrable_sq (meas_amp μ τ).aestronglyMeasurable]
  have he : (fun x => amp μ τ x ^ 2) = fun x => (μ.rnDeriv τ x).toReal := by
    funext x
    exact Real.sq_sqrt ENNReal.toReal_nonneg
  rw [he]
  exact integrable_toReal_of_lintegral_ne_top (Measure.measurable_rnDeriv μ τ).aemeasurable
    (Measure.lintegral_rnDeriv_lt_top μ τ).ne

private theorem abs_integral_product_le_sqrt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |∫ x, f x*g x ∂μ| ≤ Real.sqrt ((∫ x, (f x)^2 ∂μ)*(∫ x, (g x)^2 ∂μ)) := by
  have htwo : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  have hconj : Real.HolderConjugate 2 2 := by norm_num [Real.holderConjugate_iff]
  have hh := integral_mul_norm_le_Lp_mul_Lq hconj (htwo.symm ▸ hf) (htwo.symm ▸ hg)
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs, ← Real.sqrt_eq_rpow] at hh
  rw [Real.sqrt_mul (integral_nonneg fun x => sq_nonneg (f x))]
  calc
    _ ≤ ∫ x, |f x*g x| ∂μ := abs_integral_le_integral_abs
    _ ≤ _ := by simpa only [abs_mul] using hh

private theorem eq94 {α : Type*} [MeasurableSpace α] (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (h : α → ℝ) (hh : Measurable h) (R : ℝ)
    (hμ : ∀ᵐ x ∂μ, 0 ≤ h x ∧ h x ≤ R) (hν : ∀ᵐ x ∂ν, 0 ≤ h x ∧ h x ≤ R) :
    |∫ x, h x ∂μ - ∫ x, h x ∂ν|
      ≤ Real.sqrt (2 * R * (∫ x, h x ∂μ + ∫ x, h x ∂ν) * (HellingerSubadd.hellingerSq μ ν).toReal) := by
  let τ := μ+ν
  have hr : 0 ≤ R := by
    obtain ⟨x, hx⟩ := hμ.exists
    exact hx.1.trans hx.2
  have hb : ∀ᵐ x ∂τ, 0 ≤ h x ∧ h x ≤ R := ae_add_measure_iff.2 ⟨hμ,hν⟩
  have hsμ : μ ≪ τ := (Measure.le_add_right le_rfl).absolutelyContinuous
  have hsν : ν ≪ τ := (Measure.le_add_left le_rfl).absolutelyContinuous
  let m (ω : Measure α) (x : α) := (ω.rnDeriv τ x).toReal * h x
  have hm₀ (ω : Measure α) : Measurable (m ω) :=
    (Measure.measurable_rnDeriv ω τ).ennreal_toReal.mul hh
  have hmi (ω : Measure α) [IsFiniteMeasure ω] : Integrable (m ω) τ := by
    have hmi' := (integrable_toReal_of_lintegral_ne_top (Measure.measurable_rnDeriv ω τ).aemeasurable
      (Measure.lintegral_rnDeriv_lt_top ω τ).ne).mul_const R
    refine hmi'.mono' (hm₀ ω).aestronglyMeasurable ?_
    filter_upwards [hb] with x hx
    have hp : 0 ≤ (ω.rnDeriv τ x).toReal := ENNReal.toReal_nonneg
    change ‖(ω.rnDeriv τ x).toReal * h x‖ ≤ (ω.rnDeriv τ x).toReal * R
    rw [Real.norm_of_nonneg (mul_nonneg hp hx.1)]
    exact mul_le_mul_of_nonneg_left hx.2 hp
  let f := amp μ τ - amp ν τ
  let g : α → ℝ := fun x => h x * (amp μ τ x + amp ν τ x)
  have hf : MemLp f 2 τ := (amp_L2 μ τ).sub (amp_L2 ν τ)
  have hgm : Measurable g := hh.mul ((meas_amp μ τ).add (meas_amp ν τ))
  have hgBound : ∀ᵐ x ∂τ, (g x)^2 ≤ (2*R)*(m μ x+m ν x) := by
    filter_upwards [hb] with x hx
    let a := amp μ τ x
    let b := amp ν τ x
    have ha : a^2 = (μ.rnDeriv τ x).toReal := Real.sq_sqrt ENNReal.toReal_nonneg
    have hb' : b^2 = (ν.rnDeriv τ x).toReal := Real.sq_sqrt ENNReal.toReal_nonneg
    change (h x*(a+b))^2 ≤ (2*R)*((μ.rnDeriv τ x).toReal*h x+(ν.rnDeriv τ x).toReal*h x)
    rw [← ha, ← hb']
    calc
      _ = (h x)^2 * (a+b)^2 := by ring
      _ ≤ (R*h x) * (a+b)^2 := by
        gcongr
        rw [pow_two]; exact mul_le_mul_of_nonneg_right hx.2 hx.1
      _ ≤ (R*h x) * (2*(a^2+b^2)) := by
        exact mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg (a-b)]) (mul_nonneg hr hx.1)
      _ = _ := by ring
  have hright : Integrable (fun x => (2*R)*(m μ x+m ν x)) τ :=
    ((hmi μ).add (hmi ν)).const_mul _
  have hg : MemLp g 2 τ := by
    apply (memLp_two_iff_integrable_sq hgm.aestronglyMeasurable).2
    refine hright.mono' (hgm.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [hgBound] with x hx
    rwa [Real.norm_of_nonneg (sq_nonneg (g x))]
  have hfp : (∫ x, (f x)^2 ∂τ) = (HellingerSubadd.hellingerSq μ ν).toReal := by
    rw [HellingerSubadd.hellingerSq]
    exact integral_eq_lintegral_of_nonneg_ae (.of_forall fun x => sq_nonneg (f x)) (hf.aestronglyMeasurable.pow 2)
  have hgp : (∫ x, (g x)^2 ∂τ) ≤ 2 * R * ((∫ x, h x ∂μ) + (∫ x, h x ∂ν)) := by
    calc
      _ ≤ ∫ x, (2*R)*(m μ x+m ν x) ∂τ :=
        integral_mono_ae ((memLp_two_iff_integrable_sq hgm.aestronglyMeasurable).1 hg) hright hgBound
      _ = _ := by
        rw [integral_const_mul, integral_add (hmi μ) (hmi ν)]
        exact congrArg (fun z => 2*R*z) (congrArg₂ (·+·)
          (integral_toReal_rnDeriv_mul hsμ) (integral_toReal_rnDeriv_mul hsν))
  have hfg : (∫ x, f x * g x ∂τ) = (∫ x, h x ∂μ) - (∫ x, h x ∂ν) := by
    have he : ∀ x, f x*g x = m μ x - m ν x := by
      intro x
      dsimp [f,g,m,amp]
      have ha := Real.sq_sqrt (show 0 ≤ (μ.rnDeriv τ x).toReal from ENNReal.toReal_nonneg)
      have hb' := Real.sq_sqrt (show 0 ≤ (ν.rnDeriv τ x).toReal from ENNReal.toReal_nonneg)
      calc
        _ = (Real.sqrt (μ.rnDeriv τ x).toReal ^ 2 -
          Real.sqrt (ν.rnDeriv τ x).toReal ^ 2) * h x := by ring
        _ = _ := by rw [ha, hb']; ring
    simp_rw [he]
    rw [integral_sub (hmi μ) (hmi ν)]
    exact congrArg₂ (·-·) (integral_toReal_rnDeriv_mul hsμ) (integral_toReal_rnDeriv_mul hsν)
  rw [← hfg]
  refine (abs_integral_product_le_sqrt hf hg).trans (Real.sqrt_le_sqrt ?_)
  rw [hfp]
  calc
    _ ≤ (HellingerSubadd.hellingerSq μ ν).toReal * (2 * R * ((∫ x, h x ∂μ) + (∫ x, h x ∂ν))) :=
      mul_le_mul_of_nonneg_left hgp ENNReal.toReal_nonneg
    _ = _ := by ring

private theorem expectation_bound_of_square_root (x y c : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : 0 ≤ c)
    (h : |x-y| ≤ Real.sqrt (2*c*(x+y))) :
    x ≤ 3*y+4*c := by
  by_contra! hn
  let z := x-(3*y+4*c)
  have hz : 0 < z := sub_pos.mpr hn
  have hxy : 0 ≤ x-y := by linarith
  have harg : 0 ≤ 2*c*(x+y) := by positivity
  have hsmall : (x-y)^2 ≤ 2*c*(x+y) := by
    have hh : x-y ≤ Real.sqrt (2*c*(x+y)) := by simpa [abs_of_nonneg hxy] using h
    have hsq := (sq_le_sq₀ hxy (Real.sqrt_nonneg _)).2 hh
    rwa [Real.sq_sqrt harg] at hsq
  have heq : x = z+3*y+4*c := by dsimp [z]; ring
  rw [heq] at hsmall
  have hpos : 0 < 4*y^2+8*c*y+8*c^2+4*y*z+6*c*z+z^2 := by positivity
  nlinarith only [hsmall, hpos]
theorem verified_eq95 {α : Type*} [MeasurableSpace α] (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (h : α → ℝ) (hh : Measurable h) (R : ℝ)
    (hμ : ∀ᵐ x ∂μ, 0 ≤ h x ∧ h x ≤ R) (hν : ∀ᵐ x ∂ν, 0 ≤ h x ∧ h x ≤ R) :
    ∫ x, h x ∂μ ≤ 3 * ∫ x, h x ∂ν + 4 * R * (HellingerSubadd.hellingerSq μ ν).toReal := by
  let x := ∫ a, h a ∂μ
  let y := ∫ a, h a ∂ν
  let d := (HellingerSubadd.hellingerSq μ ν).toReal
  have hx : 0 ≤ x := integral_nonneg_of_ae (hμ.mono fun _ hx => hx.1)
  have hy : 0 ≤ y := integral_nonneg_of_ae (hν.mono fun _ hx => hx.1)
  have hr : 0 ≤ R := by
    obtain ⟨a, ha⟩ := hμ.exists
    exact ha.1.trans ha.2
  have hd : 0 ≤ d := ENNReal.toReal_nonneg
  have he : 2 * R * (x+y) * d = 2 * (R*d) * (x+y) := by ring
  have h94 := eq94 μ ν h hh R hμ hν
  change |x-y| ≤ Real.sqrt (2 * R * (x+y) * d) at h94
  rw [he] at h94
  change x ≤ 3*y+4*R*d
  calc
    _ ≤ 3*y+4*(R*d) := expectation_bound_of_square_root x y (R*d) hx hy (mul_nonneg hr hd) h94
    _ = _ := by ring

open MeasureTheory
open scoped ENNReal

theorem hellingerSq_le_mass_sum {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    HellingerSubadd.hellingerSq μ ν ≤ μ Set.univ + ν Set.univ := by
  let τ := μ+ν
  unfold HellingerSubadd.hellingerSq
  calc
    _ ≤ ∫⁻ x, μ.rnDeriv τ x + ν.rnDeriv τ x ∂τ := by
      apply lintegral_mono_ae
      filter_upwards [Measure.rnDeriv_ne_top μ τ, Measure.rnDeriv_ne_top ν τ] with x hμ hν
      have hu : 0 ≤ (μ.rnDeriv τ x).toReal := ENNReal.toReal_nonneg
      have hv : 0 ≤ (ν.rnDeriv τ x).toReal := ENNReal.toReal_nonneg
      have hle :
          (Real.sqrt (μ.rnDeriv τ x).toReal - Real.sqrt (ν.rnDeriv τ x).toReal)^2 ≤
            (μ.rnDeriv τ x).toReal + (ν.rnDeriv τ x).toReal := by
        nlinarith only [Real.sq_sqrt hu, Real.sq_sqrt hv,
          mul_nonneg (Real.sqrt_nonneg (μ.rnDeriv τ x).toReal) (Real.sqrt_nonneg (ν.rnDeriv τ x).toReal)]
      calc
        _ ≤ ENNReal.ofReal ((μ.rnDeriv τ x).toReal + (ν.rnDeriv τ x).toReal) :=
          ENNReal.ofReal_le_ofReal hle
        _ = _ := by rw [ENNReal.ofReal_add hu hv, ENNReal.ofReal_toReal hμ, ENNReal.ofReal_toReal hν]
    _ ≤ _ := by
      rw [lintegral_add_left (Measure.measurable_rnDeriv μ τ)]
      exact add_le_add Measure.lintegral_rnDeriv_le Measure.lintegral_rnDeriv_le

theorem hellingerSq_le_two {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    HellingerSubadd.hellingerSq μ ν ≤ 2 := by
  simpa [one_add_one_eq_two] using hellingerSq_le_mass_sum μ ν

open MeasureTheory ProbabilityTheory Finset Preorder
open scoped ENNReal
namespace HellingerSubadd

private theorem sqSymm {α : Type*} [MeasurableSpace α] (μ ν : Measure α) :
    hellingerSq μ ν = hellingerSq ν μ := by
  unfold hellingerSq
  rw [add_comm ν μ]
  apply lintegral_congr
  intro x
  congr 1
  ring

private theorem isProbability_seqLaw {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    (κ : (k : ℕ) → Kernel (Π i : Iic k, X i) (X (k + 1))) [∀ k, IsMarkovKernel (κ k)]
    (n : ℕ) (x₀ : Π i : Iic 0, X i) : IsProbabilityMeasure (seqLaw κ n x₀) := by
  unfold seqLaw
  infer_instance

private theorem measurable_condH {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    (κ η : (k : ℕ) → Kernel (Π i : Iic k, X i) (X (k + 1))) (n : ℕ)
    (hm : ∀ k < n, Measurable (fun y => hellingerSq (κ k y) (η k y))) :
    Measurable (condHellingerSum κ η n) := by
  unfold condHellingerSum
  exact Finset.measurable_sum _ fun k _ => (hm k k.isLt).comp (measurable_frestrictLe₂ _)

private theorem sum_bound {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    (κ η : (k : ℕ) → Kernel (Π i : Iic k, X i) (X (k + 1)))
    [∀ k, IsMarkovKernel (κ k)] [∀ k, IsMarkovKernel (η k)]
    (n : ℕ) (x : Π i : Iic n, X i) :
    condHellingerSum κ η n x ≤ 2 * n := by
  unfold condHellingerSum
  calc
    _ ≤ ∑ _k : Fin n, (2 : ℝ≥0∞) := Finset.sum_le_sum fun i _ => hellingerSq_le_two _ _
    _ = _ := by simp [mul_comm]

private theorem fn_finite {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    (κ η : (k : ℕ) → Kernel (Π i : Iic k, X i) (X (k + 1)))
    [∀ k, IsMarkovKernel (κ k)] [∀ k, IsMarkovKernel (η k)]
    (n : ℕ) (x : Π i : Iic n, X i) :
    condHellingerSum κ η n x ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top (by norm_num) (by simp)) (sum_bound κ η n x)

theorem termII_change_measure {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    (κ η : (k : ℕ) → Kernel (Π i : Iic k, X i) (X (k + 1)))
    [∀ k, IsMarkovKernel (κ k)] [∀ k, IsMarkovKernel (η k)]
    (x₀ : Π i : Iic 0, X i) (n : ℕ) (lam : ℝ) (hlam0 : 0 ≤ lam)
    (hm : ∀ k < n, Measurable (fun y => hellingerSq (κ k y) (η k y))) :
    ENNReal.ofReal (3 * lam) * ∫⁻ x, condHellingerSum κ η n x ∂(seqLaw κ n x₀)
        ≤ ENNReal.ofReal (9 * lam) * ∫⁻ x, condHellingerSum κ η n x ∂(seqLaw η n x₀)
          + ENNReal.ofReal (24 * lam * n) * hellingerSq (seqLaw κ n x₀) (seqLaw η n x₀) := by
  let P := seqLaw κ n x₀
  let Q := seqLaw η n x₀
  let : IsProbabilityMeasure P := isProbability_seqLaw κ n x₀
  let : IsProbabilityMeasure Q := isProbability_seqLaw η n x₀
  let g := condHellingerSum κ η n
  let h := fun x => (g x).toReal
  have hh : Measurable h := (measurable_condH κ η n hm).ennreal_toReal
  have hb (x : Π i : Iic n, X i) : 0 ≤ h x ∧ h x ≤ 2 * (n : ℝ) := by
    refine ⟨ENNReal.toReal_nonneg, ?_⟩
    have hh' := ENNReal.toReal_mono (show (2 : ℝ≥0∞) * n ≠ ∞ from ENNReal.mul_ne_top (by simp) (by simp)) (sum_bound κ η n x)
    simpa [ENNReal.toReal_mul, h, g] using hh'
  have ig (R : Measure (Π i : Iic n, X i)) [IsProbabilityMeasure R] :
      (∫⁻ x, g x ∂ R) ≠ ∞ := by
    apply ne_top_of_le_ne_top (show (2 : ℝ≥0∞) * n ≠ ∞ from ENNReal.mul_ne_top (by simp) (by simp))
    calc
      _ ≤ ∫⁻ _x, (2 : ℝ≥0∞) * n ∂ R := lintegral_mono (sum_bound κ η n)
      _ = _ := by simp
  have ih (R : Measure (Π i : Iic n, X i)) :
      (∫ x, h x ∂ R) = (∫⁻ x, g x ∂ R).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun x => (hb x).1) hh.aestronglyMeasurable]
    congr 1
    exact lintegral_congr fun x => ENNReal.ofReal_toReal (fn_finite κ η n x)
  have hd : hellingerSq P Q ≠ ∞ := ne_top_of_le_ne_top (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
    (hellingerSq_le_two P Q)
  have ha := _root_.verified_eq95 P Q h hh (2 * (n : ℝ)) (.of_forall hb) (.of_forall hb)
  rw [ih P, ih Q] at ha
  change ENNReal.ofReal (3 * lam) * (∫⁻ x, g x ∂P) ≤
    ENNReal.ofReal (9 * lam) * (∫⁻ x, g x ∂Q) + ENNReal.ofReal (24 * lam * n) * hellingerSq P Q
  refine (ENNReal.toReal_le_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ig P))
    (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ig Q),
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hd⟩)).1 ?_
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ig Q))
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hd)]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (show 0 ≤ 3 * lam by positivity),
    ENNReal.toReal_ofReal (show 0 ≤ 9 * lam by positivity),
    ENNReal.toReal_ofReal (show 0 ≤ 24 * lam * n by positivity)]
  calc
    _ ≤ (3 * lam) * (3 * (∫⁻ x, g x ∂Q).toReal +
      4 * (2 * (n : ℝ)) * (hellingerSq P Q).toReal) := mul_le_mul_of_nonneg_left ha (by positivity)
    _ = _ := by ring

end HellingerSubadd
private theorem hellinger_lp {α : Type*} [MeasurableSpace α]
    (μ ν τ : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure τ]
    (h : μ + ν ≪ τ) :
    HellingerSubadd.hellinger μ ν = lpNorm (amp μ τ - amp ν τ) 2 τ := by
  have hm := ((amp_L2 μ τ).sub (amp_L2 ν τ)).aestronglyMeasurable
  rw [HellingerSubadd.hellinger, hellingerSq_dom μ ν τ h,
    lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hm]
  have he : (∫ x, ‖(amp μ τ - amp ν τ) x‖ ^ (2 : ℝ≥0∞).toReal ∂τ) =
      (∫⁻ x, ENNReal.ofReal ((amp μ τ x - amp ν τ x) ^ 2) ∂τ).toReal := by
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs, Pi.sub_apply]
    exact integral_eq_lintegral_of_nonneg_ae (.of_forall fun x => sq_nonneg _) (hm.pow 2)
  rw [he, Real.sqrt_eq_rpow]
  norm_num

theorem verified_triangle {α : Type*} [MeasurableSpace α] (μ ν ρ : Measure α)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ρ] :
    HellingerSubadd.hellinger μ ν ≤ HellingerSubadd.hellinger μ ρ + HellingerSubadd.hellinger ρ ν := by
  let τ := (μ + ν) + ρ
  have h1 : μ + ν ≪ τ := Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)
  have h2 : μ + ρ ≪ τ := Measure.absolutelyContinuous_of_le (show μ + ρ ≤ (μ + ν) + ρ from add_le_add (Measure.le_add_right le_rfl) le_rfl)
  have h3 : ρ + ν ≪ τ := Measure.absolutelyContinuous_of_le
    (by rw [add_comm ρ ν]; exact add_le_add (Measure.le_add_left le_rfl) le_rfl)
  rw [hellinger_lp μ ν τ h1, hellinger_lp μ ρ τ h2, hellinger_lp ρ ν τ h3]
  have hsum : amp μ τ - amp ν τ = (amp μ τ - amp ρ τ) + (amp ρ τ - amp ν τ) := by abel
  rw [hsum]
  exact lpNorm_add_le ((amp_L2 μ τ).sub (amp_L2 ρ τ)) (by norm_num)

open MeasureTheory HellingerSubadd
open scoped ENNReal

private theorem hellingerSq_ne_top {α : Type*} [MeasurableSpace α] (μ ν : Measure α)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] : hellingerSq μ ν ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨measure_ne_top μ _, measure_ne_top ν _⟩)
    (hellingerSq_le_mass_sum μ ν)

theorem hellingerSq_triangle_factor_two {α : Type*} [MeasurableSpace α] (μ ν ρ : Measure α)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ρ] :
    hellingerSq μ ν ≤ 2 * (hellingerSq μ ρ + hellingerSq ρ ν) := by
  have h := _root_.verified_triangle μ ν ρ
  unfold hellinger at h
  let a := (hellingerSq μ ν).toReal
  let b := (hellingerSq μ ρ).toReal
  let c := (hellingerSq ρ ν).toReal
  have ha : 0 ≤ a := ENNReal.toReal_nonneg
  have hb : 0 ≤ b := ENNReal.toReal_nonneg
  have hc : 0 ≤ c := ENNReal.toReal_nonneg
  change Real.sqrt a ≤ Real.sqrt b + Real.sqrt c at h
  have hs := (sq_le_sq₀ (Real.sqrt_nonneg a) (by positivity)).2 h
  have hi : a ≤ 2*(b+c) := by
    nlinarith only [hs, Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sq_sqrt hc,
      sq_nonneg (Real.sqrt b - Real.sqrt c)]
  have hb' := hellingerSq_ne_top μ ρ
  have hc' := hellingerSq_ne_top ρ ν
  refine (ENNReal.toReal_le_toReal (hellingerSq_ne_top μ ν)
    (ENNReal.mul_ne_top (by norm_num) (ENNReal.add_ne_top.2 ⟨hb', hc'⟩))).1 ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_add hb' hc', ENNReal.toReal_ofNat]
  exact hi

open scoped ENNReal

theorem join_tail_bounds (L lam : ℝ) (n : ℕ) (D A I II : ℝ≥0∞)
    (hL : 0 ≤ L) (hl : 0 ≤ lam)
    (hD : D ≤ 2*(I+II))
    (hI : I ≤ ENNReal.ofReal (3*L)*A)
    (hII : II ≤ ENNReal.ofReal (9*lam)*A + ENNReal.ofReal (24*lam*n)*D) :
    D ≤ ENNReal.ofReal (6*L+18*lam)*A + ENNReal.ofReal (48*lam*n)*D := by
  have twice (a : ℝ) : (2 : ℝ≥0∞) * ENNReal.ofReal a = ENNReal.ofReal (2*a) := by
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  calc
    D ≤ 2*(I+II) := hD
    _ ≤ 2*(ENNReal.ofReal (3*L)*A+(ENNReal.ofReal (9*lam)*A+ENNReal.ofReal (24*lam*n)*D)) :=
      by gcongr
    _ = (2*ENNReal.ofReal (3*L)+2*ENNReal.ofReal (9*lam))*A+
        (2*ENNReal.ofReal (24*lam*n))*D := by
      simp only [mul_add, add_mul, mul_assoc]
      ac_rfl
    _ = _ := by
      have u : (2 : ℝ≥0∞)*ENNReal.ofReal (3*L) = ENNReal.ofReal (6*L) :=
        (twice _).trans (congrArg ENNReal.ofReal (by ring))
      have v : (2 : ℝ≥0∞)*ENNReal.ofReal (9*lam) = ENNReal.ofReal (18*lam) :=
        (twice _).trans (congrArg ENNReal.ofReal (by ring))
      have w : (2 : ℝ≥0∞)*ENNReal.ofReal (24*lam*n) = ENNReal.ofReal (48*lam*n) :=
        (twice _).trans (congrArg ENNReal.ofReal (by ring))
      rw [u, v, w, ← ENNReal.ofReal_add (by positivity) (by positivity)]

namespace HellingerSubadd

theorem termsII_after_proof {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    (κ η : (k : ℕ) → Kernel (Π i : Iic k, X i) (X (k + 1)))
    [∀ k, IsMarkovKernel (κ k)] [∀ k, IsMarkovKernel (η k)]
    (x₀ : Π i : Iic 0, X i) (n : ℕ) (lam : ℝ) (hlam0 : 0 < lam) (hlam1 : lam < Real.exp (-1))
    (hmeas : ∀ k < n, Measurable (fun y => hellingerSq (κ k y) (η k y))) :
    ENNReal.ofReal (3 * lam) * ∫⁻ x, condHellingerSum κ η n x ∂(seqLaw κ n x₀)
        ≤ ENNReal.ofReal (9 * lam) * ∫⁻ x, condHellingerSum κ η n x ∂(seqLaw η n x₀)
          + ENNReal.ofReal (24 * lam * n) * hellingerSq (seqLaw κ n x₀) (seqLaw η n x₀)
      ∧ hellingerSq (seqLaw (mixKernel κ η lam) n x₀) (seqLaw κ n x₀)
        ≤ ENNReal.ofReal (9 * lam) * ∫⁻ x, condHellingerSum κ η n x ∂(seqLaw η n x₀)
          + ENNReal.ofReal (24 * lam * n) * hellingerSq (seqLaw κ n x₀) (seqLaw η n x₀) := by
  have h := termII_change_measure κ η x₀ n lam hlam0.le hmeas
  exact ⟨h, (termII_proof κ η x₀ n lam hlam0 hlam1 hmeas).trans h⟩

theorem combined_proof {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    (κ η : (k : ℕ) → Kernel (Π i : Iic k, X i) (X (k + 1)))
    [∀ k, IsMarkovKernel (κ k)] [∀ k, IsMarkovKernel (η k)]
    (x₀ : Π i : Iic 0, X i) (n : ℕ) (lam : ℝ) (hlam0 : 0 < lam) (hlam1 : lam < Real.exp (-1))
    (hmeas : ∀ k < n, Measurable (fun y => hellingerSq (κ k y) (η k y))) :
    hellingerSq (seqLaw κ n x₀) (seqLaw η n x₀)
      ≤ ENNReal.ofReal (6 * Real.log (1 / lam) + 18 * lam)
            * ∫⁻ x, condHellingerSum κ η n x ∂(seqLaw η n x₀)
          + ENNReal.ofReal (48 * lam * n) * hellingerSq (seqLaw κ n x₀) (seqLaw η n x₀) := by
  let P := seqLaw κ n x₀
  let Q := seqLaw η n x₀
  let R := seqLaw (mixKernel κ η lam) n x₀
  have : ∀ k, IsMarkovKernel (mixKernel κ η lam k) := fun k =>
    isMarkovKernel_mix κ η lam hlam0.le (kappa_coeff lam hlam0 hlam1).1.le k
  have : IsProbabilityMeasure P := seqLaw_probability κ n x₀
  have : IsProbabilityMeasure Q := seqLaw_probability η n x₀
  have : IsProbabilityMeasure R := seqLaw_probability _ n x₀
  have hmeas' : ∀ k < n, Measurable (fun y => hellingerSq (η k y) (κ k y)) := by
    intro k hk
    convert hmeas k hk using 1
    funext y
    exact hellingerSq_symm_free _ _
  have hI := termI_proof κ η x₀ n lam hlam0 hlam1 hmeas'
  have hII := (termsII_after_proof κ η x₀ n lam hlam0 hlam1 hmeas).2
  have heq : condHellingerSum η κ n = condHellingerSum κ η n := by
    funext x
    unfold condHellingerSum
    apply Finset.sum_congr rfl
    intro i _
    exact hellingerSq_symm_free _ _
  rw [heq] at hI
  have hn : 0 ≤ Real.log (1 / lam) := by
    have h := (Real.log_lt_iff_lt_exp hlam0).2 hlam1
    rw [one_div, Real.log_inv]
    linarith
  have htri := hellingerSq_triangle_factor_two P Q R
  rw [hellingerSq_symm_free P R, add_comm] at htri
  exact join_tail_bounds _ _ n _ _ _ _ hn hlam0.le htri hI hII

end HellingerSubadd


open scoped ENNReal

theorem absorb_half_ennreal (d B : ℝ≥0∞) (hd : d ≠ ∞)
    (h : d ≤ B + d / 2) : d / 2 ≤ B := by
  by_cases hB : B = ∞
  · simp [hB]
  · have hhalf : d / 2 ≠ ∞ := ENNReal.div_ne_top hd (by norm_num)
    have hb : d.toReal ≤ B.toReal + d.toReal / 2 := by
      have h' := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hB, hhalf⟩) h
      simpa [ENNReal.toReal_add hB hhalf, ENNReal.toReal_div] using h'
    apply (ENNReal.toReal_le_toReal hhalf hB).1
    rw [ENNReal.toReal_div, ENNReal.toReal_ofNat]
    linarith

theorem absorb96 (n : ℕ) (hn : 1 ≤ n) (d E : ℝ≥0∞) (hd : d ≠ ∞)
    (h : d ≤ ENNReal.ofReal (6 * Real.log (1 / (1 / (96 * (n : ℝ)))) +
        18 * (1 / (96 * (n : ℝ)))) * E +
      ENNReal.ofReal (48 * (1 / (96 * (n : ℝ))) * n) * d) :
    d / 2 ≤ ENNReal.ofReal (6 * Real.log (96 * (n : ℝ)) + 18 / (96 * (n : ℝ))) * E := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) hn)
  have hnum : (48 : ℝ) * (1 / (96 * (n : ℝ))) * n = 1/2 := by field_simp; ring
  have htwo : ENNReal.ofReal (1 / 2 : ℝ) = 1 / 2 := by rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]; norm_num
  have h1 : (1 / (1 / (96 * (n : ℝ)))) = 96 * (n : ℝ) := by simp
  have h2 : (18 : ℝ) * (1 / (96 * (n : ℝ))) = 18 / (96 * (n : ℝ)) := by ring
  have h3 : (1 / 2 : ℝ≥0∞) * d = d / 2 := by
    simp [div_eq_mul_inv, mul_comm]
  rw [hnum, htwo, h1, h2, h3] at h
  exact absorb_half_ennreal d _ hd h

theorem inverse96_pos_lt {n : ℕ} (hn : 1 ≤ n) :
    0 < 1 / (96 * (n : ℝ)) ∧ 1 / (96 * (n : ℝ)) < Real.exp (-1) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : 0 < 96 * (n : ℝ) := by linarith
  refine ⟨one_div_pos.mpr hpos, ?_⟩
  rw [Real.exp_neg, ← one_div]
  apply (one_div_lt_one_div hpos (Real.exp_pos 1)).2
  have h3 := Real.exp_one_lt_three
  linarith

open MeasureTheory ProbabilityTheory Finset Preorder HellingerSubadd
open scoped ENNReal

theorem rearrange_of_combined {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    (κ η : (k : ℕ) → Kernel (Π i : Iic k, X i) (X (k + 1)))
    [∀ k, IsMarkovKernel (κ k)] [∀ k, IsMarkovKernel (η k)]
    (x₀ : Π i : Iic 0, X i) (n : ℕ) (hn : 1 ≤ n)
    (hcombined : ∀ lam : ℝ, 0 < lam → lam < Real.exp (-1) →
      hellingerSq (seqLaw κ n x₀) (seqLaw η n x₀)
      ≤ ENNReal.ofReal (6 * Real.log (1 / lam) + 18 * lam)
            * ∫⁻ x, condHellingerSum κ η n x ∂(seqLaw η n x₀)
          + ENNReal.ofReal (48 * lam * n) * hellingerSq (seqLaw κ n x₀) (seqLaw η n x₀)) :
    hellingerSq (seqLaw κ n x₀) (seqLaw η n x₀) / 2
      ≤ ENNReal.ofReal (6 * Real.log (96 * (n : ℝ)) + 18 / (96 * (n : ℝ)))
          * ∫⁻ x, condHellingerSum κ η n x ∂(seqLaw η n x₀) := by
  let P := seqLaw κ n x₀
  let Q := seqLaw η n x₀
  let : IsProbabilityMeasure P := by dsimp [P,seqLaw]; infer_instance
  let : IsProbabilityMeasure Q := by dsimp [Q,seqLaw]; infer_instance
  have hd : hellingerSq P Q ≠ ∞ :=
    ne_top_of_le_ne_top (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (hellingerSq_le_two P Q)
  exact absorb96 n hn (hellingerSq P Q) _ hd (hcombined _ (inverse96_pos_lt hn).1 (inverse96_pos_lt hn).2)

theorem verified_rearranged {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    (κ η : (k : ℕ) → Kernel (Π i : Iic k, X i) (X (k + 1)))
    [∀ k, IsMarkovKernel (κ k)] [∀ k, IsMarkovKernel (η k)]
    (x₀ : Π i : Iic 0, X i) (n : ℕ) (hn : 1 ≤ n)
    (hmeas : ∀ k < n, Measurable (fun y => hellingerSq (κ k y) (η k y))) :
    hellingerSq (seqLaw κ n x₀) (seqLaw η n x₀) / 2
      ≤ ENNReal.ofReal (6 * Real.log (96 * (n : ℝ)) + 18 / (96 * (n : ℝ)))
          * ∫⁻ x, condHellingerSum κ η n x ∂(seqLaw η n x₀) := by
  exact rearrange_of_combined κ η x₀ n hn (fun lam h0 h1 =>
    HellingerSubadd.combined_proof κ η x₀ n lam h0 h1 hmeas)


open HellingerSubadd


theorem solution {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    (κ η : (k : ℕ) → Kernel (Π i : Iic k, X i) (X (k + 1)))
    [∀ k, IsMarkovKernel (κ k)] [∀ k, IsMarkovKernel (η k)]
    (x₀ : Π i : Iic 0, X i) (n : ℕ) (lam : ℝ) (hlam0 : 0 < lam) (hlam1 : lam < Real.exp (-1))
    (hmeas : ∀ k < n, Measurable (fun y => hellingerSq (κ k y) (η k y))) :
    ENNReal.ofReal (3 * lam) * ∫⁻ x, condHellingerSum κ η n x ∂(seqLaw κ n x₀)
        ≤ ENNReal.ofReal (9 * lam) * ∫⁻ x, condHellingerSum κ η n x ∂(seqLaw η n x₀)
          + ENNReal.ofReal (24 * lam * n) * hellingerSq (seqLaw κ n x₀) (seqLaw η n x₀)
      ∧ hellingerSq (seqLaw (mixKernel κ η lam) n x₀) (seqLaw κ n x₀)
        ≤ ENNReal.ofReal (9 * lam) * ∫⁻ x, condHellingerSum κ η n x ∂(seqLaw η n x₀)
          + ENNReal.ofReal (24 * lam * n) * hellingerSq (seqLaw κ n x₀) (seqLaw η n x₀) := by exact HellingerSubadd.termsII_after_proof κ η x₀ n lam hlam0 hlam1 hmeas

#print axioms solution
