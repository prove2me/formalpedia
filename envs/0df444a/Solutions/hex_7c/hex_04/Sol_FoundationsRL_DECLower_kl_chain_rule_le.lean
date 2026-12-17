-- Prove2me | solution 1 for FoundationsRL.DECLower.kl_chain_rule_le
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-06T07:19:22.115194+00:00
-- url     : https://prove2.me/submissions/f60cfc3b-2b09-4759-b5ca-fb1aad5941f1

import Mathlib.Probability.Kernel.Composition.Lemmas
import Mathlib.InformationTheory.KullbackLeibler.ChainRule
import Mathlib.Probability.Kernel.IonescuTulcea.PartialTraj
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.Probability.Kernel.CompProdEqIff

import Definitions.hex_a7.hex_cd.Def_FoundationsRL_DECLower_seqLaw
import Definitions.hex_b8.hex_e6.Def_FoundationsRL_DECLower_condKLSum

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

#print axioms klDiv_compProd_le_envelope


open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal



open MeasureTheory ProbabilityTheory InformationTheory Finset Preorder
open scoped ENNReal

section Sequential

variable {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
  (κ η : (k : ℕ) → Kernel (Π i : Iic k, X i) (X (k + 1)))
  [∀ k, IsMarkovKernel (κ k)] [∀ k, IsMarkovKernel (η k)]

private theorem seqLaw_succ_map (x₀ : Π i : Iic 0, X i) (n : ℕ) :
    FoundationsRL.DECLower.seqLaw κ (n+1) x₀ =
      (FoundationsRL.DECLower.seqLaw κ n x₀ ⊗ₘ κ n).map
        ((IicProdIoc n (n+1)) ∘ Prod.map id (MeasurableEquiv.piSingleton n)) := by
  have hpi : Measurable (MeasurableEquiv.piSingleton (X := X) n) := by fun_prop
  have hi : Measurable (IicProdIoc (X := X) n (n+1)) := by fun_prop
  have hp : Measurable (Prod.map (id : (Π i : Iic n, X i) → (Π i : Iic n, X i))
      (MeasurableEquiv.piSingleton (X := X) n)) := measurable_id.prodMap hpi
  simp only [FoundationsRL.DECLower.seqLaw]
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
    klDiv (FoundationsRL.DECLower.seqLaw κ n x₀) (FoundationsRL.DECLower.seqLaw η n x₀) ≤
      ∑ k : Fin n, ∫⁻ x, G k x ∂(FoundationsRL.DECLower.seqLaw κ k x₀) := by
  induction n with
  | zero => simp [FoundationsRL.DECLower.seqLaw, Kernel.partialTraj_self]
  | succ n ih =>
    have hf : Measurable ((IicProdIoc (X := X) n (n+1)) ∘ Prod.map id (MeasurableEquiv.piSingleton (X := X) n)) := by
      exact (by fun_prop : Measurable (IicProdIoc (X := X) n (n+1))).comp
        (measurable_id.prodMap (by fun_prop))
    have hm : Measurable (G n) := hGm n (Nat.lt_succ_self n)
    have hk : ∀ᵐ x ∂(FoundationsRL.DECLower.seqLaw κ n x₀), klDiv (κ n x) (η n x) ≤ G n x :=
      Filter.Eventually.of_forall (hG n (Nat.lt_succ_self n))
    have hi := ih (fun k hk => hGm k (Nat.lt_succ_of_lt hk)) (fun k hk => hG k (Nat.lt_succ_of_lt hk))
    have hfinκ : IsFiniteMeasure (FoundationsRL.DECLower.seqLaw κ n x₀) := by
      unfold FoundationsRL.DECLower.seqLaw; infer_instance
    have hfinη : IsFiniteMeasure (FoundationsRL.DECLower.seqLaw η n x₀) := by
      unfold FoundationsRL.DECLower.seqLaw; infer_instance
    have he := klDiv_compProd_le_envelope (FoundationsRL.DECLower.seqLaw κ n x₀) (κ n) (η n) (G n) hm hk
    rw [seqLaw_succ_map κ x₀ n, seqLaw_succ_map η x₀ n, Fin.sum_univ_castSucc]
    refine (klDiv_map_le _ _ hf).trans ?_
    rw [klDiv_compProd_eq_add]
    exact add_le_add hi he

end Sequential

open FoundationsRL.DECLower

theorem solution {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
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

#print axioms solution
