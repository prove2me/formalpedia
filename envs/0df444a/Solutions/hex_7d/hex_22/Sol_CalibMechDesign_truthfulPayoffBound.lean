-- Prove2me | solution 1 for CalibMechDesign.truthfulPayoffBound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T23:22:50.098486+00:00
-- url     : https://prove2.me/submissions/68ebad2e-b738-4c4d-8a4a-aca617a9558a

import Theorems.hex_cb.hex_77.Thm_CalibMechDesign_prefixOccupationLearning
import Theorems.hex_bc.hex_6e.Thm_CalibMechDesign_deviationAfterPrefix
import Theorems.hex_6e.hex_38.Thm_CalibMechDesign_prefixTypeOccupation
import Theorems.hex_f1.hex_01.Thm_CalibMechDesign_payoffOccupationIdentity
import Definitions.hex_0e.hex_d0.Def_CalibMechDesign_PrefixOccupation
open CalibMechDesign CalibMechDesign.PrefixOccupation Finset Classical

private theorem factorIncentives {Ω Θ A : Type*} [Fintype Ω] [Fintype Θ] [Fintype A]
    (q : Belief Ω) (f : Θ → ℝ) (hf : f ∈ stdSimplex ℝ Θ) (u : A → Θ → Ω → ℝ)
    (a0 : A) (r : Θ → Belief A) :
    let W (g : A → Θ → Ω → ℝ) := ∑ s, ∑ j, ∑ a, q.val s*f j*(r j).val a * g a j s
    ((∀ σ, IsUndetectable f σ → W (reversePay f u σ) ≤ W u) ∧ W (fun _ j s => u a0 j s) ≤ W u) ↔
    LacksPUD f (payoffAt u q.val) (fun t => (r t).val) ∧ ExAnteIR f (payoffAt u q.val) a0 (fun t => (r t).val) := by
  classical
  intro W
  have full : W u = ∑ t, f t * ∑ a, (r t).val a * payoffAt u q.val a t := by
    dsimp [W,payoffAt]; rw [sum_comm]; apply sum_congr rfl; intro t _
    rw [sum_comm]; simp only [mul_sum]; apply sum_congr rfl; intro a _
    apply sum_congr rfl; intro s _; ring
  have outside : W (fun _ j s => u a0 j s) = ∑ t, f t * payoffAt u q.val a0 t := by
    dsimp [W,payoffAt]; rw [sum_comm]; apply sum_congr rfl; intro t _
    rw [mul_sum]; apply sum_congr rfl; intro s _
    simp only [← sum_mul,← mul_sum,(r t).property.2,mul_one]; ring
  have dev (σ) (hσ : IsUndetectable f σ) : W (reversePay f u σ) =
      ∑ t, f t * ∑ j, σ t j * ∑ a, (r j).val a * payoffAt u q.val a t := by
    have cal a j s : f j * reversePay f u σ a j s = ∑ t, f t * σ t j * u a t s := by
      by_cases hz : f j = 0
      · rw [hz,zero_mul]; symm; apply sum_eq_zero; intro t _
        have hh := single_le_sum (s := univ) (f := fun t => f t*σ t j)
          (fun t _ => mul_nonneg (hf.1 _) ((hσ.1 t).1 _)) (mem_univ t)
        rw [hσ.2,hz] at hh
        rw [le_antisymm hh (mul_nonneg (hf.1 _) ((hσ.1 t).1 _)),zero_mul]
      · simp only [reversePay]; field_simp
    have hv s j a : q.val s*f j*(r j).val a * reversePay f u σ a j s =
        ∑ t, q.val s * (r j).val a * (f t * σ t j * u a t s) := by rw [← mul_sum,← cal]; ring
    dsimp only [W]; simp_rw [hv]
    conv_lhs => enter [2,s,2,j]; rw [sum_comm]
    conv_lhs => enter [2,s]; rw [sum_comm]
    rw [sum_comm]; apply sum_congr rfl; intro t _
    rw [sum_comm]; simp only [mul_sum,payoffAt]; apply sum_congr rfl; intro j _
    rw [sum_comm]; apply sum_congr rfl; intro a _
    apply sum_congr rfl; intro s _; ring
  rw [full,outside]; unfold LacksPUD ExAnteIR
  exact and_congr (forall_congr' fun σ => ⟨fun h hs => (dev σ hs) ▸ h hs,fun h hs => (dev σ hs).symm ▸ h hs⟩) Iff.rfl

open Filter Topology
private theorem penalizedCompact {X : Type*} [PseudoMetricSpace X] (K : Set X) (hK : IsCompact K) (F G : X → ℝ)
    (hF : ContinuousOn F K) (hG : ContinuousOn G K) (hn : ∀ x ∈ K, 0 ≤ G x) (v : ℝ)
    (h : ∀ (n : ℕ), ∃ x ∈ K, v - 1/((n:ℝ)+1) ≤ F x-((n:ℝ)+1)*G x) :
    ∃ x ∈ K, G x = 0 ∧ v ≤ F x := by
  choose x hx hv using h
  obtain ⟨s,hs,k,hk,hl⟩ := hK.tendsto_subseq hx
  obtain ⟨C,hC⟩ := (hK.image_of_continuousOn hF).bddAbove
  have hbound n : F (x n) ≤ C := hC ⟨_,hx n,rfl⟩
  have htop : Tendsto (fun n => (k n:ℝ)+1) atTop atTop := tendsto_atTop_add_const_right atTop 1 (tendsto_natCast_atTop_atTop.comp hk.tendsto_atTop)
  have hpos n : 0 < (k n:ℝ)+1 := by positivity
  have hrec n : 1/((k n:ℝ)+1) ≤ 1 := by rw [div_le_iff₀ (hpos n)]; simp
  have hg0 : Tendsto (fun n => G (x (k n))) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => hn _ (hx _)) (g := fun n => (C-v+1)/((k n:ℝ)+1)) ?_ (tendsto_const_nhds.div_atTop htop)
    intro n; rw [le_div_iff₀ (hpos n)]
    nlinarith [hv (k n),hbound (k n),hrec n]
  have ht := tendsto_nhdsWithin_iff.mpr ⟨hl,Eventually.of_forall fun n => hx (k n)⟩
  have hle n : v - 1/((k n:ℝ)+1) ≤ F (x (k n)) :=
    (hv _).trans (sub_le_self _ (mul_nonneg (hpos n).le (hn _ (hx _))))
  refine ⟨s,hs,tendsto_nhds_unique ((hG s hs).tendsto.comp ht) hg0,?_⟩
  have hv' : Tendsto (fun n => v - 1/((k n:ℝ)+1)) atTop (𝓝 (v-0)) := tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop htop)
  simpa only [sub_zero] using le_of_tendsto_of_tendsto' hv' ((hF s hs).tendsto.comp ht) hle
private abbrev UnitBox := Set.Icc (0:ℝ) 1
private abbrev Cell (Ω Θ A : Type*) [Fintype Ω] [Fintype A] :=
  Belief Ω × (Θ → Belief A) × (A → Θ → Ω → UnitBox)

private def payoffTest {Ω Θ A : Type*} [Fintype Ω] [Fintype Θ] [Fintype A]
    (b g : A → Θ → Ω → ℝ) := ∑ s, ∑ t, ∑ a, b a t s * g a t s


open MeasureTheory ProbabilityTheory CalibMechDesign.PlayTable
open scoped ENNReal
private theorem playProb {S Θ M A : Type*} [Fintype S] [Fintype Θ] [Fintype M] [Fintype A]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ]
    [MeasurableSpace M] [DiscreteMeasurableSpace M] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (ρ : Measure S) [IsProbabilityMeasure ρ] (f : Θ → ℝ) (hf : f ∈ stdSimplex ℝ Θ)
    (a0 : A) (φ : DynMech S M A) (hφ : φ.IsMarkov) (st : AgentStrategy Θ M A) (hs : st.IsValid)
    (T : ℕ) : IsProbabilityMeasure (playLaw ρ f a0 φ st T) := by
  classical
  have : DiscreteMeasurableSpace (M ⊕ Unit) := ⟨fun _ => measurableSet_sum_iff.mpr ⟨.of_discrete,.of_discrete⟩⟩
  have step (t) (x : S × (Fin t → Rec Θ M A)) : IsProbabilityMeasure (stepLaw f a0 φ st t x) := by
    have : IsMarkovKernel (φ.κ t) := hφ t
    have : IsMarkovKernel (st.σ t) := (hs t).2.2
    constructor
    unfold stepLaw
    simp only [Measure.finsetSum_apply, Measure.smul_apply, Measure.add_apply,smul_eq_mul,
      Measure.bind_apply MeasurableSet.univ (Measurable.of_discrete.aemeasurable),
      Measure.map_apply Measurable.of_discrete MeasurableSet.univ,Set.preimage_univ,
      measure_univ,lintegral_one,mul_one]
    convert hf.2 ▸ (ENNReal.ofReal_sum_of_nonneg (s := univ) (fun i _ => hf.1 i)).symm using 1
    all_goals try simp
    apply sum_congr rfl; intro θ _
    rw [← ENNReal.ofReal_add ((hs t).2.1 _).1 (sub_nonneg.mpr ((hs t).2.1 _).2)]
    simp
  induction T with
  | zero => exact Measure.isProbabilityMeasure_map Measurable.of_discrete.aemeasurable
  | succ t ih =>
    constructor
    rw [playLaw,Measure.bind_apply MeasurableSet.univ Measurable.of_discrete.aemeasurable]
    simp [Measure.map_apply Measurable.of_discrete MeasurableSet.univ, measure_univ]


open Filter Topology

section
variable {Ω Θ A : Type*} [Fintype Ω] [Fintype Θ] [Fintype A] [DecidableEq A] [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ] [MeasurableSpace A] [DiscreteMeasurableSpace A]
private theorem priorProb (p : Ω → ℝ) (hp : p ∈ stdSimplex ℝ Ω) : IsProbabilityMeasure (priorMeasure p) := by
  constructor; simp [priorMeasure,Measure.finsetSum_apply,← ENNReal.ofReal_sum_of_nonneg (fun ω _ => hp.1 ω),hp.2]

private theorem avgBound (p : Ω → ℝ) (hp : p ∈ stdSimplex ℝ Ω) (f : Θ → ℝ) (hf : f ∈ stdSimplex ℝ Θ)
    (a0 : A) (g : A → Θ → Ω → ℝ) (C : ℝ) (hC : 0 ≤ C) (hg : ∀ a t ω, |g a t ω| ≤ C)
    (φ : DynMech Ω Θ A) (hφ : φ.IsMarkov) (σ : AgentStrategy Θ Θ A) (hσ : σ.IsValid) (T : ℕ) :
    |avgPayoff (priorMeasure p) f a0 g φ σ T| ≤ C := by
  classical
  have := priorProb p hp
  have : DiscreteMeasurableSpace (Θ ⊕ Unit) := ⟨fun _ => measurableSet_sum_iff.mpr ⟨.of_discrete,.of_discrete⟩⟩
  let P := playLaw (priorMeasure p) f a0 φ σ T
  have : IsProbabilityMeasure P := playProb _ _ hf _ _ hφ _ hσ T
  let V (x : Ω × (Fin T → Rec Θ Θ A)) := 1 / (T:ℝ) * ∑ i, g (x.2 i).2.2 (x.2 i).1 x.1
  have hb (x) : |V x| ≤ C := by
    by_cases ht : T = 0
    · simp [V,ht,hC]
    dsimp [V]; rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 1 / (T:ℝ))]
    calc
      _ ≤ 1 / (T:ℝ) * ∑ _ : Fin T, C := mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => hg ..)) (by positivity)
      _ = _ := by simp [ht]
  change |∫ x, V x ∂P| ≤ C
  calc
    _ ≤ ∫ x, |V x| ∂P := by simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := P) V
    _ ≤ _ := by simpa using integral_mono (μ := P) Integrable.of_finite (integrable_const _) hb


private theorem chanceProb (φ : DynMech Ω Θ A) (hφ : φ.IsMarkov) (a0 : A) (n s m a j) :
    chance φ a0 n s m a j ∈ stdSimplex ℝ A := by
  classical
  cases j with
  | inl j =>
    have : IsMarkovKernel (φ.κ n) := hφ n
    exact ⟨fun _ => ENNReal.toReal_nonneg,by simp [chance,← ENNReal.toReal_sum (fun y _ => measure_ne_top _ _)]⟩
  | inr j => exact ⟨fun y => by dsimp [chance]; split_ifs <;> norm_num,by simp [chance]⟩

end
private theorem cellLimits {Ω Θ A : Type*} [Fintype Ω] [Fintype Θ] [Fintype A] [DecidableEq A]
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ]
    [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (p : Belief Ω) (f : Θ → ℝ) (hf : f ∈ stdSimplex ℝ Θ)
    (u : A → Θ → Ω → ℝ) (a0 : A) (v : A → Θ → Ω → ℝ) (φ : DynMech Ω Θ A)
    (hφ : φ.IsMarkov) (hbr : IsBestResponse (priorMeasure p.val) f a0 u φ truthful)
    (hv : ∀ a t s, Tendsto (fun T => occupation (priorMeasure p.val) f a0 φ truthful T a t s) atTop (𝓝 (v a t s)))
    (k : ℕ) (q : Word Θ A k → Belief Ω) (δ : ℝ)
    (hcov : ∀ T, k ≤ T → ∀ s t a, ∑ h, |marked (mass p.val f (chance φ a0)) h T s t a -
      (q h).val s * ∑ j, marked (mass p.val f (chance φ a0)) h T j t a| ≤ δ) :
    let P := mass p.val f (chance φ a0)
    let m (h : Word Θ A k) := ∑ s, P k s h
    ∃ X : Word Θ A k → A → Θ → Ω → ℝ,
      (∀ h a t s, 0 ≤ X h a t s ∧ X h a t s ≤ m h) ∧
      (∀ a t s, ∑ h, X h a t s = v a t s) ∧
      (∀ h t, ∑ s, ∑ a, X h a t s = m h*f t) ∧
      (∀ h (quit : Prop) σ, IsUndetectable f σ → payoffTest (X h)
        (fun a t s => (if quit then u a0 t s else reversePay f u σ a t s)-u a t s) ≤ 0) ∧
      (∀ s t a, ∑ h, |X h a t s - (q h).val s * ∑ j, X h a t j| ≤ δ) := by
  classical
  intro P m
  let ρ := priorMeasure p.val
  have : IsProbabilityMeasure ρ := priorProb p.val p.property
  have hQ := chanceProb φ hφ a0
  have hp := truthfulPrefixMass p.val p.property f hf (chance φ a0) hQ
  have nn n s x : 0 ≤ P n s x := (hp.1 n).1 (s,x)
  have m0 h : 0 ≤ m h := sum_nonneg fun s _ => nn k s h
  have ms : ∑ h, m h = 1 := by dsimp [m]; rw [sum_comm]; simpa only [Fintype.sum_prod_type] using (hp.1 k).2
  have m1 h : m h ≤ 1 := (single_le_sum (fun j _ => m0 j) (mem_univ h)).trans_eq ms
  have bf {T} (x : Word Θ A T) (y : Θ × A) : 0 ≤ freq x y ∧ freq x y ≤ 1 := by
    refine ⟨by unfold freq; positivity,?_⟩
    by_cases b : T = 0
    · subst T; simp [freq]
    · rw [freq,one_div,← div_eq_inv_mul,div_le_one (by exact_mod_cast Nat.pos_of_ne_zero b)]
      exact (sum_le_sum (g := fun _ => (1:ℝ)) (by intro i _; split_ifs <;> norm_num)).trans_eq (by simp)
  have bound h T s t a : 0 ≤ marked P h T s t a ∧ marked P h T s t a ≤ m h := by
    refine ⟨sum_nonneg (fun x _ => by split_ifs; exacts [mul_nonneg (nn ..) (bf ..).1,le_rfl]),?_⟩
    by_cases e : k ≤ T
    · have hh x : Hit h x ↔ take e x = h := ⟨fun ⟨_,e'⟩ => e',fun e' => ⟨e,e'⟩⟩
      have eqp : (∑ x : Word Θ A T, if take e x = h then P T s x else 0) = P k s h := by
        convert! hp.2.1 k T e s h using 1
        apply sum_congr rfl; intro x _; by_cases b : take e x = h <;> simp only [P,b,if_true,if_false]
      refine (sum_le_sum (g := fun x => if take e x = h then P T s x else 0) (fun x _ => ?_)).trans (eqp.le.trans (single_le_sum (fun j _ => nn k j h) (mem_univ s)))
      by_cases b : take e x = h <;> simp only [hh,b,if_true,if_false,le_refl]
      exact mul_le_of_le_one_right (nn ..) (bf ..).2
    · have hh (x : Word Θ A T) : ¬ Hit h x := fun h => e h.choose
      simpa only [marked,hh,if_false,sum_const_zero] using m0 h
  let Z (T : ℕ) (h : Word Θ A k) (a : A) (t : Θ) (s : Ω) : UnitBox :=
    ⟨marked P h T s t a,(bound ..).1,(bound h T s t a).2.trans (m1 h)⟩
  obtain ⟨z,l,hl,hz⟩ := CompactSpace.tendsto_subseq Z
  let X h a t s := (z h a t s).val
  have co h a t s : Tendsto (fun n => marked P h (l n) s t a) atTop (𝓝 (X h a t s)) :=
    continuous_subtype_val.continuousAt.tendsto.comp (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hz h) a) t) s)
  have tests h (g : A → Θ → Ω → ℝ) : Tendsto (fun n => test P h (l n) g) atTop (𝓝 (payoffTest (X h) g)) :=
    tendsto_finsetSum _ (fun s _ => tendsto_finsetSum _ (fun t _ => tendsto_finsetSum _ (fun a _ => (co h a t s).mul_const _)))
  have truth g : Tendsto (fun T => avgPayoff ρ f a0 g φ truthful T) atTop (𝓝 (payoffTest v g)) := by
    have ht := tendsto_finsetSum univ (fun s _ => tendsto_finsetSum univ (fun t _ => tendsto_finsetSum univ (fun a _ => (hv a t s).mul_const (g a t s))))
    exact ht.congr (fun T => (payoffOccupationIdentity ρ f hf a0 g φ hφ truthful hbr.1 T).symm)
  have dev := deviationAfterPrefix p f hf a0 u φ hφ
  refine ⟨X,fun h a t s => ⟨(z h a t s).property.1,le_of_tendsto' (co h a t s) (fun _ => (bound ..).2)⟩,?_,?_,?_,?_⟩
  · intro a t s
    let g (a' : A) (t' : Θ) (s' : Ω) : ℝ := if s' = s then (if t' = t then (if a' = a then 1 else 0) else 0) else 0
    have eval (b : A → Θ → Ω → ℝ) : payoffTest b g = b a t s := by
      simp [payoffTest,g,mul_ite,sum_ite_irrel]
    have he := (dev.1 g).add (truth g)
    simp only [sub_add_cancel,zero_add,eval] at he
    have emp : ∀ T, test P (Fin.elim0 : Word Θ A 0) T g = marked P Fin.elim0 T s t a :=
      fun T => eval (fun a t s => marked P Fin.elim0 T s t a)
    have sumh T (e : k ≤ T) : (∑ h : Word Θ A k, marked P h T s t a) = marked P (Fin.elim0 : Word Θ A 0) T s t a := by
      have hh (h : Word Θ A k) (x : Word Θ A T) : Hit h x ↔ take e x = h := ⟨fun ⟨_,h'⟩ => h',fun h' => ⟨e,h'⟩⟩
      have h0 (x : Word Θ A T) : Hit (Fin.elim0 : Word Θ A 0) x := ⟨Nat.zero_le _,Subsingleton.elim ..⟩
      simp only [marked,hh,h0,if_true]; rw [sum_comm]; simp
    have he' : Tendsto (fun T => marked P (Fin.elim0 : Word Θ A 0) T s t a) atTop (𝓝 (v a t s)) := by
      apply he.congr; intro T; change test P Fin.elim0 T g - _ + _ = _; rw [sub_add_cancel,emp]
    exact tendsto_nhds_unique (tendsto_finsetSum _ (fun h _ => co h a t s)) ((he'.congr' ((eventually_ge_atTop k).mono (fun T h => (sumh T h).symm))).comp hl.tendsto_atTop)
  · intro h t
    exact tendsto_nhds_unique (tendsto_finsetSum _ (fun s _ => tendsto_finsetSum _ (fun a _ => co h a t s))) ((prefixTypeOccupation p f hf _ hQ k h t).comp hl.tendsto_atTop)
  · intro h quit σ hσ
    let d a t s := (if quit then u a0 t s else reversePay f u σ a t s)-u a t s
    obtain ⟨st,hs,hd⟩ := dev.2 k h quit σ hσ
    let Y T := avgPayoff ρ f a0 u φ st T
    have hy : Tendsto (Y ∘ l) atTop (𝓝 (payoffTest (X h) d + payoffTest v u)) := by
      have he := ((tests h d).sub (hd.comp hl.tendsto_atTop)).add ((truth u).comp hl.tendsto_atTop)
      rw [sub_zero] at he
      apply he.congr; intro n; dsimp only [Function.comp_apply,Y,d,P,ρ]; ring
    obtain ⟨C,hC⟩ := (Set.finite_range (fun z : A × Θ × Ω => |u z.1 z.2.1 z.2.2|)).bddAbove
    have bd (T) : |Y T| ≤ max 0 C := avgBound p.val p.property f hf a0 u _ (le_max_left ..) (fun a t s => (hC (Set.mem_range_self (a,t,s))).trans (le_max_right ..)) φ hφ st hs T
    have hb : (map l atTop).IsBoundedUnder (· ≥ ·) Y := ⟨-(max 0 C),show ∀ᶠ T : ℕ in map l atTop, -(max 0 C) ≤ Y T from Eventually.of_forall (fun T => (abs_le.mp (bd T)).1)⟩
    have ha : atTop.IsBoundedUnder (· ≤ ·) Y := ⟨max 0 C,show ∀ᶠ T : ℕ in atTop, Y T ≤ max 0 C from Eventually.of_forall (fun T => (abs_le.mp (bd T)).2)⟩
    have le := (hl.tendsto_atTop.limsup_comp_le_limsup hb.isCoboundedUnder_le ha).trans (hbr.2 st hs)
    rw [hy.limsup_eq,(truth u).liminf_eq] at le
    linarith
  · intro s t a
    have he := tendsto_finsetSum univ (fun h _ => ((co h a t s).sub ((tendsto_finsetSum univ (fun j _ => co h a t j)).const_mul ((q h).val s))).abs)
    exact le_of_tendsto he ((hl.tendsto_atTop.eventually (eventually_ge_atTop k)).mono (fun n e => hcov (l n) e s t a))
private def joint {Ω Θ A : Type*} [Fintype Ω] [Fintype A] (x : Cell Ω Θ A) (a : A) (t : Θ) (s : Ω) : ℝ := (x.2.2 a t s).val
private def gap {Ω Θ A : Type*} [Fintype Ω] [Fintype Θ] [Fintype A] (f : Θ → ℝ) (x : Cell Ω Θ A) : ℝ :=
  ∑ s, ∑ t, ∑ a, |joint x a t s - x.1.val s*f t*(x.2.1 t).val a|

private theorem supportFromCells {Ω Θ A : Type*} [Fintype Ω] [Fintype Θ] [Fintype A]
    (p : Ω → ℝ) (f : Θ → ℝ) (hf : f ∈ stdSimplex ℝ Θ) (u : A → Θ → Ω → ℝ) (a0 : A)
    (v : A → Θ → Ω → ℝ) (L : StrongDual ℝ ((Ω → ℝ) × (A → Θ → Ω → ℝ)))
    (cells : ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (w : Fin N → ℝ) (x : Fin N → Cell Ω Θ A),
      w ∈ stdSimplex ℝ _ ∧
      (∀ i, (∀ σ, IsUndetectable f σ → payoffTest (joint (x i)) (reversePay f u σ) ≤ payoffTest (joint (x i)) u) ∧
        payoffTest (joint (x i)) (fun _ t s => u a0 t s) ≤ payoffTest (joint (x i)) u) ∧
      (∑ i, w i * L ((x i).1.val,joint (x i))) = L (p,v) ∧ (∑ i, w i * gap f (x i)) ≤ ε) :
    ∃ (q : Belief Ω) (r : Θ → Belief A),
      LacksPUD f (payoffAt u q.val) (fun t => (r t).val) ∧ ExAnteIR f (payoffAt u q.val) a0 (fun t => (r t).val) ∧
      L (p,v) ≤ L (q.val,fun a t s => q.val s * f t * (r t).val a) := by
  classical
  let K : Set (Cell Ω Θ A) := {x | (∀ σ, IsUndetectable f σ → payoffTest (joint x) (reversePay f u σ) ≤ payoffTest (joint x) u) ∧
    payoffTest (joint x) (fun _ t s => u a0 t s) ≤ payoffTest (joint x) u}
  let F (x : Cell Ω Θ A) := L (x.1.val,joint x)
  have coord a t s : Continuous (fun x : Cell Ω Θ A => joint x a t s) := by unfold joint; fun_prop
  have testCont (g : A → Θ → Ω → ℝ) : Continuous (fun x : Cell Ω Θ A => payoffTest (joint x) g) := by unfold payoffTest; fun_prop
  have hK : IsCompact K := by
    apply IsClosed.isCompact
    simp only [K,Set.setOf_and,Set.setOf_forall]; apply IsClosed.inter
    · apply isClosed_iInter; intro σ; apply isClosed_iInter; intro _; exact isClosed_le (testCont _) (testCont _)
    · exact isClosed_le (testCont _) (testCont _)
  have hF : Continuous F := by
    apply L.continuous.comp
    exact (continuous_subtype_val.comp continuous_fst).prodMk (continuous_pi fun a => continuous_pi fun t => continuous_pi fun s => coord a t s)
  have conq (s : Ω) : Continuous (fun x : Cell Ω Θ A => x.1.val s) := (continuous_apply s).comp (continuous_subtype_val.comp continuous_fst)
  have conr (t : Θ) (a : A) : Continuous (fun x : Cell Ω Θ A => (x.2.1 t).val a) := (continuous_apply a).comp (continuous_subtype_val.comp ((continuous_apply t).comp (continuous_fst.comp continuous_snd)))
  have hG : Continuous (gap (Ω := Ω) (A := A) f) := by unfold gap; fun_prop
  have hn (x : Cell Ω Θ A) : 0 ≤ gap f x := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
  have hpen (n : ℕ) : ∃ x ∈ K, L (p,v)-1/((n:ℝ)+1) ≤ F x-((n:ℝ)+1)*gap f x := by
    let a := (n:ℝ)+1
    have ha : 0 < a := by dsimp [a]; positivity
    obtain ⟨N,w,x,hw,hx,hmean,hg⟩ := cells (1/a^2) (by positivity)
    let U i := F (x i)-a*gap f (x i)
    have mean : L (p,v)-1/a ≤ ∑ i, w i * U i := by
      simp only [U,mul_sub,sum_sub_distrib]
      rw [show (∑ i, w i * F (x i)) = _ from hmean]
      have factor : (∑ i, w i*(a*gap f (x i))) = a*∑ i, w i*gap f (x i) := by rw [mul_sum]; apply sum_congr rfl; intro i _; ring
      rw [factor]; apply sub_le_sub_left
      exact (mul_le_mul_of_nonneg_left hg ha.le).trans_eq (by field_simp)
    have ne : Nonempty (Fin N) := by by_contra! hh; letI : IsEmpty (Fin N) := hh; simpa using hw.2
    obtain ⟨j,_,hj⟩ := exists_max_image univ U ⟨Classical.choice ne,mem_univ _⟩
    refine ⟨x j,hx j,mean.trans ?_⟩
    calc
      _ ≤ ∑ i, w i * U j := sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hj i hi) (hw.1 i))
      _ = _ := by rw [← sum_mul,hw.2,one_mul]
  obtain ⟨x,hx,hg,hL⟩ := penalizedCompact K hK F (gap f) hF.continuousOn hG.continuousOn (fun x _ => hn x) (L (p,v)) hpen
  have fact a t s : joint x a t s = x.1.val s * f t * (x.2.1 t).val a := by
    let D (s t a) := |joint x a t s - x.1.val s * f t * (x.2.1 t).val a|
    have d0 s t a : 0 ≤ D s t a := abs_nonneg _
    have z : |joint x a t s - x.1.val s * f t * (x.2.1 t).val a| ≤ gap f x :=
      calc
        D s t a ≤ ∑ a', D s t a' := single_le_sum (fun a _ => d0 s t a) (mem_univ a)
        _ ≤ ∑ t', ∑ a', D s t' a' := single_le_sum (fun t _ => sum_nonneg (fun a _ => d0 s t a)) (mem_univ t)
        _ ≤ ∑ s', ∑ t', ∑ a', D s' t' a' := single_le_sum (fun s _ => sum_nonneg (fun t _ => sum_nonneg (fun a _ => d0 s t a))) (mem_univ s)
    rw [hg] at z; exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm z (abs_nonneg _)))
  have jf : joint x = fun a t s => x.1.val s * f t * (x.2.1 t).val a := funext fun a => funext fun t => funext fun s => fact a t s
  change (_ ∧ _) at hx
  rw [jf] at hx
  obtain ⟨h1,h2⟩ := (factorIncentives x.1 f hf u a0 x.2.1).mp hx
  exact ⟨x.1,x.2.1,h1,h2,by simpa only [F,jf] using hL⟩
theorem solution {Ω Θ A : Type*} [Fintype Ω] [Fintype Θ] [Fintype A] [DecidableEq A]
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ]
    [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (p : Ω → ℝ) (hp : p ∈ stdSimplex ℝ Ω) (f : Θ → ℝ) (hf : f ∈ stdSimplex ℝ Θ)
    (u : A → Θ → Ω → ℝ) (a0 : A) (v : A → Θ → Ω → ℝ) (φ : DynMech Ω Θ A)
    (hφ : φ.IsMarkov) (hpart : IsFullParticipation a0 φ)
    (hbr : IsBestResponse (priorMeasure p) f a0 u φ truthful)
    (hv : ∀ a t ω, Tendsto (fun T => occupation (priorMeasure p) f a0 φ truthful T a t ω) atTop (𝓝 (v a t ω)))
    (L : StrongDual ℝ ((Ω → ℝ) × (A → Θ → Ω → ℝ))) :
    ∃ (μ : Belief Ω) (r : Θ → Belief A),
      LacksPUD f (payoffAt u μ.val) (fun t => (r t).val) ∧
      ExAnteIR f (payoffAt u μ.val) a0 (fun t => (r t).val) ∧
      L (p,v) ≤ L (μ.val,fun a t ω => μ.val ω * f t * (r t).val a) := by
  classical
  apply supportFromCells p f hf u a0 v L
  intro ε hε
  let N : ℝ := Fintype.card Ω * (Fintype.card Θ : ℝ) * (Fintype.card A : ℝ)
  have hN : 0 ≤ N := by unfold N; positivity
  let δ := ε/(N+1)
  have hd : 0 < δ := div_pos hε (by positivity)
  let Q := chance φ a0
  let P := mass p f Q
  let prior : Belief Ω := ⟨p,hp⟩
  have hQ := chanceProb φ hφ a0
  have hP := truthfulPrefixMass p hp f hf Q hQ
  obtain ⟨k,q,hq,hcov⟩ := prefixOccupationLearning prior P hP.1 hP.2.1 δ hd
  obtain ⟨X,hX,hsum,hrow,hdev,hsmall⟩ := cellLimits prior f hf u a0 v φ hφ hbr hv k q δ hcov
  let m (h : Word Θ A k) := ∑ s, P k s h
  have hm : m ∈ stdSimplex ℝ _ := ⟨fun h => sum_nonneg (fun s _ => (hP.1 k).1 (s,h)),by dsimp [m]; rw [sum_comm]; simpa only [Fintype.sum_prod_type] using (hP.1 k).2⟩
  let b h a t s : UnitBox := ⟨X h a t s / m h,div_nonneg (hX ..).1 (hm.1 h),by
    by_cases hz : m h = 0
    · simp [hz]
    · exact (div_le_one (lt_of_le_of_ne (hm.1 h) (Ne.symm hz))).mpr (hX ..).2⟩
  have product h a t s : m h * (b h a t s).val = X h a t s := by
    by_cases hz : m h = 0
    · rw [hz,zero_mul]; exact le_antisymm (hX ..).1 ((hX ..).2.trans_eq hz)
    · dsimp only [b]; field_simp
  let J h t a := ∑ s, X h a t s
  have j0 h t a : 0 ≤ J h t a := sum_nonneg fun s _ => (hX ..).1
  have jrow h t : ∑ a, J h t a = m h*f t := sum_comm.trans (hrow h t)
  let r h t : Belief A := if z : m h*f t = 0 then ⟨fun a => if a = a0 then 1 else 0,fun a => by dsimp; split_ifs <;> norm_num,by simp⟩ else
    ⟨fun a => J h t a/(m h*f t),fun a => div_nonneg (j0 ..) (mul_nonneg (hm.1 _) (hf.1 _)),by rw [← sum_div,jrow,div_self z]⟩
  have rp h t a : (m h*f t)*(r h t).val a = J h t a := by
    by_cases hz : m h*f t = 0
    · rw [hz,zero_mul]; exact le_antisymm (j0 ..) ((single_le_sum (fun a _ => j0 h t a) (mem_univ a)).trans_eq ((jrow h t).trans hz))
    · simp only [r,dif_neg hz]; generalize m h*f t = d at hz ⊢; field_simp
  let x (h : Word Θ A k) : Cell Ω Θ A := (q h,r h,b h)
  have testScale h (g : A → Θ → Ω → ℝ) :
      payoffTest (joint (x h)) g = payoffTest (X h) g / m h := by
    simp only [payoffTest,sum_div,joint,x,b,div_mul_eq_mul_div]
  have bc h (g : A → Θ → Ω → ℝ) (hle : payoffTest (X h) (fun a t s => g a t s-u a t s) ≤ 0) :
      payoffTest (joint (x h)) g ≤ payoffTest (joint (x h)) u := by
    have e : payoffTest (X h) (fun a t s => g a t s-u a t s) = payoffTest (X h) g - payoffTest (X h) u := by simp only [payoffTest,mul_sub,sum_sub_distrib]
    rw [e] at hle; rw [testScale,testScale]; exact div_le_div_of_nonneg_right (sub_nonpos.mp hle) (hm.1 h)
  let idrow (t j : Θ) := if j = t then (1:ℝ) else 0
  have hid : IsUndetectable f idrow := ⟨fun t => ⟨fun j => by dsimp [idrow]; split_ifs <;> norm_num, by simp [idrow]⟩,fun j => by simp [idrow,mul_ite]⟩
  let e := (Fintype.equivFin (Word Θ A k)).symm
  refine ⟨_,m ∘ e,x ∘ e,⟨fun i => hm.1 _,(e.sum_comp m).trans hm.2⟩,?_,?_,?_⟩
  · intro i; refine ⟨fun σ hσ => bc _ _ ?_,bc _ _ ?_⟩
    · simpa only [if_false] using hdev (e i) False σ hσ
    · simpa only [if_true] using hdev (e i) True idrow hid
  · simp only [Function.comp_apply]; rw [e.sum_comp (fun h => m h * L ((x h).1.val,joint (x h)))]
    let z h : ((Ω → ℝ) × (A → Θ → Ω → ℝ)) := ((x h).1.val,joint (x h))
    have mean : (∑ h, m h • z h) = (p,v) := by
      apply Prod.ext
      · funext s
        simp only [Prod.fst_sum,Prod.smul_fst,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,z,x]
        change ∑ h, (∑ j, P k j h) * (q h).val s = p s
        simp_rw [hq]; exact hP.2.2.1 k s
      · funext a t s
        simp only [Prod.snd_sum,Prod.smul_snd,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,z,joint,x,product]
        exact hsum a t s
    simpa only [map_sum,map_smul,smul_eq_mul,z] using congrArg L mean
  · simp only [Function.comp_apply]; rw [e.sum_comp (fun h => m h * gap f (x h))]
    have eh h : m h*gap f (x h) = ∑ s, ∑ t, ∑ a, |X h a t s - (q h).val s * ∑ j, X h a t j| := by
      unfold gap; conv_lhs => simp only [mul_sum]
      apply sum_congr rfl; intro s _; apply sum_congr rfl; intro t _; apply sum_congr rfl; intro a _
      rw [← abs_of_nonneg (hm.1 h),← abs_mul,mul_sub]
      change |m h * (b h a t s).val - m h*((q h).val s*f t*(r h t).val a)| = _
      rw [product,show m h*((q h).val s*f t*(r h t).val a) = (q h).val s*((m h*f t)*(r h t).val a) by ring,rp]
    simp only [eh]; rw [sum_comm]
    conv_lhs => enter [2,s]; rw [sum_comm]; enter [2,t]; rw [sum_comm]
    refine (sum_le_sum (fun s _ => sum_le_sum (fun t _ => sum_le_sum (fun a _ => hsmall s t a)))).trans ?_
    simp only [sum_const,card_univ,nsmul_eq_mul]
    have he : N*δ ≤ ε := by dsimp [δ]; rw [← mul_div_assoc,div_le_iff₀ (by positivity)]; nlinarith
    dsimp [N] at he; linarith only [he,show (Fintype.card Ω : ℝ)*((Fintype.card Θ:ℝ)*((Fintype.card A:ℝ)*δ)) = (Fintype.card Ω:ℝ)*(Fintype.card Θ:ℝ)*(Fintype.card A:ℝ)*δ by ring]
