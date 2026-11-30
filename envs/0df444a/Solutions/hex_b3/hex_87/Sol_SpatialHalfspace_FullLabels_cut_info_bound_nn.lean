-- Prove2me | solution 1 for SpatialHalfspace.FullLabels.cut_info_bound_nn
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T02:45:08.799426+00:00
-- url     : https://prove2.me/submissions/95a947ab-f514-4f9b-97a3-95cbd1f294e3

import Theorems.hex_d4.hex_ce.Thm_SpatialHalfspace_FullLabels_gibbs_kraft_bound
import Theorems.hex_65.hex_9e.Thm_SpatialHalfspace_FullLabels_transcript_kraft
import Theorems.hex_cb.hex_bb.Thm_SpatialHalfspace_FullLabels_pi_avg_split

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace CUTAux
open SpatialHalfspace.FullLabels

set_option linter.unusedSectionVars false
variable {U : Type} (A : U → Prop) [DecidablePred A] {Inp Tp : Type}

/-- merged bits -/
def mS (s : ({u // A u} → Bool × Inp) × Tp) (y : {u // ¬ A u} → Bool × Inp) : U → Bool :=
  fun u => if h : A u then (s.1 ⟨u, h⟩).1 else (y ⟨u, h⟩).1

/-- merged inputs -/
def mX (s : ({u // A u} → Bool × Inp) × Tp) (y : {u // ¬ A u} → Bool × Inp) : U → Inp :=
  fun u => if h : A u then (s.1 ⟨u, h⟩).2 else (y ⟨u, h⟩).2

variable [MeasurableSpace Inp] [MeasurableSpace Tp]

lemma measurable_mS :
    Measurable (fun q : (({u // A u} → Bool × Inp) × Tp) × ({u // ¬ A u} → Bool × Inp) =>
      mS A q.1 q.2) := by
  apply measurable_pi_lambda
  intro u
  by_cases h : A u
  · simp only [mS, h, dite_true]
    exact measurable_fst.comp ((measurable_pi_apply _).comp (measurable_fst.comp measurable_fst))
  · simp only [mS, h, dite_false]
    exact measurable_fst.comp ((measurable_pi_apply _).comp measurable_snd)

lemma measurable_mX :
    Measurable (fun q : (({u // A u} → Bool × Inp) × Tp) × ({u // ¬ A u} → Bool × Inp) =>
      mX A q.1 q.2) := by
  apply measurable_pi_lambda
  intro u
  by_cases h : A u
  · simp only [mX, h, dite_true]
    exact measurable_snd.comp ((measurable_pi_apply _).comp (measurable_fst.comp measurable_fst))
  · simp only [mX, h, dite_false]
    exact measurable_snd.comp ((measurable_pi_apply _).comp measurable_snd)

lemma measurable_mX_right (s : ({u // A u} → Bool × Inp) × Tp) :
    Measurable (fun y : {u // ¬ A u} → Bool × Inp => mX A s y) :=
  (measurable_mX A).comp (measurable_const.prodMk measurable_id)

lemma measurable_mS_right (s : ({u // A u} → Bool × Inp) × Tp) :
    Measurable (fun y : {u // ¬ A u} → Bool × Inp => mS A s y) :=
  (measurable_mS A).comp (measurable_const.prodMk measurable_id)

/-- the joint map into the original space -/
lemma measurable_joint :
    Measurable (fun q : (({u // A u} → Bool × Inp) × Tp) × ({u // ¬ A u} → Bool × Inp) =>
      ((mS A q.1 q.2, mX A q.1 q.2), q.1.2)) :=
  ((measurable_mS A).prodMk (measurable_mX A)).prodMk (measurable_snd.comp measurable_fst)

lemma mX_of_pos (s : ({u // A u} → Bool × Inp) × Tp) (y : {u // ¬ A u} → Bool × Inp) {u : U}
    (h : A u) : mX A s y u = (s.1 ⟨u, h⟩).2 := dif_pos h

lemma mS_of_neg (s : ({u // A u} → Bool × Inp) × Tp) (y : {u // ¬ A u} → Bool × Inp) {u : U}
    (h : ¬ A u) : mS A s y u = (y ⟨u, h⟩).1 := dif_neg h

lemma cast_sum {ι : Type} (s : Finset ι) (f : ι → ℕ∞) :
    ((∑ i ∈ s, f i : ℕ∞) : ℝ≥0∞) = ∑ i ∈ s, (f i : ℝ≥0∞) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ENat.toENNReal_add, ih]

end CUTAux

open SpatialHalfspace.FullLabels CUTAux in
open Classical in
theorem solution {p : ℕ} {U : Type} [Fintype U] [DecidableEq U] (S : Substrate p U)
    {Inp Out : Type} [MeasurableSpace Inp] (Pr : Protocol S Inp Out)
    (κ : U → Bool → Measure Inp) (hκ : ∀ u b, IsProbabilityMeasure (κ u b))
    (hlegal : ∀ σ : U → Bool, Pr.Legal (Measure.pi fun u => κ u (σ u)))
    (hmeas : Pr.MeasurableTranscripts)
    (est : Out → U → Bool)
    (hest : ∀ u, Measurable fun xR : (U → Inp) × Pr.Tape => est (Pr.rootOutput xR.1 xR.2) u)
    (Q : Finset U) (W : Set (Fin S.N)) (hW : S.root ∈ W) (r : ℕ) (γ : ℝ) (hγ : 0 ≤ γ)
    (hrec : ∀ σ : U → Bool, ENNReal.ofReal γ ≤ ((Measure.pi fun u => κ u (σ u)).prod Pr.tapeLaw)
        {xR | (Q.filter fun u => est (Pr.rootOutput xR.1 xR.2) u ≠ σ u).card ≤ r})
    (B : ℝ) (hB1 : 1 ≤ B)
    (hB : ∀ c : {u // u ∈ Q ∧ S.ι u ∉ W} → Bool,
      ((Finset.univ.filter fun ψ : {u // u ∈ Q ∧ S.ι u ∉ W} → Bool =>
        hammingDist ψ c ≤ r).card : ℝ) ≤ B) :
    ENNReal.ofReal (γ * ((Fintype.card {u // u ∈ Q ∧ S.ι u ∉ W} : ℝ) - Real.logb 2 B) - 1) ≤
      ((Fintype.card (U → Bool) : ℝ≥0∞))⁻¹ *
        ∑ σ : U → Bool, Pr.cutTraffic (Measure.pi fun u => κ u (σ u)) W := by
  -- trivial case
  set Aval : ℝ := (Fintype.card {u // u ∈ Q ∧ S.ι u ∉ W} : ℝ) - Real.logb 2 B with hAval
  rcases lt_or_ge Aval 0 with hneg | hpos
  · have : γ * Aval - 1 ≤ 0 := by nlinarith
    rw [ENNReal.ofReal_of_nonpos this]; exact bot_le
  let A : U → Prop := fun u => S.ι u ∈ W
  let lam : ∀ u : U, Measure (Bool × Inp) := fun u =>
    (2⁻¹ : ℝ≥0∞) • ((κ u false).map (Prod.mk false) + (κ u true).map (Prod.mk true))
  have hlamP : ∀ u, IsProbabilityMeasure (lam u) := by
    intro u
    constructor
    simp only [lam, Measure.smul_apply, Measure.add_apply, smul_eq_mul]
    rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, Measure.map_apply (by fun_prop) MeasurableSet.univ]
    simp only [Set.preimage_univ, measure_univ]
    rw [one_add_one_eq_two, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]
  let Pin := (Measure.pi fun u : {u // A u} => lam u).prod Pr.tapeLaw
  let Pout := Measure.pi fun u : {u // ¬ A u} => lam u
  have : IsProbabilityMeasure Pout := by
    have : ∀ u : {u // ¬ A u}, IsProbabilityMeasure (lam u) := fun u => hlamP u
    infer_instance
  have : IsProbabilityMeasure Pin := by
    have : ∀ u : {u // A u}, IsProbabilityMeasure (lam u) := fun u => hlamP u
    infer_instance
  -- the split identity
  have hsplit := fun f hf => pi_avg_split κ hκ Pr.tapeLaw A f hf
  -- traffic function
  let Lf : (U → Inp) × Pr.Tape → ℝ≥0∞ :=
    fun xR => ∑ e : ↥(S.boundary W), ((Pr.transcript xR.1 xR.2 e).len : ℝ≥0∞)
  have hLmeas : Measurable Lf := by
    apply Finset.measurable_sum
    intro e _
    exact (Measurable.of_discrete (f := fun T : Transcript => ((T.len : ℕ∞) : ℝ≥0∞))).comp (hmeas e)
  have hcut : ∀ ν : Measure (U → Inp), Pr.cutTraffic ν W = ∫⁻ xR, Lf xR ∂(ν.prod Pr.tapeLaw) := by
    intro ν
    show _ = ∫⁻ xR, ∑ e : ↥(S.boundary W), ((Pr.transcript xR.1 xR.2 e).len : ℝ≥0∞) ∂(ν.prod Pr.tapeLaw)
    rw [lintegral_finsetSum Finset.univ
      (f := fun (e : ↥(S.boundary W)) (xR : (U → Inp) × Pr.Tape) =>
        ((Pr.transcript xR.1 xR.2 e).len : ℝ≥0∞)) (fun e _ =>
      (Measurable.of_discrete (f := fun T : Transcript => ((T.len : ℕ∞) : ℝ≥0∞))).comp (hmeas e))]
    unfold Protocol.cutTraffic Protocol.expLen
    rw [← Finset.sum_filter]
    exact Finset.sum_subtype _ (fun e => by simp) _
  -- recovery
  let Erec : Set (((U → Bool) × (U → Inp)) × Pr.Tape) :=
    {z | (Q.filter fun u => est (Pr.rootOutput z.1.2 z.2) u ≠ z.1.1 u).card ≤ r}
  have hErec : MeasurableSet Erec := by
    have hΦ : Measurable (fun z : ((U → Bool) × (U → Inp)) × Pr.Tape =>
        (z.1.1, fun u => est (Pr.rootOutput z.1.2 z.2) u)) :=
      (measurable_fst.comp measurable_fst).prodMk (measurable_pi_lambda _ fun u =>
        (hest u).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    have : Erec = (fun z : ((U → Bool) × (U → Inp)) × Pr.Tape =>
        (z.1.1, fun u => est (Pr.rootOutput z.1.2 z.2) u)) ⁻¹'
        {w : (U → Bool) × (U → Bool) | (Q.filter fun u => w.2 u ≠ w.1 u).card ≤ r} := rfl
    rw [this]; exact hΦ (Set.to_countable _).measurableSet
  have hcard0 : (Fintype.card (U → Bool) : ℝ≥0∞) ≠ 0 := by simp
  have hrecavg : ENNReal.ofReal γ ≤
      ∫⁻ s, ∫⁻ y, Erec.indicator (1 : ((U → Bool) × (U → Inp)) × Pr.Tape → ℝ≥0∞) ((mS A s y, mX A s y), s.2) ∂Pout ∂Pin := by
    refine le_trans ?_ (le_of_eq (hsplit _ (measurable_one.indicator hErec)))
    have hσ : ∀ σ : U → Bool, ENNReal.ofReal γ ≤ ∫⁻ xR, Erec.indicator (1 : ((U → Bool) × (U → Inp)) × Pr.Tape → ℝ≥0∞) ((σ, xR.1), xR.2)
        ∂((Measure.pi fun u => κ u (σ u)).prod Pr.tapeLaw) := by
      intro σ
      have hm : MeasurableSet {xR : (U → Inp) × Pr.Tape | ((σ, xR.1), xR.2) ∈ Erec} :=
        ((measurable_const.prodMk measurable_fst).prodMk measurable_snd) hErec
      have : (fun xR : (U → Inp) × Pr.Tape => Erec.indicator (1 : ((U → Bool) × (U → Inp)) × Pr.Tape → ℝ≥0∞) ((σ, xR.1), xR.2)) =
          {xR : (U → Inp) × Pr.Tape | ((σ, xR.1), xR.2) ∈ Erec}.indicator (1 : (U → Inp) × Pr.Tape → ℝ≥0∞) := by
        funext xR; simp only [Set.indicator_apply, Set.mem_setOf_eq, Pi.one_apply]
      rw [this, lintegral_indicator_one hm]
      exact hrec σ
    calc ENNReal.ofReal γ = (Fintype.card (U → Bool) : ℝ≥0∞)⁻¹ * ∑ σ : U → Bool, ENNReal.ofReal γ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
            ENNReal.inv_mul_cancel hcard0 (by simp), one_mul]
      _ ≤ _ := by gcongr with σ; exact hσ σ
  -- zero lemma
  have hzero : ∀ F : ((U → Bool) × (U → Inp)) × Pr.Tape → ℝ≥0∞, Measurable F →
      ∫⁻ s, ∫⁻ y, F ((mS A s y, mX A s y), s.2) ∂Pout ∂Pin = 0 →
      ∀ᵐ s ∂Pin, ∀ᵐ y ∂Pout, F ((mS A s y, mX A s y), s.2) = 0 := by
    intro F hF h0
    have hFj : Measurable (fun q : (({u // A u} → Bool × Inp) × Pr.Tape) × ({u // ¬ A u} → Bool × Inp) =>
        F ((mS A q.1 q.2, mX A q.1 q.2), q.1.2)) := hF.comp (measurable_joint A)
    have h1 := (lintegral_eq_zero_iff (hFj.lintegral_prod_right' (ν := Pout))).1 h0
    filter_upwards [h1] with s hs
    exact (lintegral_eq_zero_iff (hFj.comp (measurable_const.prodMk measurable_id))).1 hs
  -- termination
  have hterm : ∀ᵐ s ∂Pin, ∀ᵐ y ∂Pout, Pr.Terminates (mX A s y) s.2 := by
    have hN : ∀ σ : U → Bool, ∃ N : Set ((U → Inp) × Pr.Tape), MeasurableSet N ∧
        {xR | ¬ Pr.Terminates xR.1 xR.2} ⊆ N ∧
        ((Measure.pi fun u => κ u (σ u)).prod Pr.tapeLaw) N = 0 := by
      intro σ
      obtain ⟨N, h1, h2, h3⟩ := exists_measurable_superset_of_null (ae_iff.1 (hlegal σ).ae_terminates)
      exact ⟨N, h2, h1, h3⟩
    choose N hNm hNsub hN0 using hN
    let Nall : Set (((U → Bool) × (U → Inp)) × Pr.Tape) := {z | (z.1.2, z.2) ∈ N z.1.1}
    have hNall : MeasurableSet Nall := by
      have : Nall = ⋃ σ0 : U → Bool, ((fun z : ((U → Bool) × (U → Inp)) × Pr.Tape => z.1.1) ⁻¹' {σ0}) ∩
          (fun z : ((U → Bool) × (U → Inp)) × Pr.Tape => (z.1.2, z.2)) ⁻¹' N σ0 := by
        ext z; simp [Nall]
      rw [this]
      exact MeasurableSet.iUnion fun σ0 => ((measurable_fst.comp measurable_fst) (measurableSet_singleton σ0)).inter
        (((measurable_snd.comp measurable_fst).prodMk measurable_snd) (hNm σ0))
    have h0 : ∫⁻ s, ∫⁻ y, Nall.indicator (1 : ((U → Bool) × (U → Inp)) × Pr.Tape → ℝ≥0∞) ((mS A s y, mX A s y), s.2) ∂Pout ∂Pin = 0 := by
      refine le_antisymm (le_trans (le_of_eq (hsplit _ (measurable_one.indicator hNall)).symm) ?_) bot_le
      have : ∀ σ : U → Bool, ∫⁻ xR, Nall.indicator (1 : ((U → Bool) × (U → Inp)) × Pr.Tape → ℝ≥0∞) ((σ, xR.1), xR.2)
          ∂((Measure.pi fun u => κ u (σ u)).prod Pr.tapeLaw) = 0 := by
        intro σ
        have : (fun xR : (U → Inp) × Pr.Tape => Nall.indicator (1 : ((U → Bool) × (U → Inp)) × Pr.Tape → ℝ≥0∞) ((σ, xR.1), xR.2)) = (N σ).indicator (1 : (U → Inp) × Pr.Tape → ℝ≥0∞) := by
          funext xR; simp only [Set.indicator_apply, Nall, Set.mem_setOf_eq, Pi.one_apply]
        rw [this, lintegral_indicator_one (hNm σ), hN0 σ]
      simp [this]
    filter_upwards [hzero _ (measurable_one.indicator hNall) h0] with s hs
    filter_upwards [hs] with y hy
    by_contra hnt
    have : (mX A s y, s.2) ∈ N (mS A s y) := hNsub _ hnt
    simp [Set.indicator_apply, Nall, this] at hy
  -- per-s bound
  have hper : ∀ᵐ s ∂Pin, ENNReal.ofReal Aval *
      ∫⁻ y, Erec.indicator (1 : ((U → Bool) × (U → Inp)) × Pr.Tape → ℝ≥0∞) ((mS A s y, mX A s y), s.2) ∂Pout ≤
      ∫⁻ y, Lf (mX A s y, s.2) ∂Pout + 1 := by
    filter_upwards [hterm] with s hs
    let ι' := {u // u ∈ Q ∧ S.ι u ∉ W}
    let Ψ : ({u // ¬ A u} → Bool × Inp) → (ι' → Bool) := fun y v => (y ⟨v.1, v.2.2⟩).1
    let T : ({u // ¬ A u} → Bool × Inp) → (↥(S.boundary W) → Transcript) :=
      fun y e => Pr.transcript (mX A s y) s.2 e
    let C : Set (↥(S.boundary W) → Transcript) :=
      {τ | ∀ e, ∃ x, Pr.Terminates x s.2 ∧ τ e = Pr.transcript x s.2 e}
    let g : (↥(S.boundary W) → Transcript) → ι' → Bool := fun τ =>
      if h : ∃ y, Pr.Terminates (mX A s y) s.2 ∧ T y = τ then
        fun v => est (Pr.rootOutput (mX A s h.choose) s.2) v.1 else fun _ => false
    have hΨ : Measurable Ψ :=
      measurable_pi_lambda _ fun v => measurable_fst.comp (measurable_pi_apply _)
    have hT : Measurable T :=
      measurable_pi_lambda _ fun e => (hmeas e).comp ((measurable_mX_right A s).prodMk measurable_const)
    have hunif : ∀ ψ, Pout (Ψ ⁻¹' {ψ}) ≤ ((2 : ℝ≥0∞) ^ Fintype.card ι')⁻¹ := by
      intro ψ
      have hset : Ψ ⁻¹' {ψ} = Set.univ.pi (fun u : {u // ¬ A u} =>
          if h : u.1 ∈ Q then {z : Bool × Inp | z.1 = ψ ⟨u.1, h, u.2⟩} else Set.univ) := by
        ext y
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_pi, Set.mem_univ, true_implies]
        constructor
        · rintro rfl u
          split_ifs with h
          · rfl
          · trivial
        · intro hy
          funext v
          have := hy ⟨v.1, v.2.2⟩
          rw [dif_pos v.2.1] at this
          exact this
      have hfac : ∀ u : {u // ¬ A u}, lam u (if h : u.1 ∈ Q then {z : Bool × Inp | z.1 = ψ ⟨u.1, h, u.2⟩}
          else Set.univ) = if u.1 ∈ Q then 2⁻¹ else 1 := by
        intro u
        split_ifs with h
        · have hm : MeasurableSet {z : Bool × Inp | z.1 = ψ ⟨u.1, h, u.2⟩} :=
            measurable_fst (measurableSet_singleton _)
          have := hκ u.1 false; have := hκ u.1 true
          simp only [lam, Measure.smul_apply, Measure.add_apply, smul_eq_mul]
          rw [Measure.map_apply (by fun_prop) hm, Measure.map_apply (by fun_prop) hm]
          cases ψ ⟨u.1, h, u.2⟩ <;> simp
        · exact measure_univ
      rw [hset, Measure.pi_pi]
      simp_rw [hfac]
      rw [← Finset.prod_filter, Finset.prod_const, ENNReal.inv_pow]
      apply le_of_eq
      congr 1
      rw [← Fintype.card_subtype]
      exact Fintype.card_congr
        { toFun := fun u => ⟨u.1.1, u.2, u.1.2⟩
          invFun := fun v => ⟨⟨v.1, v.2.2⟩, v.2.1⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    have hK := transcript_kraft S Pr _ (hlegal (fun _ => false)) s.2 (S.boundary W)
    have hfin : ∀ c ∈ C, (fun τ : ↥(S.boundary W) → Transcript => ∑ e, (τ e).len) c ≠ ⊤ := by
      intro c hc
      simp only
      rw [ENat.sum_ne_top]
      intro e _
      obtain ⟨x, hx, hxe⟩ := hc e
      rw [hxe]; exact hK.1 x hx e
    have hTC : ∀ᵐ y ∂Pout, T y ∈ C := by
      filter_upwards [hs] with y hy
      exact fun e => ⟨_, hy, rfl⟩
    have hG := gibbs_kraft_bound Pout Ψ T hΨ hT hunif (fun τ => ∑ e, (τ e).len) C hfin hK.2 hTC
      g r B hB1 hB
    -- event inclusion
    have hsub : {y | ((mS A s y, mX A s y), s.2) ∈ Erec} ≤ᵐ[Pout]
        {y | hammingDist (Ψ y) (g (T y)) ≤ r} := by
      filter_upwards [hs] with y hy hyE
      have hex : ∃ y', Pr.Terminates (mX A s y') s.2 ∧ T y' = T y := ⟨y, hy, rfl⟩
      have hc := hex.choose_spec
      have heq : Pr.rootOutput (mX A s hex.choose) s.2 = Pr.rootOutput (mX A s y) s.2 := by
        unfold Protocol.rootOutput
        rw [(hlegal (fun _ => false)).cutReplay W s.2 _ _ hc.1 hy (fun u hu => ?_) (fun e he => ?_) S.root hW]
        · rw [mX_of_pos A s _ (show A u from hu), mX_of_pos A s y (show A u from hu)]
        · exact congrFun hc.2 ⟨e, he⟩
      have hg : g (T y) = fun v => est (Pr.rootOutput (mX A s y) s.2) v.1 := by
        simp only [g, dif_pos hex, heq]
      change hammingDist (Ψ y) (g (T y)) ≤ r
      rw [hg]
      refine le_trans ?_ hyE
      unfold hammingDist
      refine Finset.card_le_card_of_injOn (fun v => v.1) ?_ (fun a _ b _ h => Subtype.ext h)
      intro v hv
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hv ⊢
      refine ⟨v.2.1, ?_⟩
      rw [mS_of_neg A s y v.2.2]
      exact fun h => hv h.symm
    have hEm : MeasurableSet {y | ((mS A s y, mX A s y), s.2) ∈ Erec} :=
      ((measurable_joint A).comp (measurable_const.prodMk measurable_id)) hErec
    have hind : (fun y => Erec.indicator (1 : ((U → Bool) × (U → Inp)) × Pr.Tape → ℝ≥0∞) ((mS A s y, mX A s y), s.2)) =
        {y | ((mS A s y, mX A s y), s.2) ∈ Erec}.indicator (1 : ({u // ¬ A u} → Bool × Inp) → ℝ≥0∞) := by
      funext y; simp only [Set.indicator_apply, Set.mem_setOf_eq, Pi.one_apply]
    rw [hind, lintegral_indicator_one hEm]
    calc ENNReal.ofReal Aval * Pout {y | ((mS A s y, mX A s y), s.2) ∈ Erec}
        ≤ ENNReal.ofReal Aval * Pout {y | hammingDist (Ψ y) (g (T y)) ≤ r} := by
          exact mul_le_mul_right (measure_mono_ae hsub) _
      _ = ENNReal.ofReal (Aval * (Pout {y | hammingDist (Ψ y) (g (T y)) ≤ r}).toReal) := by
          rw [ENNReal.ofReal_mul hpos, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      _ ≤ ∫⁻ y, ((fun τ : ↥(S.boundary W) → Transcript => ∑ e, (τ e).len) (T y) : ℝ≥0∞) ∂Pout + 1 := hG
      _ = ∫⁻ y, Lf (mX A s y, s.2) ∂Pout + 1 := by
          congr 1
          refine lintegral_congr fun y => ?_
          simp only [Lf, T]
          exact cast_sum _ _
  -- integrate
  have hint : ENNReal.ofReal Aval * ENNReal.ofReal γ ≤
      (∫⁻ s, ∫⁻ y, Lf (mX A s y, s.2) ∂Pout ∂Pin) + 1 := by
    calc ENNReal.ofReal Aval * ENNReal.ofReal γ
        ≤ ENNReal.ofReal Aval * ∫⁻ s, ∫⁻ y, Erec.indicator (1 : ((U → Bool) × (U → Inp)) × Pr.Tape → ℝ≥0∞) ((mS A s y, mX A s y), s.2) ∂Pout ∂Pin := by
          gcongr
      _ = ∫⁻ s, ENNReal.ofReal Aval * ∫⁻ y, Erec.indicator (1 : ((U → Bool) × (U → Inp)) × Pr.Tape → ℝ≥0∞) ((mS A s y, mX A s y), s.2) ∂Pout ∂Pin :=
          (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
      _ ≤ ∫⁻ s, (∫⁻ y, Lf (mX A s y, s.2) ∂Pout + 1) ∂Pin := lintegral_mono_ae hper
      _ = (∫⁻ s, ∫⁻ y, Lf (mX A s y, s.2) ∂Pout ∂Pin) + 1 := by
          rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
  have htraffic : ((Fintype.card (U → Bool) : ℝ≥0∞))⁻¹ *
        ∑ σ : U → Bool, Pr.cutTraffic (Measure.pi fun u => κ u (σ u)) W =
      ∫⁻ s, ∫⁻ y, Lf (mX A s y, s.2) ∂Pout ∂Pin := by
    simp_rw [hcut]
    exact hsplit (fun z => Lf (z.1.2, z.2)) (hLmeas.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  rw [htraffic, ENNReal.ofReal_sub _ zero_le_one, ENNReal.ofReal_one, tsub_le_iff_right,
    mul_comm γ, ENNReal.ofReal_mul hpos]
  exact hint
