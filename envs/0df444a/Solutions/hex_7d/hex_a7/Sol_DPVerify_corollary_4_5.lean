-- Prove2me | solution 1 for DPVerify.corollary_4_5
-- status  : ACCEPTED   (prove)
-- author  : @pets
-- created : 2026-12-09T04:31:39.371065+00:00
-- url     : https://prove2.me/submissions/8361aceb-2268-424c-bc0a-31d7bea1d225

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic
import Definitions.hex_92.hex_4a.Def_DPVerify_OneRoundProtocol_IsDP
import Definitions.hex_4d.hex_51.Def_DPVerify_IsDPAlg
import Definitions.hex_02.hex_21.Def_DPVerify_MaxInfoLE
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_26.hex_a9.Def_DPVerify_OneRoundProtocol
import Definitions.hex_ce.hex_6e.Def_DPVerify_AMProtocol
import Definitions.hex_41.hex_66.Def_DPVerify_AMProtocol_IsDP
import Theorems.hex_c3.hex_90.Thm_DPVerify_lemma_4_2
import Theorems.hex_56.hex_44.Thm_DPVerify_lemma_4_3
import Theorems.hex_f5.hex_d8.Thm_DPVerify_lemma_4_4
import Theorems.hex_f3.hex_71.Thm_DPVerify_theorem_4_1

set_option autoImplicit false

/- DP45Message -/
open MeasureTheory DPVerify
open scoped ENNReal BigOperators
namespace DPCorBridge

variable {X : Type} [MeasurableSpace X] {s : ℕ}

noncomputable abbrev messageAlg (P : OneRoundProtocol X s) : RandAlg X P.M s where
  Ω := P.R
  P := P.seedLaw
  run := P.msg
  measurable_run := P.measurable_msg

theorem messageAlg_law (P : OneRoundProtocol X s) (S : Fin s → X) :
    (messageAlg P).law S = P.msgLaw S := rfl

private theorem fixed_message_integrable (P : OneRoundProtocol X s)
    (S : Fin s → X) (m : P.M) (a : P.Ans) (z : Bool) :
    Integrable (fun r => if P.msg S r = m then (if z then P.acc S r a else 1-P.acc S r a) else 0)
      P.seedLaw := by
  have hm : Measurable (P.msg S) := P.measurable_msg.comp (measurable_const.prodMk measurable_id)
  have ht : MeasurableSet ((P.msg S) ⁻¹' ({m} : Set P.M)) :=
    hm (MeasurableSet.of_discrete : MeasurableSet ({m} : Set P.M))
  have ha : Measurable (fun r => P.acc S r a) :=
    (P.measurable_acc a).comp (measurable_const.prodMk measurable_id)
  have hz : Measurable (fun r => if z then P.acc S r a else 1-P.acc S r a) := by
    cases z
    · exact measurable_const.sub ha
    · exact ha
  have h := @Measurable.piecewise P.R ℝ (P.msg S ⁻¹' ({m} : Set P.M))
    (fun r => if z then P.acc S r a else 1-P.acc S r a) (fun _ => 0) _ _
    (fun r => inferInstanceAs (Decidable (P.msg S r = m))) ht hz measurable_const
  apply Integrable.of_mem_Icc (a:=0) (b:=1) h.aemeasurable
  apply ae_of_all
  intro r
  change (if P.msg S r = m then (if z then P.acc S r a else 1-P.acc S r a) else 0)
    ∈ Set.Icc (0:ℝ) 1
  split_ifs
  · exact ⟨P.acc_nonneg S r a,P.acc_le_one S r a⟩
  · exact ⟨by linarith [P.acc_le_one S r a],by linarith [P.acc_nonneg S r a]⟩
  · exact ⟨le_rfl,zero_le_one⟩

private theorem transcript_pair (P : OneRoundProtocol X s) (f : P.M → P.Ans)
    (S : Fin s → X) (m : P.M) :
    P.transcript f S (m,f m,true) + P.transcript f S (m,f m,false) =
      (P.msgLaw S).real {m} := by
  let T : Set P.R := P.msg S ⁻¹' {m}
  have hm : Measurable (P.msg S) := P.measurable_msg.comp (measurable_const.prodMk measurable_id)
  have hT : MeasurableSet T := hm (MeasurableSet.of_discrete : MeasurableSet ({m} : Set P.M))
  unfold OneRoundProtocol.transcript OneRoundProtocol.msgLaw
  simp only [and_true, Bool.true_eq, if_true,Bool.false_eq_true,if_false]
  have hy : Integrable (fun r => if P.msg S r = m then P.acc S r (f m) else 0) P.seedLaw := by
    simpa only [if_true] using fixed_message_integrable P S m (f m) true
  have hn : Integrable (fun r => if P.msg S r = m then 1-P.acc S r (f m) else 0) P.seedLaw := by
    simpa only [Bool.false_eq_true,if_false] using fixed_message_integrable P S m (f m) false
  rw [← integral_add hy hn, Measure.real,
    Measure.map_apply hm (MeasurableSet.of_discrete : MeasurableSet ({m} : Set P.M))]
  have hh : (fun r => (if P.msg S r = m then P.acc S r (f m) else 0) +
      (if P.msg S r = m then 1-P.acc S r (f m) else 0)) =
      T.indicator (fun _ => (1:ℝ)) := by
    funext r
    by_cases h : P.msg S r = m <;> simp [h,T]
  rw [hh,integral_indicator hT, integral_const]
  simp [measureReal_def,T]

private theorem sum_law_atoms (P : OneRoundProtocol X s) (S : Fin s → X) (E : Finset P.M) :
    (P.msgLaw S).real (↑E : Set P.M) = ∑ m ∈ E, (P.msgLaw S).real {m} := by
  have hm : Measurable (P.msg S) := P.measurable_msg.comp (measurable_const.prodMk measurable_id)
  letI : IsProbabilityMeasure (P.msgLaw S) :=
    Measure.isProbabilityMeasure_map (μ:=P.seedLaw) hm.aemeasurable
  have hU : (↑E : Set P.M) = ⋃ i ∈ E, ({i} : Set P.M) := by ext x; simp
  unfold Measure.real
  rw [hU, measure_biUnion_finset (f:=fun i => ({i} : Set P.M)),
    ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
  · intro i _ j _ hij
    exact Set.disjoint_left.mpr fun x hi hj => hij (hi.symm.trans hj)
  · exact fun _ _ => MeasurableSet.of_discrete

theorem message_alg_privacy (P : OneRoundProtocol X s) (a₀ : P.Ans) {ε δ : ℝ} (hd : 0 ≤ δ)
    (hP : P.IsDP ε δ) :
    IsDPAlg (messageAlg P) ε δ := by
  classical
  intro S T hn E hE
  let f : P.M → P.Ans := fun _ => a₀
  let E' := E.toFinset
  let e : P.M×Bool ↪ P.M×P.Ans×Bool :=
    ⟨fun u => (u.1,f u.1,u.2), fun _ _ h =>
      Prod.ext (congrArg (fun p : P.M×P.Ans×Bool => p.1) h)
        (congrArg (fun p : P.M×P.Ans×Bool => p.2.2) h)⟩
  let V := (E' ×ˢ (Finset.univ : Finset Bool)).map e
  have hSum (B : Fin s → X) : ∑ u ∈ V, P.transcript f B u = (P.msgLaw B).real E := by
    rw [show E = (↑E' : Set P.M) from (Set.coe_toFinset E).symm, sum_law_atoms]
    dsimp only [V]
    rw [Finset.sum_map, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro m _
    rw [show (Finset.univ : Finset Bool) = {true,false} by decide]
    change (∑ z ∈ ({true,false} : Finset Bool), P.transcript f B (m,f m,z)) = _
    simpa using transcript_pair P f B m
  have h := hP f S T hn V
  rw [hSum S,hSum T] at h
  rw [messageAlg_law,messageAlg_law]
  have hprob (B : Fin s → X) : IsProbabilityMeasure (P.msgLaw B) := by
    have hm : Measurable (P.msg B) := P.measurable_msg.comp (measurable_const.prodMk measurable_id)
    exact Measure.isProbabilityMeasure_map (μ:=P.seedLaw) hm.aemeasurable
  letI := hprob S
  letI := hprob T
  have hR : ENNReal.ofReal (Real.exp ε) * P.msgLaw T E + ENNReal.ofReal δ ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _),
      ENNReal.ofReal_ne_top⟩
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) hR).1
  simpa only [Measure.real, ENNReal.toReal_add
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top (P.msgLaw T) E))
    ENNReal.ofReal_ne_top, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _),
    ENNReal.toReal_ofReal hd] using h

theorem message_alg_increase (P : OneRoundProtocol X s) {ε ε' δ : ℝ}
    (h : IsDPAlg (messageAlg P) ε δ) (he : ε ≤ ε') :
    IsDPAlg (messageAlg P) ε' δ := by
  intro S T hn E hE
  refine (h S T hn E hE).trans ?_
  gcongr

theorem maxInfo_increase {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {s : ℕ} (A : RandAlg X Y s) (D : ProbabilityMeasure X)
    {β β' k k' : ℝ} (h : MaxInfoLE A D β k) (hb : β ≤ β') (hk : k ≤ k') :
    MaxInfoLE A D β' k' := by
  intro O hO
  refine (h O hO).trans (add_le_add ?_ (ENNReal.ofReal_le_ofReal hb))
  gcongr

end DPCorBridge

/- DPCorollaryNumbers -/
namespace DPBridge

noncomputable def paperK : ℝ := 1/1000000
noncomputable def paperBeta : ℝ := paperK^3
noncomputable def paperHat : ℝ := Real.sqrt (paperBeta / (1 - (2:ℝ)^(-paperK)))

theorem paperK_pos : 0 < paperK := by norm_num [paperK]
theorem paperBeta_pos : 0 < paperBeta := pow_pos paperK_pos _
theorem paperBeta_lt_one : paperBeta < 1 := by norm_num [paperBeta,paperK]

theorem paperHat_bounds : 0 < paperHat ∧ paperHat ≤ 2*paperK := by
  let k := paperK
  have hk : 0 < k := paperK_pos
  have hk1 : k ≤ 1 := by norm_num [k,paperK]
  have hlog : (1:ℝ)/2 ≤ Real.log 2 := by
    have hex := Real.exp_bound_div_one_sub_of_interval (x:=(1:ℝ)/2)
      (by norm_num) (by norm_num)
    norm_num at hex
    have h := Real.log_le_log (Real.exp_pos _) hex
    rwa [Real.log_exp] at h
  have hExp : 1 + k/2 ≤ Real.exp (k*Real.log 2) := by
    have hh := Real.log_le_sub_one_of_pos (Real.exp_pos (k*Real.log 2))
    rw [Real.log_exp] at hh
    nlinarith only [hh,mul_le_mul_of_nonneg_left hlog hk.le]
  have hbase : (2:ℝ)^(-k) ≤ (1+k/2)⁻¹ := by
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2), show Real.log 2 * -k = -(k*Real.log 2) by ring, Real.exp_neg]
    exact inv_anti₀ (by positivity) hExp
  have hden : k/3 ≤ 1-(2:ℝ)^(-k) := by
    have hd : 0 < 1+k/2 := by positivity
    have h' : (1+k/2)⁻¹ ≤ 1-k/3 := by
      rw [← one_div]
      apply (div_le_iff₀ hd).2
      nlinarith only [mul_nonneg hk.le (sub_nonneg.mpr hk1)]
    linarith only [hbase,h']
  have hp : 0 < 1-(2:ℝ)^(-k) := lt_of_lt_of_le (by positivity) hden
  change 0 < Real.sqrt (k^3/(1-(2:ℝ)^(-k))) ∧ Real.sqrt (k^3/(1-(2:ℝ)^(-k))) ≤ 2*k
  refine ⟨Real.sqrt_pos.mpr (div_pos (pow_pos hk _) hp),?_⟩
  have hh : k^3/(1-(2:ℝ)^(-k)) ≤ (2*k)^2 := by
    apply (div_le_iff₀ hp).2
    have H := mul_le_mul_of_nonneg_left hden (sq_nonneg (2*k))
    nlinarith only [H, pow_nonneg hk.le 3]
  rw [← Real.sqrt_sq (by positivity : 0 ≤ 2*k)] at ⊢
  exact Real.sqrt_le_sqrt hh

theorem paper_replication_small :
    4*(paperHat+2*(2*paperK)+paperHat) ≤ 1 / 10^4 := by
  have hh := paperHat_bounds.2
  norm_num [paperK] at hh ⊢
  linarith

noncomputable def paperRho (ρ₀ K : ℝ) : ℝ :=
  min (min (ρ₀/2) paperK) (paperK/K)

theorem paperRho_bounds {ρ₀ K : ℝ} (hρ₀ : 0 < ρ₀) (hK : 0 < K) :
    0 < paperRho ρ₀ K ∧ paperRho ρ₀ K < ρ₀ ∧ paperRho ρ₀ K ≤ paperK ∧ K*paperRho ρ₀ K ≤ paperK := by
  unfold paperRho
  have hk := paperK_pos
  refine ⟨lt_min (lt_min (by positivity) hk) (div_pos hk hK),?_,?_,?_⟩
  · exact lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (by linarith)
  · exact (min_le_left _ _).trans (min_le_right _ _)
  · exact (by rw [mul_comm]; apply (le_div_iff₀ hK).1; exact min_le_right _ _)

noncomputable def paperC1 (r : ℝ) : ℝ := r / Real.sqrt (8 * Real.log (1/r))

theorem paperC1_pos {r : ℝ} (hr : 0 < r) (hr1 : r < 1) : 0 < paperC1 r := by
  have hL : 0 < Real.log (1/r) := Real.log_pos ((lt_div_iff₀ hr).2 (by linarith))
  unfold paperC1
  positivity

theorem paper_privacy_scale {r n : ℝ} (hr : 0 < r) (hr1 : r < 1) (hn : 0 < n) :
    r / Real.sqrt (8*n*Real.log (1/r)) = paperC1 r / Real.sqrt n ∧
    paperC1 r * r^6 / n ^ ((5:ℝ)/2) =
      (r / Real.sqrt (8*n*Real.log (1/r))) * r^6 / n^2 := by
  have hL : 0 < Real.log (1/r) := Real.log_pos ((lt_div_iff₀ hr).2 (by linarith))
  have hε : r / Real.sqrt (8*n*Real.log (1/r)) = paperC1 r / Real.sqrt n := by
    rw [show 8*n*Real.log (1/r) = (8*Real.log (1/r))*n by ring,
      Real.sqrt_mul (by positivity), paperC1, div_div]
  refine ⟨hε,?_⟩
  have hPow : n ^ ((5:ℝ)/2) = Real.sqrt n*n^2 := by
    rw [show (5:ℝ)/2 = (1:ℝ)/2 + 2 by norm_num,Real.rpow_add hn,Real.sqrt_eq_rpow]
    norm_num
  rw [hε,hPow]
  ring

end DPBridge

/- DPCorollaryExact -/
open MeasureTheory DPVerify DPBridge DPCorBridge
open scoped ENNReal BigOperators

private theorem corollary_prob_nonempty {T : Type} [MeasurableSpace T]
    (μ : Measure T) [IsProbabilityMeasure μ] : Nonempty T := by
  by_contra! h
  letI : IsEmpty T := h
  have he : (Set.univ : Set T) = ∅ := by ext x; exact isEmptyElim x
  have h := measure_univ (μ:=μ)
  rw [he,measure_empty] at h
  exact zero_ne_one h

private theorem corollary_msg_nonempty {X : Type} [MeasurableSpace X] {s : ℕ}
    (P : OneRoundProtocol X s) (D : ProbabilityMeasure X) : Nonempty P.M := by
  let x := Classical.choice (corollary_prob_nonempty (D:Measure X))
  let r := Classical.choice (corollary_prob_nonempty P.seedLaw)
  exact ⟨P.msg (fun _ => x) r⟩

private abbrev corollarySilent {X : Type} [MeasurableSpace X] {s : ℕ}
    (P : OneRoundProtocol X s) : AMProtocol X s where
  nbits := 0
  B := P.Ans
  acc _ _ _ := 0
  acc_nonneg _ _ _ := le_rfl
  acc_le_one _ _ _ := zero_le_one
  measurable_acc _ _ := measurable_const

private theorem corollarySilent_private {X : Type} [MeasurableSpace X] {s : ℕ}
    (P : OneRoundProtocol X s) {ε δ : ℝ} (he : 0 ≤ ε) (hd : 0 ≤ δ) :
    (corollarySilent P).IsDP ε δ := by
  intro g S T _ E
  have req (z) : (corollarySilent P).transcript g S z = (corollarySilent P).transcript g T z := rfl
  simp_rw [req]
  have hN : 0 ≤ ∑ t ∈ E, (corollarySilent P).transcript g T t := by
    exact Finset.sum_nonneg fun t _ => by
      unfold AMProtocol.transcript
      dsimp only [corollarySilent]
      split_ifs <;> norm_num
  have h := mul_le_mul_of_nonneg_right (Real.one_le_exp_iff.mpr he) hN
  linarith

theorem solution :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∃ K : ℕ,
      ∀ (X : Type) [MeasurableSpace X] (s : ℕ), 0 < s →
      ∀ (P : OneRoundProtocol X s) (ε δ : ℝ),
        0 ≤ ε → ε ≤ c₁ / Real.sqrt s → 0 ≤ δ → δ ≤ c₂ / (s : ℝ) ^ ((5 : ℝ) / 2) →
        P.IsDP ε δ →
      ∀ Yes No : Set (ProbabilityMeasure X),
        (∀ D ∈ Yes, ∃ f : P.M → P.Ans, 0.999 ≤ P.accept f D) →
        (∀ D ∈ No, ∀ f : P.M → P.Ans, P.accept f D ≤ 0.001) →
        ∃ Q : AMProtocol X s, Q.IsDP (4 * ε) (120 * Real.pi * δ) ∧ Q.comm ≤ K * P.comm ∧
          (∀ D ∈ Yes, ∃ g : (Fin Q.nbits → Bool) → Q.B, 0.733 ≤ Q.accept g D) ∧
          (∀ D ∈ No, ∀ g : (Fin Q.nbits → Bool) → Q.B, Q.accept g D ≤ 0.0943) := by
  classical
  obtain ⟨ρ₀,hρ₀,hρ₁,K,hK,h42⟩ := DPVerify.lemma_4_2
  obtain ⟨L,h41⟩ := DPVerify.theorem_4_1
  let ρ := paperRho ρ₀ K
  have ⟨hρ,hρ2,hρk,hKρ⟩ := paperRho_bounds hρ₀ hK
  have hρ3 : ρ < 1 := hρ2.trans hρ₁
  let c₁ := paperC1 ρ
  let c₂ := c₁*ρ^6
  have h₁ : 0 < c₁ := paperC1_pos hρ hρ3
  have h₂ : 0 < c₂ := mul_pos h₁ (pow_pos hρ _)
  let L' := max L 1
  refine ⟨c₁,c₂,h₁,h₂,L',?_⟩
  intro X _ s hs P ε δ hε hε1 hδ hδ1 hP Yes No hYes hNo
  have hsilent : (corollarySilent P).comm ≤ L' * P.comm := by
    unfold AMProtocol.comm OneRoundProtocol.comm corollarySilent
    simp only [zero_add]
    have hn : 1 ≤ L' := le_max_right _ _
    have h := Nat.mul_le_mul_right (Nat.clog 2 (Fintype.card P.M) + Nat.clog 2 (Fintype.card P.Ans)) hn
    omega
  by_cases hm : Nonempty P.M
  · let m₀ := Classical.choice hm
    by_cases ha : Nonempty P.Ans
    · let a₀ := Classical.choice ha
      obtain ⟨Q,hQ,hQcomm,hQacc⟩ := h41 X s P ε δ hε hδ hP
      have hs' : (0:ℝ) < s := by exact_mod_cast hs
      have ⟨hεScale,hδScale⟩ := paper_privacy_scale hρ hρ3 hs'
      have hδBound : δ ≤ ρ / Real.sqrt (8 * s * Real.log (1 / ρ)) * ρ ^ 6 / (s : ℝ) ^ 2 :=
        hδ1.trans_eq hδScale
      have hA := message_alg_increase P (message_alg_privacy P a₀ hδ hP) (hε1.trans_eq hεScale.symm)
      have hMatch (D : ProbabilityMeasure X) :
          ∃ A : RandAlg X P.M s, (∀ S, A.law S = P.msgLaw S) ∧
            IsReplicableAt A D (4*(paperHat+2*(2*paperK)+paperHat)) := by
        have hI := h42 X P.M s hs ρ hρ hρ2 δ hδ hδBound (messageAlg P) hA D
        have hI' := maxInfo_increase (messageAlg P) D hI (pow_le_pow_left₀ hρ.le hρk 3) hKρ
        have hG := DPVerify.lemma_4_3 X P.M s paperK paperBeta paperK_pos paperBeta_pos paperBeta_lt_one
          (messageAlg P) D hI'
        have ⟨hh0,hh1⟩ := paperHat_bounds
        have hh : paperHat < 1 := lt_of_le_of_lt hh1 (by norm_num [paperK])
        have he0 : 0 < 2*paperK := by norm_num [paperK]
        have he1 : 2*paperK < 1 := by norm_num [paperK]
        obtain ⟨A,hAL,hRep⟩ := DPVerify.lemma_4_4 X P.M s paperHat (2*paperK) paperHat
          hh0 hh he0 he1 hh0 hh (messageAlg P) D hG
        exact ⟨A,fun S => (hAL S).trans (messageAlg_law P S),hRep⟩
      refine ⟨Q,hQ,hQcomm.trans (Nat.mul_le_mul_right _ (le_max_left _ _)),?_,?_⟩
      · intro D hD
        exact (hQacc _ paper_replication_small D (hMatch D)).1 (hYes D hD)
      · intro D hD
        exact (hQacc _ paper_replication_small D (hMatch D)).2 (hNo D hD)
    · refine ⟨corollarySilent P, corollarySilent_private P (by positivity) (by positivity), hsilent,?_,?_⟩
      · intro D hD
        obtain ⟨f,_⟩ := hYes D hD
        exact (ha ⟨f m₀⟩).elim
      · intro D hD g
        exact (ha ⟨g (fun i => Fin.elim0 i)⟩).elim
  · refine ⟨corollarySilent P, corollarySilent_private P (by positivity) (by positivity), hsilent,?_,?_⟩
    · intro D _
      exact (hm (corollary_msg_nonempty P D)).elim
    · intro D _
      exact (hm (corollary_msg_nonempty P D)).elim

#print axioms solution
