-- Prove2me | solution 1 for RecoveryStorage3SUM.Variant.prep_failure_prob
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T10:18:42.015623+00:00
-- url     : https://prove2.me/submissions/55cedc1d-ced4-4ee2-83ae-892c05409f0b

import Mathlib
import Definitions.hex_4b.hex_c9.Def_RecoveryStorage3SUM_VSpec
import Theorems.hex_83.hex_98.Thm_RecoveryStorage3SUM_Variant_sampleR_law
import Theorems.hex_fd.hex_f8.Thm_RecoveryStorage3SUM_Variant_attemptS_law
import Theorems.hex_d1.hex_94.Thm_RecoveryStorage3SUM_Variant_retry_law
import Theorems.hex_20.hex_44.Thm_RecoveryStorage3SUM_Variant_blocks_bridge
import Theorems.hex_39.hex_46.Thm_RecoveryStorage3SUM_Variant_asymp
import Theorems.hex_be.hex_a9.Thm_RecoveryStorage3SUM_Param_lemma_4_1
import Theorems.hex_04.hex_a0.Thm_RecoveryStorage3SUM_Param_lemma_4_3
import Theorems.hex_7c.hex_d3.Thm_RecoveryStorage3SUM_Param_pass_rate
import Theorems.hex_b7.hex_eb.Thm_RecoveryStorage3SUM_Param_corollary_4_11
import Theorems.hex_11.hex_f9.Thm_RecoveryStorage3SUM_Adaptive_claim_4_9
import Theorems.hex_fa.hex_eb.Thm_RecoveryStorage3SUM_FN_fn_query_prob
import Theorems.hex_03.hex_cf.Thm_RecoveryStorage3SUM_Sampler_uniformVec_prob

set_option autoImplicit false

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.Param RecoveryStorage3SUM.FN
  RecoveryStorage3SUM.Sampler RecoveryStorage3SUM.Variant MeasureTheory

namespace RS3_F6

lemma prob_map {α β : Type} (f : α → β) (s : Sampler α) (E : β → Prop) :
    (s.map f).prob E = s.prob (fun a => E (f a)) := by
  unfold Sampler.map; rw [Sampler.prob_bind]; rfl

lemma prob_congr {α : Type} (s : Sampler α) {E F : α → Prop} (h : ∀ a, E a ↔ F a) :
    s.prob E = s.prob F := by
  have : E = F := funext fun a => propext (h a)
  rw [this]

lemma unifAvg_mono_on {α : Type*} (S : Finset α) {f g : α → ℝ} (h : ∀ x ∈ S, f x ≤ g x) :
    unifAvg S f ≤ unifAvg S g := by
  unfold unifAvg
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum h) (Nat.cast_nonneg _)

lemma unifAvg_add {α : Type*} (S : Finset α) (f g : α → ℝ) :
    unifAvg S (fun x => f x + g x) = unifAvg S f + unifAvg S g := by
  unfold unifAvg; rw [Finset.sum_add_distrib, add_div]

lemma unifAvg_const {α : Type*} (S : Finset α) (hS : S.Nonempty) (r : ℝ) :
    unifAvg S (fun _ => r) = r := by
  unfold unifAvg
  rw [Finset.sum_const, nsmul_eq_mul]
  have : (S.card : ℝ) ≠ 0 := by exact_mod_cast hS.card_pos.ne'
  field_simp

lemma unifAvg_ind {α : Type*} (S : Finset α) (E : α → Prop) [DecidablePred E] :
    unifAvg S (fun x => if E x then 1 else 0) = unifProb S E := by
  classical
  unfold unifAvg unifProb
  rw [Finset.sum_boole]
  congr

lemma coinLaw_isProb : IsProbabilityMeasure coinLaw := by unfold coinLaw; infer_instance

lemma tableQuery_correct (N : ℕ) (f : ℕ → ℕ) : CorrectInverter N f (tableQuery N f) := by
  intro y hy
  unfold tableQuery
  cases h : ((List.range N).filter fun x => f x = y).head? with
  | none =>
    simp only [List.head?_eq_none_iff, List.filter_eq_nil_iff, List.mem_range,
      decide_eq_true_eq] at h
    exact fun x hx => h x hx
  | some x =>
    have hm := List.mem_of_mem_head? h
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hm
    exact hm

/-- The randomized inverter family used for the assembly. -/
noncomputable def bld (T D Rp : ℕ) {ι : Type} (code : ι → ℕ) (x : ι) (N : ℕ) (f : ℕ → ℕ)
    (ω : Coins) : ℕ → Option ℕ :=
  if 2 * Rp ≤ N then
    fnQuery N T D f (fun t => if t < numCoins (params N T D f) then
      draw (ω (Nat.pair (code x) t)) (params N T D f).P else 0)
  else tableQuery N f

lemma blocks_single (nc P : ℕ) (E : (Unit → ℕ → ℕ) → Prop) :
    (blocksS (fun _ : Unit => nc) (fun _ => P) [()]).prob E =
      (Sampler.uniformVec nc P).prob
        (fun v => E (fun _ t => if h : t < nc then v ⟨t, h⟩ else 0)) := by
  show ((Sampler.uniformVec nc P).bind fun v =>
      (Sampler.ret (fun _ _ => 0) : Sampler (Unit → ℕ → ℕ)).map fun dr =>
        Function.update dr () fun t => if h : t < nc then v ⟨t, h⟩ else 0).prob E = _
  rw [Sampler.prob_bind]
  unfold Sampler.prob
  congr 1

lemma inverterLaw (T D Rp : ℕ) (hRp : 2 ≤ Rp) (hD : 1 ≤ D) {ι : Type} (code : ι → ℕ) :
    InverterLaw coinLaw (bld T D Rp code) ((2 * (Rp : ℝ) + 2) ^ (-((D : ℝ) - 1))) := by
  have := coinLaw_isProb
  intro x N f hf
  by_cases hN : 2 * Rp ≤ N
  swap
  · have : {ω | ¬ CorrectInverter N f (bld T D Rp code x N f ω)} = ∅ := by
      ext ω; simp only [bld, if_neg hN, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
        not_not]
      exact tableQuery_correct N f
    rw [this]; simp
  have hbb := blocks_bridge (ι := Unit) (fun _ => numCoins (params N T D f))
    (fun _ => (params N T D f).P) (fun _ => code x) (fun a b _ => rfl) [()]
    (List.nodup_singleton _) (fun dr => ¬ CorrectInverter N f (fnQuery N T D f (dr ())))
  have hset : {ω | ¬ CorrectInverter N f (bld T D Rp code x N f ω)} =
      {ω : Coins | (fun dr : Unit → ℕ → ℕ => ¬ CorrectInverter N f (fnQuery N T D f (dr ())))
        fun x' t => if x' ∈ [()] ∧ t < (fun _ => numCoins (params N T D f)) x' then
          draw (ω (Nat.pair ((fun _ => code x) x') t)) ((fun _ => (params N T D f).P) x')
          else 0} := by
    ext ω; simp only [bld, if_pos hN, Set.mem_ofPred_eq, List.mem_singleton, true_and]
  rw [hset, ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity), ← hbb,
    blocks_single, uniformVec_prob _ _ (Nat.Prime.pos (Nat.find_spec
      (Nat.exists_infinite_primes N)).2 : 0 < (params N T D f).P)]
  have hN1 : 1 ≤ N := by omega
  have hq := fn_query_prob N T D f ((D : ℝ) - 1) hN1 hf (by linarith)
  have hev : ∀ v : Fin (numCoins (params N T D f)) → ℕ,
      (¬ CorrectInverter N f (fnQuery N T D f
        (fun t => if h : t < numCoins (params N T D f) then v ⟨t, h⟩ else 0))) ↔
      ∃ y < N, ¬ InvertsAt N f y (fnQuery N T D f
        (fun i => if h : i < numCoins (params N T D f) then v ⟨i, h⟩ else 0) y) := by
    intro v; simp only [CorrectInverter, not_forall, exists_prop]
  unfold unifProb at hq ⊢
  refine le_trans (le_of_eq ?_) (hq.trans ?_)
  · congr 3; ext v; simp only [Finset.mem_filter, hev]
  have hD0 : 0 ≤ (D : ℝ) - 1 := by
    have : (1 : ℝ) ≤ D := by exact_mod_cast hD
    linarith
  · apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by linarith)
    have : (2 * Rp : ℝ) ≤ N := by exact_mod_cast hN
    linarith

lemma fnOrder_nodup (J K L : ℕ) : (fnOrder J K L).Nodup := by
  unfold fnOrder
  rw [List.nodup_flatMap]
  refine ⟨fun j _ => ?_, ?_⟩
  · rw [List.nodup_flatMap]
    refine ⟨fun k _ => (List.nodup_finRange L).map (fun a b h => by simpa using h), ?_⟩
    refine (List.nodup_finRange K).pairwise_of_forall_ne (fun k _ k' _ hk => ?_)
    simp only [Function.onFun]
    rw [List.disjoint_left]
    simp only [List.mem_map, List.mem_finRange, true_and]
    rintro _ ⟨i, rfl⟩ ⟨i', h⟩
    simp only [Prod.mk.injEq] at h
    exact hk h.2.1.symm
  · refine (List.nodup_finRange J).pairwise_of_forall_ne (fun j _ j' _ hj => ?_)
    simp only [Function.onFun]
    rw [List.disjoint_left]
    simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
    rintro _ ⟨k, i, rfl⟩ ⟨k', i', h⟩
    simp only [Prod.mk.injEq] at h
    exact hj h.1.symm

/-- The coin-block code of the structure `(j, k, i)`. -/
def codeF (J K L : ℕ) (x : Fin J × Fin K × Fin L) : ℕ := Nat.pair x.1 (Nat.pair x.2.1 x.2.2)

lemma codeF_inj (J K L : ℕ) : Function.Injective (codeF J K L) := by
  rintro ⟨j, k, i⟩ ⟨j', k', i'⟩ h
  simp only [codeF, Nat.pair_eq_pair, Fin.val_inj] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  rfl

lemma good_of_ev (cfg : Cfg) (H κ : ℕ) (as bs : List ℤ) {J K L : ℕ} (Rl : List ℤ)
    (runs : Fin J → ℕ × (Fin K → as.toFinset → Fin L)) (dr : Fin J × Fin K × Fin L → ℕ → ℕ)
    (hp : ∀ j, 0 < (runs j).1)
    (hev : ∀ c : ℤ, PolyBounded H κ as.length c → ∃ j, CleanFor bs.toFinset Rl.toFinset (runs j).1 c ∧
      recoverOutput bs.toFinset Rl.toFinset (toRun (runs j))
          (invOf cfg as.length bs.toFinset Rl.toFinset runs dr j) L (residue (runs j).1 c) =
        unmarkedClass as.toFinset bs.toFinset Rl.toFinset (runs j).1 (residue (runs j).1 c)) :
    GoodSt cfg H κ as bs (Stored.ok Rl runs dr) := by
  intro A' hA' B' hB' c hc
  obtain ⟨j0, hcl, hrec⟩ := hev c hc
  have h49 := fun j => claim_4_9 (A := as.toFinset) bs.toFinset Rl.toFinset A' B' hA' hB'
    (toRun (runs j)) (invOf cfg as.length bs.toFinset Rl.toFinset runs dr j) L (hp j) c
  simp only [targetAns, decide_eq_true_eq]
  have hcnt : 0 < countIn A' B' c ↔ ∃ a ∈ A', ∃ b ∈ B', a + b = c := by
    unfold countIn
    rw [Finset.card_pos]
    constructor
    · rintro ⟨⟨a, b⟩, hx⟩
      simp only [Finset.mem_filter, Finset.mem_product] at hx
      exact ⟨a, hx.1.1, b, hx.1.2, hx.2⟩
    · rintro ⟨a, ha, b, hb, hab⟩
      exact ⟨(a, b), by simp [ha, hb, hab]⟩
  rw [← hcnt]
  constructor
  · intro h
    have h1 := h j0
    have h2 := (h49 j0).2 hcl hrec
    simp only [toRun] at h1 h2
    rw [h2] at h1
    exact_mod_cast h1
  · intro h j
    have h1 := (h49 j).1
    simp only [toRun] at h1
    have : (0 : ℤ) < countIn A' B' c := by exact_mod_cast h
    exact lt_of_lt_of_le this h1

/-- The conditional failure probability given `R` and the runs. -/
noncomputable def gfun (cfg : Cfg) (H κ : ℕ) (as bs Rl : List ℤ)
    (runs : Fin (cfg.J as.length) → ℕ × (Fin (cfg.K as.length) → as.toFinset → Fin (cfg.L as.length))) :
    ℝ :=
  (blocksS (fun x => numCoins (fnPr cfg as.length bs.toFinset Rl.toFinset runs x))
      (fun x => (fnPr cfg as.length bs.toFinset Rl.toFinset runs x).P)
      (fnOrder _ _ _)).prob fun dr => ¬ GoodSt cfg H κ as bs (Stored.ok Rl runs dr)

lemma ptwise (cfg : Cfg) (H κ : ℕ) (as bs Rl : List ℤ)
    (runs : Fin (cfg.J as.length) → ℕ × (Fin (cfg.K as.length) → as.toFinset → Fin (cfg.L as.length)))
    (hruns : ∀ j, cfg.Rp as.length ≤ (runs j).1) (hp : ∀ j, 0 < (runs j).1) :
    gfun cfg H κ as bs Rl runs ≤ coinLaw.real {ω | ¬ ∀ c : ℤ, PolyBounded H κ as.length c →
      ∃ j, CleanFor bs.toFinset Rl.toFinset (runs j).1 c ∧
        recoverOutput bs.toFinset Rl.toFinset (toRun (runs j))
          (runInverters bs.toFinset Rl.toFinset
            (fun kl => bld (cfg.T as.length) cfg.D (cfg.Rp as.length) (codeF _ _ _) (j, kl))
            (toRun (runs j)) ω)
          (cfg.L as.length) (residue (runs j).1 c) =
        unmarkedClass as.toFinset bs.toFinset Rl.toFinset (runs j).1 (residue (runs j).1 c)} := by
  have := coinLaw_isProb
  unfold gfun
  rw [blocks_bridge _ _ (codeF _ _ _) (codeF_inj _ _ _) _ (fnOrder_nodup _ _ _), measureReal_def]
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono
  intro ω hω hev
  apply hω
  apply good_of_ev cfg H κ as bs Rl runs _ hp
  intro c hc
  obtain ⟨j, hcl, hrec⟩ := hev c hc
  refine ⟨j, hcl, ?_⟩
  rw [← hrec]
  congr 1
  funext k i
  have hmem : (j, k, i) ∈ fnOrder (cfg.J as.length) (cfg.K as.length) (cfg.L as.length) := by
    simp [fnOrder]
  have h2 : 2 * cfg.Rp as.length ≤ 2 * (toRun (runs j)).p := by
    have := hruns j; simp only [toRun]; omega
  simp only [invOf, runInverters, bld, if_pos h2, hmem, true_and]
  rfl

/-- The `J` capped rejection loops for the sample `Rl`. -/
noncomputable def seqS (cfg : Cfg) (as bs Rl : List ℤ) :=
  seqOpt (cfg.J as.length)
    (retry (attemptS as (cfg.Rp as.length) (cfg.K as.length) (cfg.L as.length) (cfg.L_pos as.length))
      (LoadCheckP bs.toFinset Rl.toFinset (theta as.length)) (cfg.NA as.length))

/-- The error terms given `R`, other than the heavy-covering failure. -/
noncomputable def errX (cfg : Cfg) (H κ : ℕ) (C11 : ℝ) (n r : ℕ) : ℝ :=
  (cfg.J n : ℝ) * (1 / 2 : ℝ) ^ cfg.NA n +
    ((2 * H * ((n : ℝ) + 2) ^ κ + 1) *
      (2 * (C11 * (r : ℝ) * (n : ℝ) * Real.log ((n : ℝ) + 2) / (cfg.Rp n : ℝ) +
        C11 * (n : ℝ) ^ 2 * Real.log ((n : ℝ) + 2) / ((cfg.Rp n : ℝ) * (cfg.tau n : ℝ)) +
        2 * (cfg.tau n : ℝ) * ((2 * cfg.tau n : ℝ) / (cfg.L n : ℝ)) ^ cfg.K n)) ^ cfg.J n +
    (cfg.J n : ℝ) * (cfg.K n : ℝ) * (cfg.L n : ℝ) *
      (2 * (cfg.Rp n : ℝ) + 2) ^ (-((cfg.D : ℝ) - 1)))

lemma errX_nonneg (cfg : Cfg) (H κ : ℕ) (C11 : ℝ) (hC : 0 < C11) (n r : ℕ) (hRp : 1 ≤ cfg.Rp n) :
    0 ≤ errX cfg H κ C11 n r := by
  unfold errX
  have h1 : (0 : ℝ) < cfg.Rp n := by exact_mod_cast hRp
  have h2 : (0 : ℝ) < cfg.tau n := by exact_mod_cast cfg.tau_pos n
  have h3 : (0 : ℝ) < cfg.L n := by exact_mod_cast cfg.L_pos n
  have h4 : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg (by linarith [n.cast_nonneg (α := ℝ)])
  positivity

open Classical in
/-- The bound for a fixed sample `R`. -/
noncomputable def hfun (cfg : Cfg) (H κ : ℕ) (as bs : List ℤ) (C11 : ℝ) (R : Finset ℤ) : ℝ :=
  if HeavyCoveredP as.toFinset bs.toFinset R (cfg.tau as.length) ∧ R ⊆ as.toFinset then
    errX cfg H κ C11 as.length R.card
  else 1

open Classical in
lemma perR (cfg : Cfg) (H κ : ℕ) (as bs Rl : List ℤ) (has : as.Nodup) (hbs : bs.Nodup)
    (hlen : bs.length = as.length)
    (hA : ∀ a ∈ as, PolyBounded H κ as.length a) (hB : ∀ b ∈ bs, PolyBounded H κ as.length b)
    (hD : 1 ≤ cfg.D) (C3 C11 : ℝ)
    (h43 : ∀ (A B R : Finset ℤ) (τ L Rp : ℕ), B.card = A.card →
      (∀ a ∈ A, PolyBounded H κ A.card a) → (∀ b ∈ B, PolyBounded H κ A.card b) →
      HeavyCoveredP A B R τ → 1 ≤ L → 2 ≤ Rp → (Rp : ℝ) ≤ ((A.card : ℝ) + 2) ^ 5 →
      unifAvg (primeSpaceP Rp ×ˢ balancedSpace A L) (fun x => (squaredLoad B R x.1 x.2 : ℝ)) ≤
        (A.card : ℝ) ^ 2 + τ * (A.card : ℝ) ^ 2 / L + C3 * (A.card : ℝ) ^ 3 * Real.log ((A.card : ℝ) + 2) / Rp +
          C3 * (A.card : ℝ) ^ 4 * Real.log ((A.card : ℝ) + 2) / (L * Rp))
    (h411 : ∀ (A B R : Finset ℤ) (τ Rp θ J K L : ℕ), B.card = A.card →
      (∀ a ∈ A, PolyBounded H κ A.card a) → (∀ b ∈ B, PolyBounded H κ A.card b) →
      R ⊆ A → HeavyCoveredP A B R τ → 1 ≤ τ → 4 * τ ≤ L → 2 ≤ Rp → (Rp : ℝ) ≤ ((A.card : ℝ) + 2) ^ 5 →
      B.card * ((A.card + L - 1) / L) ≤ 2 * Rp →
      ((attemptSpaceP A Rp K L).card : ℝ) ≤ 2 * ((passingAttemptsP A B R Rp θ K L).card : ℝ) →
      ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (build : Fin J × (Fin K × Fin L) → ℕ → (ℕ → ℕ) → Ω → ℕ → Option ℕ)
        (η : ℝ), 0 ≤ η → InverterLaw μ build η →
        unifAvg (acceptedRunsP A B R Rp θ J K L)
            (fun runs => μ.real {ω | ¬ ∀ c : ℤ, PolyBounded H κ A.card c →
              ∃ j, CleanFor B R (runs j).1 c ∧
                recoverOutput B R (toRun (runs j))
                    (runInverters B R (fun kl => build (j, kl)) (toRun (runs j)) ω)
                    L (residue (runs j).1 c) =
                  unmarkedClass A B R (runs j).1 (residue (runs j).1 c)}) ≤
          (2 * H * ((A.card : ℝ) + 2) ^ κ + 1) *
              (2 * (C11 * R.card * A.card * Real.log ((A.card : ℝ) + 2) / Rp +
                C11 * (A.card : ℝ) ^ 2 * Real.log ((A.card : ℝ) + 2) / (Rp * τ) +
                2 * τ * ((2 * τ : ℝ) / L) ^ K)) ^ J +
            J * K * L * η)
    (htau : 1 ≤ cfg.tau as.length) (hL1 : 1 ≤ cfg.L as.length)
    (h4 : 4 * cfg.tau as.length ≤ cfg.L as.length) (hRp2 : 2 ≤ cfg.Rp as.length)
    (hRp5 : (cfg.Rp as.length : ℝ) ≤ ((as.length : ℝ) + 2) ^ 5) (hθ : 0 < theta as.length)
    (hblk : as.length * ((as.length + cfg.L as.length - 1) / cfg.L as.length) ≤ 2 * cfg.Rp as.length)
    (h43b : (as.length : ℝ) ^ 2 + (cfg.tau as.length : ℝ) * (as.length : ℝ) ^ 2 / (cfg.L as.length : ℝ) +
          C3 * (as.length : ℝ) ^ 3 * Real.log ((as.length : ℝ) + 2) / (cfg.Rp as.length : ℝ) +
          C3 * (as.length : ℝ) ^ 4 * Real.log ((as.length : ℝ) + 2) /
            ((cfg.L as.length : ℝ) * (cfg.Rp as.length : ℝ)) ≤ 2 * (as.length : ℝ) ^ 2)
    (hKθ : 2 * (cfg.K as.length : ℝ) * (2 * (as.length : ℝ) ^ 2) ≤ (theta as.length : ℝ)) :
    (seqS cfg as bs Rl).expect (fun o => o.elim 1 (gfun cfg H κ as bs Rl)) ≤
      hfun cfg H κ as bs C11 Rl.toFinset := by
  unfold hfun
  split_ifs with hcond
  swap
  · apply Sampler.expect_le_of_le
    intro o
    cases o with
    | none => exact le_rfl
    | some runs => exact Sampler.prob_le_one _ _
  obtain ⟨hHC, hRA⟩ := hcond
  have hAc : as.toFinset.card = as.length := List.toFinset_card_of_nodup has
  have hBA : bs.toFinset.card = as.toFinset.card := by
    rw [hAc, List.toFinset_card_of_nodup hbs, hlen]
  have hpa : ∀ a ∈ as.toFinset, PolyBounded H κ as.toFinset.card a := by
    rw [hAc]; intro a ha; exact hA a (List.mem_toFinset.mp ha)
  have hpb : ∀ b ∈ bs.toFinset, PolyBounded H κ as.toFinset.card b := by
    rw [hAc]; intro b hb; exact hB b (List.mem_toFinset.mp hb)
  have hRp5' : (cfg.Rp as.length : ℝ) ≤ ((as.toFinset.card : ℝ) + 2) ^ 5 := by rw [hAc]; exact hRp5
  have hM := h43 as.toFinset bs.toFinset Rl.toFinset (cfg.tau as.length) (cfg.L as.length)
    (cfg.Rp as.length) hBA hpa hpb hHC hL1 hRp2 hRp5'
  rw [hAc] at hM
  obtain ⟨hne, hpass⟩ := pass_rate as.toFinset bs.toFinset Rl.toFinset (cfg.Rp as.length)
    (theta as.length) (cfg.K as.length) (cfg.L as.length) (2 * (as.length : ℝ) ^ 2) hRp2 hL1 hθ
    (hM.trans h43b) hKθ
  have hprime : (primeSpaceP (cfg.Rp as.length)).Nonempty := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨x.1, (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).1⟩
  have hR := retry_law (attemptS as (cfg.Rp as.length) (cfg.K as.length) (cfg.L as.length)
      (cfg.L_pos as.length)) (attemptSpaceP as.toFinset (cfg.Rp as.length) (cfg.K as.length)
      (cfg.L as.length)) (attemptS_law as has _ _ _ _ hprime)
    (LoadCheckP bs.toFinset Rl.toFinset (theta as.length)) hpass (cfg.J as.length) (cfg.NA as.length)
    (gfun cfg H κ as bs Rl) (fun _ => Sampler.prob_nonneg _ _)
  have hinv := inverterLaw (cfg.T as.length) cfg.D (cfg.Rp as.length) hRp2 hD
    (codeF (cfg.J as.length) (cfg.K as.length) (cfg.L as.length))
  have := coinLaw_isProb
  have hC := h411 as.toFinset bs.toFinset Rl.toFinset (cfg.tau as.length) (cfg.Rp as.length)
    (theta as.length) (cfg.J as.length) (cfg.K as.length) (cfg.L as.length) hBA hpa hpb hRA hHC
    htau h4 hRp2 hRp5' (by rw [hBA, hAc]; exact hblk) hpass coinLaw
    (bld (cfg.T as.length) cfg.D (cfg.Rp as.length)
      (codeF (cfg.J as.length) (cfg.K as.length) (cfg.L as.length))) _ (by positivity) hinv
  rw [hAc] at hC
  have hU := le_trans (unifAvg_mono_on (f := gfun cfg H κ as bs Rl) _ fun runs hruns => ?_) hC
  · refine hR.trans ?_
    unfold errX
    exact (add_le_add_iff_left _).mpr hU
  have hrj : ∀ j, (runs j).1 ∈ primeSpaceP (cfg.Rp as.length) := fun j =>
    (Finset.mem_product.mp (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hruns j)).1).1
  exact ptwise cfg H κ as bs Rl runs
    (fun j => (Finset.mem_Ico.mp (Finset.mem_filter.mp (hrj j)).1).1)
    (fun j => (Finset.mem_filter.mp (hrj j)).2.pos)

end RS3_F6

open RS3_F6 in
theorem solution (a c : ℕ) (hc : 0 < c) (hac : 2 * a ≤ c) (H κ : ℕ) (hH : 1 ≤ H)
    (d : ℝ) (hd : 0 < d) :
    ∃ cfg : Cfg, cfg.a = a ∧ cfg.c = c ∧ 1 ≤ cfg.D ∧
      ∀ (n : ℕ) (as bs : List ℤ), LegalInput H κ n as bs →
        (prepSampler cfg as bs).prob (fun st => ¬ GoodSt cfg H κ as bs st) ≤
          ((n : ℝ) + 2) ^ (-d) := by
  classical
  obtain ⟨C3, hC3, h43⟩ := lemma_4_3 H κ
  obtain ⟨C11, hC11, h411⟩ := corollary_4_11 H κ
  obtain ⟨cK, cJ, cA, D, n1, hD, hasy⟩ := asymp a c hc hac H κ d hd C3 C11 hC3 hC11
  generalize hcfg : (⟨a, c, cK, cJ, cA, D, n1⟩ : Cfg) = cfg
  have ha : cfg.a = a := by rw [← hcfg]
  have hc' : cfg.c = c := by rw [← hcfg]
  have hD' : cfg.D = D := by rw [← hcfg]
  have hn0 : cfg.n0 = n1 := by rw [← hcfg]
  refine ⟨cfg, ha, hc', hD' ▸ hD, ?_⟩
  intro n as bs hin
  obtain ⟨hlenA, hlenB, has, hbs, hA, hB⟩ := hin
  subst hlenA
  by_cases hn : as.length ≤ cfg.n0
  · have hgood : GoodSt cfg H κ as bs (Stored.brute : Stored as.toFinset (cfg.J as.length)
        (cfg.K as.length) (cfg.L as.length)) := by
      intro A' _ B' _ c' _; simp [targetAns]
    have hb : prepSampler cfg as bs = Sampler.ret Stored.brute := if_pos hn
    rw [hb]
    simp only [Sampler.prob, Sampler.expect, hgood, not_true_eq_false, if_false]
    positivity
  obtain ⟨h1, htau, hL1, h4, hRp2, hRp5, hs, hθ, hblk, h43b, hKθ, hfin⟩ :=
    hasy cfg ha hc' (by rw [← hcfg]) (by rw [← hcfg]) (by rw [← hcfg]) hD' as.length (by omega)
  have hAc : as.toFinset.card = as.length := List.toFinset_card_of_nodup has
  have hBA : bs.toFinset.card = as.toFinset.card := by
    rw [hAc, List.toFinset_card_of_nodup hbs, hlenB]
  have hne : (sampleSpaceP as.toFinset (cfg.s as.length)).Nonempty :=
    Finset.powersetCard_nonempty.mpr (by rw [hAc]; exact hs)
  rw [prepSampler, if_neg hn, Sampler.prob_bind]
  calc _ ≤ (sampleR (cfg.s as.length) as).expect (fun Rl =>
          (seqS cfg as bs Rl).expect (fun o => o.elim 1 (gfun cfg H κ as bs Rl))) := by
        apply Sampler.expect_mono; intro Rl
        rw [Sampler.prob_bind]
        apply Sampler.expect_mono; intro o
        cases o with
        | none => exact Sampler.prob_le_one _ _
        | some runs => exact le_of_eq (prob_map _ _ _)
    _ ≤ (sampleR (cfg.s as.length) as).expect (fun Rl => hfun cfg H κ as bs C11 Rl.toFinset) :=
        Sampler.expect_mono _ fun Rl => perR cfg H κ as bs Rl has hbs hlenB hA hB (hD' ▸ hD) C3 C11
          h43 h411 htau hL1 h4 hRp2 hRp5 hθ hblk h43b hKθ
    _ = unifAvg (sampleSpaceP as.toFinset (cfg.s as.length)) (hfun cfg H κ as bs C11) :=
        sampleR_law as has _ hs _
    _ ≤ unifAvg (sampleSpaceP as.toFinset (cfg.s as.length)) (fun R =>
          (if ¬ HeavyCoveredP as.toFinset bs.toFinset R (cfg.tau as.length) then 1 else 0) +
            errX cfg H κ C11 as.length (cfg.s as.length)) := by
        apply unifAvg_mono_on; intro R hR
        obtain ⟨hRA, hRc⟩ := Finset.mem_powersetCard.mp hR
        have h0 := errX_nonneg cfg H κ C11 hC11 as.length (cfg.s as.length) (by omega)
        unfold hfun
        by_cases hHC : HeavyCoveredP as.toFinset bs.toFinset R (cfg.tau as.length)
        · rw [if_pos ⟨hHC, hRA⟩, if_neg (not_not.mpr hHC), hRc]; linarith
        · rw [if_neg (fun h => hHC h.1), if_pos hHC]; linarith
    _ = unifProb (sampleSpaceP as.toFinset (cfg.s as.length))
          (fun R => ¬ HeavyCoveredP as.toFinset bs.toFinset R (cfg.tau as.length)) +
            errX cfg H κ C11 as.length (cfg.s as.length) := by
        rw [unifAvg_add, unifAvg_ind (E := fun R =>
          ¬ HeavyCoveredP as.toFinset bs.toFinset R (cfg.tau as.length)), unifAvg_const _ hne]
    _ ≤ _ := by
        have hl := lemma_4_1 as.toFinset bs.toFinset (cfg.tau as.length) (cfg.s as.length) hBA htau
          (by rw [hAc]; exact hs)
        rw [hAc] at hl
        unfold errX
        rw [hD']
        linarith [hfin]
