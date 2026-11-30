-- Prove2me | solution 2 for CommThresholdPR.StrongConverse.lemma_C_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:36:27.526433+00:00
-- url     : https://prove2.me/submissions/b11746e9-145e-48a9-97a4-b08fa2574d3c

import Definitions.hex_37.hex_9c.Def_CommThresholdPR_StrongConverse_LibDiv
import Definitions.hex_41.hex_cf.Def_CommThresholdPR_StrongConverse_LibProto

-- ===== inlined module L61aux =====

noncomputable section
open scoped BigOperators
namespace CommThresholdPR.StrongConverse

section L61aux
variable {Ω : Type} [Fintype Ω]

theorem l61_map_toReal {C : Type} [Fintype C] (p : PMF Ω) (f : Ω → C) (c : C) :
    ((p.map f) c).toReal = prob p (fun ω => f ω = c) := by
  classical
  rw [map_apply_toReal, prob_def]

theorem l61_sum_map {C : Type} [Fintype C] (p : PMF Ω) (f : Ω → C) (F : C → ℝ) :
    ∑ c, ((p.map f) c).toReal * F c = ∑ ω, (p ω).toReal * F (f ω) := by
  classical
  simp_rw [map_apply_toReal, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  simp [ite_mul]

theorem l61_entropy_sum {Z : Type} [Fintype Z] (p : PMF Ω) (f : Ω → Z) :
    entropy p f = -∑ ω, (p ω).toReal * Real.logb 2 (prob p (fun ω' => f ω' = f ω)) := by
  unfold entropy
  rw [show (∑ z, ((p.map f) z).toReal * Real.logb 2 ((p.map f) z).toReal) = _ from
    l61_sum_map p f (fun c => Real.logb 2 ((p.map f) c).toReal)]
  simp_rw [l61_map_toReal]

theorem l61_toReal_eq_zero (p : PMF Ω) (ω : Ω) : (p ω).toReal = 0 ↔ p ω = 0 := by
  rw [ENNReal.toReal_eq_zero_iff]
  constructor
  · rintro (h | h)
    · exact h
    · exact absurd h (PMF.apply_ne_top p ω)
  · intro h; exact Or.inl h

variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]

/-- A conditional row `law of c given E`. -/
def l61Row (p : PMF Ω) (E : Ω → Prop) (c : Ω → γ) : PMF γ := (condition p E).map c

theorem l61_row_toReal (p : PMF Ω) (E : Ω → Prop) (c : Ω → γ) (h : 0 < prob p E) (g : γ) :
    ((l61Row p E c) g).toReal = prob p (fun ω => c ω = g ∧ E ω) / prob p E := by
  unfold l61Row; rw [l61_map_toReal, prob_condition _ _ _ h]; rfl

theorem l61_prob_and_le (p : PMF Ω) (E F : Ω → Prop) : prob p (fun ω => E ω ∧ F ω) ≤ prob p F :=
  prob_mono p (fun _ h => h.2)

/-- `I(B;C|A) = E_{a,b} D(P_{C|a,b} ‖ P_{C|a})` (Fact 2.2). -/
theorem l61_cmi_eq (p : PMF Ω) (a : Ω → α) (b : Ω → β) (c : Ω → γ) :
    cmi p b c a = ∑ x, ∑ y, prob p (fun ω => a ω = x ∧ b ω = y) *
      divSum (l61Row p (fun ω => a ω = x ∧ b ω = y) c) (l61Row p (fun ω => a ω = x) c) := by
  classical
  -- canonical marginals
  set PA : α → ℝ := fun x => prob p (fun ω => a ω = x) with hPA
  set PAB : α → β → ℝ := fun x y => prob p (fun ω => a ω = x ∧ b ω = y) with hPAB
  set PAC : α → γ → ℝ := fun x g => prob p (fun ω => a ω = x ∧ c ω = g) with hPAC
  set PABC : α → β → γ → ℝ := fun x y g => prob p (fun ω => a ω = x ∧ b ω = y ∧ c ω = g)
    with hPABC
  set Lg : α → β → γ → ℝ := fun x y g =>
    Real.logb 2 ((PABC x y g / PAB x y) / (PAC x g / PA x)) with hLg
  -- Step 1: LHS as a sum over ω
  have h1 : cmi p b c a = ∑ ω, (p ω).toReal * (Real.logb 2 (PABC (a ω) (b ω) (c ω)) +
      Real.logb 2 (PA (a ω)) - Real.logb 2 (PAB (a ω) (b ω)) -
      Real.logb 2 (PAC (a ω) (c ω))) := by
    unfold cmi condEntropy
    rw [l61_entropy_sum, l61_entropy_sum, l61_entropy_sum, l61_entropy_sum]
    have e1 : ∀ ω, prob p (fun ω' => (b ω', a ω') = (b ω, a ω)) = PAB (a ω) (b ω) := by
      intro ω; refine prob_congr _ (fun ω' _ => ?_); simp [Prod.ext_iff, and_comm]
    have e2 : ∀ ω, prob p (fun ω' => (b ω', (a ω', c ω')) = (b ω, (a ω, c ω))) =
        PABC (a ω) (b ω) (c ω) := by
      intro ω; refine prob_congr _ (fun ω' _ => ?_); simp [Prod.ext_iff]; tauto
    have e3 : ∀ ω, prob p (fun ω' => (a ω', c ω') = (a ω, c ω)) = PAC (a ω) (c ω) := by
      intro ω; refine prob_congr _ (fun ω' _ => ?_); simp [Prod.ext_iff]
    simp_rw [e1, e2, e3]
    simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring
  -- Step 2: RHS summands
  have h2 : ∀ x y, PAB x y * divSum (l61Row p (fun ω => a ω = x ∧ b ω = y) c)
      (l61Row p (fun ω => a ω = x) c) = ∑ g, PABC x y g * Lg x y g := by
    intro x y
    by_cases hxy : 0 < PAB x y
    · have hx : 0 < PA x := lt_of_lt_of_le hxy (prob_mono p (fun ω h => h.1))
      unfold divSum
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [l61_row_toReal _ _ _ hxy, l61_row_toReal _ _ _ hx]
      have q1 : prob p (fun ω => c ω = g ∧ a ω = x ∧ b ω = y) = PABC x y g := by
        refine prob_congr _ (fun ω _ => ?_); tauto
      have q2 : prob p (fun ω => c ω = g ∧ a ω = x) = PAC x g := by
        refine prob_congr _ (fun ω _ => ?_); tauto
      rw [q1, q2]
      show PAB x y * (PABC x y g / PAB x y * Real.logb 2 (PABC x y g / PAB x y / (PAC x g / PA x)))
        = PABC x y g * Lg x y g
      have hc : PAB x y * (PABC x y g / PAB x y) = PABC x y g := by field_simp
      rw [← mul_assoc, hc]
    · have h0 : PAB x y = 0 := le_antisymm (not_lt.1 hxy) (prob_nonneg _ _)
      rw [h0, zero_mul]
      symm
      refine Finset.sum_eq_zero fun g _ => ?_
      have : PABC x y g = 0 := le_antisymm (h0 ▸ prob_mono p (fun ω h => ⟨h.1, h.2.1⟩))
        (prob_nonneg _ _)
      rw [this, zero_mul]
  -- Step 3: regroup the RHS as a sum over ω
  have h3 : (∑ x, ∑ y, ∑ g, PABC x y g * Lg x y g) =
      ∑ ω, (p ω).toReal * Lg (a ω) (b ω) (c ω) := by
    have := l61_sum_map p (fun ω => (a ω, b ω, c ω)) (fun t => Lg t.1 t.2.1 t.2.2)
    rw [← this]
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
      Finset.sum_congr rfl fun g _ => ?_
    rw [l61_map_toReal]
    congr 1
    refine prob_congr _ (fun ω _ => ?_); simp [Prod.ext_iff]
  refine Eq.trans h1 (Eq.trans ?_ (Eq.trans h3.symm
    (Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => (h2 x y).symm)))
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hω : (p ω).toReal = 0
  · rw [hω, zero_mul, zero_mul]
  · have hsupp : ω ∈ p.support := by
      rw [PMF.mem_support_iff]; intro h; exact hω (by rw [h]; rfl)
    have pos : ∀ E : Ω → Prop, E ω → 0 < prob p E := fun E hE =>
      (prob_pos_iff p E).2 ⟨ω, hsupp, hE⟩
    have h1' := pos (fun ω' => a ω' = a ω ∧ b ω' = b ω ∧ c ω' = c ω) ⟨rfl, rfl, rfl⟩
    have h2' := pos (fun ω' => a ω' = a ω) rfl
    have h3' := pos (fun ω' => a ω' = a ω ∧ b ω' = b ω) ⟨rfl, rfl⟩
    have h4' := pos (fun ω' => a ω' = a ω ∧ c ω' = c ω) ⟨rfl, rfl⟩
    congr 1
    simp only [hLg]
    rw [Real.logb_div (div_pos h1' h3').ne' (div_pos h4' h2').ne',
      Real.logb_div h1'.ne' h3'.ne', Real.logb_div h4'.ne' h2'.ne']
    ring

/-- Jensen for `√` with probability weights. -/
theorem l61_sum_sqrt {ι : Type} (s : Finset ι) (w d : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hd : ∀ i, 0 ≤ d i) (hs : ∑ i ∈ s, w i = 1) :
    ∑ i ∈ s, w i * Real.sqrt (d i) ≤ Real.sqrt (∑ i ∈ s, w i * d i) := by
  have cs := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (w i))
    (fun i => Real.sqrt (w i) * Real.sqrt (d i))
  have e1 : ∀ i, Real.sqrt (w i) * (Real.sqrt (w i) * Real.sqrt (d i)) = w i * Real.sqrt (d i) :=
    fun i => by rw [← mul_assoc, Real.mul_self_sqrt (hw i)]
  have e2 : ∀ i, Real.sqrt (w i) ^ 2 = w i := fun i => Real.sq_sqrt (hw i)
  have e3 : ∀ i, (Real.sqrt (w i) * Real.sqrt (d i)) ^ 2 = w i * d i := fun i => by
    rw [mul_pow, Real.sq_sqrt (hw i), Real.sq_sqrt (hd i)]
  simp only [e1, e2, e3, hs, one_mul] at cs
  exact (le_abs_self _).trans (Real.abs_le_sqrt cs)

/-- Averaged Pinsker bound for rows: `E_{a,b} TV(P_{C|a}, P_{C|a,b}) ≤ √(ln 2/2 · I(B;C|A))`. -/
theorem l61_tv_le (p : PMF Ω) (a : Ω → α) (b : Ω → β) (c : Ω → γ) :
    ∑ x, ∑ y, prob p (fun ω => a ω = x ∧ b ω = y) *
      tv (l61Row p (fun ω => a ω = x) c) (l61Row p (fun ω => a ω = x ∧ b ω = y) c) ≤
    Real.sqrt (Real.log 2 / 2 * cmi p b c a) := by
  classical
  set P : α × β → ℝ := fun t => prob p (fun ω => a ω = t.1 ∧ b ω = t.2) with hP
  set dv : α × β → ℝ := fun t => if 0 < P t then divSum (l61Row p (fun ω => a ω = t.1 ∧ b ω = t.2) c)
    (l61Row p (fun ω => a ω = t.1) c) else 0 with hdv
  have hPnn : ∀ t, 0 ≤ P t := fun t => prob_nonneg _ _
  have hdnn : ∀ t, 0 ≤ dv t := by
    intro t; simp only [hdv]; split_ifs with h
    · refine divSum_nonneg _ _ (fun g hg => ?_)
      have hx : 0 < prob p (fun ω => a ω = t.1) :=
        lt_of_lt_of_le h (prob_mono p (fun ω h => h.1))
      have hg' := (l61_toReal_eq_zero _ _).2 hg
      rw [l61_row_toReal _ _ _ hx] at hg'
      have hz : prob p (fun ω => c ω = g ∧ a ω = t.1) = 0 := by
        rcases div_eq_zero_iff.1 hg' with h' | h'
        · exact h'
        · exact absurd h' hx.ne'
      apply (l61_toReal_eq_zero _ _).1
      rw [l61_row_toReal _ _ _ h]
      have : prob p (fun ω => c ω = g ∧ a ω = t.1 ∧ b ω = t.2) = 0 :=
        le_antisymm (hz ▸ prob_mono p (fun ω h => ⟨h.1, h.2.1⟩)) (prob_nonneg _ _)
      rw [this, zero_div]
    · exact le_rfl
  have hsum1 : ∑ t, P t = 1 := by
    have := pmf_sum_toReal (p.map (fun ω => (a ω, b ω)))
    rw [← this]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [l61_map_toReal]
    refine prob_congr _ (fun ω _ => ?_); simp [Prod.ext_iff]
  have hpt : ∀ t, P t * tv (l61Row p (fun ω => a ω = t.1) c)
      (l61Row p (fun ω => a ω = t.1 ∧ b ω = t.2) c) ≤
      P t * Real.sqrt (Real.log 2 / 2 * dv t) := by
    intro t
    by_cases h : 0 < P t
    · refine mul_le_mul_of_nonneg_left ?_ (hPnn t)
      rw [tv_comm]
      refine pinsker _ _ (dv t) ?_
      simp only [hdv, if_pos h]
      rw [divergence_eq_divSum]
      intro g hg
      have hx : 0 < prob p (fun ω => a ω = t.1) :=
        lt_of_lt_of_le h (prob_mono p (fun ω h => h.1))
      have hg' := (l61_toReal_eq_zero _ _).2 hg
      rw [l61_row_toReal _ _ _ hx] at hg'
      have hz : prob p (fun ω => c ω = g ∧ a ω = t.1) = 0 := by
        rcases div_eq_zero_iff.1 hg' with h' | h'
        · exact h'
        · exact absurd h' hx.ne'
      apply (l61_toReal_eq_zero _ _).1
      rw [l61_row_toReal _ _ _ h]
      have : prob p (fun ω => c ω = g ∧ a ω = t.1 ∧ b ω = t.2) = 0 :=
        le_antisymm (hz ▸ prob_mono p (fun ω h => ⟨h.1, h.2.1⟩)) (prob_nonneg _ _)
      rw [this, zero_div]
    · have h0 : P t = 0 := le_antisymm (not_lt.1 h) (hPnn t)
      rw [h0, zero_mul, zero_mul]
  have hcmi : cmi p b c a = ∑ t, P t * dv t := by
    rw [l61_cmi_eq, ← Finset.sum_product']
    refine Finset.sum_congr (by ext; simp) fun t _ => ?_
    simp only [hdv, hP]
    split_ifs with h
    · rfl
    · have h0 : prob p (fun ω => a ω = t.1 ∧ b ω = t.2) = 0 := le_antisymm (not_lt.1 h) (prob_nonneg _ _)
      rw [h0, zero_mul, zero_mul]
  calc ∑ x, ∑ y, prob p (fun ω => a ω = x ∧ b ω = y) *
        tv (l61Row p (fun ω => a ω = x) c) (l61Row p (fun ω => a ω = x ∧ b ω = y) c)
      = ∑ t : α × β, P t * tv (l61Row p (fun ω => a ω = t.1) c)
          (l61Row p (fun ω => a ω = t.1 ∧ b ω = t.2) c) := by
        rw [Fintype.sum_prod_type]
    _ ≤ ∑ t, P t * Real.sqrt (Real.log 2 / 2 * dv t) := Finset.sum_le_sum fun t _ => hpt t
    _ = Real.sqrt (Real.log 2 / 2) * ∑ t, P t * Real.sqrt (dv t) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => ?_
        rw [Real.sqrt_mul (by positivity)]; ring
    _ ≤ Real.sqrt (Real.log 2 / 2) * Real.sqrt (∑ t, P t * dv t) :=
        mul_le_mul_of_nonneg_left (l61_sum_sqrt _ P dv hPnn hdnn hsum1) (Real.sqrt_nonneg _)
    _ = Real.sqrt (Real.log 2 / 2 * cmi p b c a) := by
        rw [hcmi, Real.sqrt_mul (by positivity)]

end L61aux
end CommThresholdPR.StrongConverse

-- ===== inlined module C1_tele =====

/-! # CT.C1_tele — layer-cake weights for the exact correlated sampler (fork SAMPLER) -/

noncomputable section
open scoped BigOperators NNReal
namespace CommThresholdPR.StrongConverse
namespace C1

/-- Predecessor value of `v` in a finite set of nonnegative reals (0 if none). -/
def pred (T : Finset ℝ≥0) (v : ℝ≥0) : ℝ≥0 := (T.filter (· < v)).sup id

theorem pred_le (T : Finset ℝ≥0) (v : ℝ≥0) : pred T v ≤ v :=
  Finset.sup_le (fun _ hb => le_of_lt (Finset.mem_filter.1 hb).2)

theorem tele (T : Finset ℝ≥0) : ∀ a ∈ T, ∑ v ∈ T.filter (· ≤ a), ((v : ℝ) - pred T v) = a := by
  classical
  induction T using Finset.induction_on_max with
  | empty => simp
  | insert m s hm ih =>
    have hms : m ∉ s := fun h => lt_irrefl m (hm m h)
    have hpred_s : ∀ v ∈ s, pred (insert m s) v = pred s v := by
      intro v hv; unfold pred
      rw [Finset.filter_insert, if_neg (not_lt.2 (hm v hv).le)]
    have hpred_m : pred (insert m s) m = s.sup id := by
      unfold pred
      rw [Finset.filter_insert, if_neg (lt_irrefl m), Finset.filter_true_of_mem (fun x hx => hm x hx)]
    intro a ha
    rcases Finset.mem_insert.1 ha with rfl | ha'
    · rw [Finset.filter_true_of_mem (fun x hx => by
          rcases Finset.mem_insert.1 hx with rfl | hx'
          · exact le_rfl
          · exact (hm x hx').le), Finset.sum_insert hms, hpred_m]
      rw [Finset.sum_congr rfl (fun v hv => by rw [hpred_s v hv])]
      rcases s.eq_empty_or_nonempty with rfl | hne
      · simp
      · obtain ⟨b, hb, hbe⟩ := Finset.exists_mem_eq_sup s hne id
        have hall : s.filter (· ≤ b) = s := Finset.filter_true_of_mem (fun x hx => by
          rw [← id_eq b, ← hbe]; exact Finset.le_sup (f := id) hx)
        have := ih b hb
        rw [hall] at this
        rw [this, hbe]; simp
    · have hfil : (insert m s).filter (· ≤ a) = s.filter (· ≤ a) := by
        rw [Finset.filter_insert, if_neg (not_le.2 (hm a ha'))]
      rw [hfil, Finset.sum_congr rfl (fun v hv => by rw [hpred_s v (Finset.mem_filter.1 hv).1])]
      exact ih a ha'

variable {I : Type} [DecidableEq I]

/-- Layer weight of index `i` (split evenly among indices sharing a value). -/
def wt (Rem : Finset I) (val : I → ℝ≥0) (i : I) : ℝ :=
  if i ∈ Rem then ((val i : ℝ) - pred (Rem.image val) (val i)) /
    (Rem.filter (fun j => val j = val i)).card else 0

theorem wt_nonneg (Rem : Finset I) (val : I → ℝ≥0) (i : I) : 0 ≤ wt Rem val i := by
  unfold wt; split_ifs
  · exact div_nonneg (sub_nonneg.2 (by exact_mod_cast pred_le _ _)) (Nat.cast_nonneg _)
  · exact le_rfl

theorem wt_tele (Rem : Finset I) (val : I → ℝ≥0) (j : I) (hj : j ∈ Rem) :
    ∑ i ∈ Rem.filter (fun i => val i ≤ val j), wt Rem val i = val j := by
  classical
  have h1 := tele (Rem.image val) (val j) (Finset.mem_image_of_mem val hj)
  rw [← h1, Finset.filter_image]
  symm
  apply Finset.sum_image'
  intro i hi
  have hiR : i ∈ Rem := (Finset.mem_filter.1 hi).1
  have hset : (Rem.filter (fun i => val i ≤ val j)).filter (fun k => val k = val i) =
      Rem.filter (fun k => val k = val i) := by
    ext k; simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨⟨h1, h3 ▸ (Finset.mem_filter.1 hi).2⟩, h3⟩
  rw [hset]
  have hcard0 : 0 < (Rem.filter (fun k => val k = val i)).card :=
    Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨hiR, rfl⟩⟩
  have hcard : (0 : ℝ) < (Rem.filter (fun k => val k = val i)).card := by exact_mod_cast hcard0
  rw [Finset.sum_congr rfl (g := fun _ => ((val i : ℝ) - pred (Rem.image val) (val i)) /
      (Rem.filter (fun k => val k = val i)).card) (fun k hk => by
        obtain ⟨hk1, hk2⟩ := Finset.mem_filter.1 hk
        simp only [wt, if_pos hk1, hk2])]
  rw [Finset.sum_const, nsmul_eq_mul]
  field_simp

theorem wt_zero_of_not_mem (Rem : Finset I) (val : I → ℝ≥0) (i : I) (hi : i ∉ Rem) :
    wt Rem val i = 0 := by simp [wt, hi]

/-- Sum of weights over indices whose value is at most that of `j ∈ Rem`, over all `I`. -/
theorem wt_sum_le [Fintype I] (Rem : Finset I) (val : I → ℝ≥0) (j : I) (hj : j ∈ Rem) :
    ∑ i, (if val i ≤ val j then wt Rem val i else 0) = val j := by
  rw [← Finset.sum_filter, ← wt_tele Rem val j hj]
  symm
  apply Finset.sum_subset
  · intro i hi; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hi).2⟩
  · intro i hi hi'
    have : i ∉ Rem := fun h => hi' (Finset.mem_filter.2 ⟨h, (Finset.mem_filter.1 hi).2⟩)
    exact wt_zero_of_not_mem Rem val i this

end C1
end CommThresholdPR.StrongConverse

-- ===== inlined module C1 =====

/-! # CT.C1 — milestone `lemma_C_1` (local name `ct_lemma_C_1`)

Exact simultaneous correlated sampling. Instead of the infinite rejection-sampling limit we
run its "next progress step" chain directly: while some indices `Rem` are still unassigned,
one trial picks a point `z` and a layer, all indices of `Rem` whose mass at `z` reaches the
layer accept `z`, and the chain recurses on the remaining indices. Each trial is the
rejection-sampling trial conditioned on progress, so the joint law of the assigned values is
exactly the paper's seed law; marginals are exact and disagreements obey `2t/(1+t)`. -/

noncomputable section
open scoped BigOperators NNReal
namespace CommThresholdPR.StrongConverse
namespace C1

variable {I V : Type} [Fintype I] [Fintype V] [DecidableEq I] (D : I → PMF V)

def val (z : V) : I → ℝ≥0 := fun i => (D i z).toNNReal

theorem val_coe (z : V) (i : I) : (val D z i : ℝ) = (D i z).toReal := rfl

def w (Rem : Finset I) (o : V × I) : ℝ := wt Rem (val D o.1) o.2

def K (Rem : Finset I) : ℝ := ∑ o, w D Rem o

def Aset (Rem : Finset I) (o : V × I) : Finset I := Rem.filter (fun j => val D o.1 o.2 ≤ val D o.1 j)

theorem w_nonneg (Rem : Finset I) (o : V × I) : 0 ≤ w D Rem o := wt_nonneg _ _ _

theorem w_zero (Rem : Finset I) (o : V × I) (h : o.2 ∉ Rem) : w D Rem o = 0 :=
  wt_zero_of_not_mem _ _ _ h

theorem sum_w_mem (Rem : Finset I) (j : I) (hj : j ∈ Rem) (z : V) :
    ∑ i, w D Rem (z, i) * (if j ∈ Aset D Rem (z, i) then 1 else 0) = (D j z).toReal := by
  rw [← val_coe, ← wt_sum_le Rem (val D z) j hj]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Aset, Finset.mem_filter, hj, true_and, w]
  split_ifs <;> simp

theorem sum_w_mem2 (Rem : Finset I) (j j' : I) (hj : j ∈ Rem) (hj' : j' ∈ Rem) (z : V) :
    ∑ i, w D Rem (z, i) * (if j ∈ Aset D Rem (z, i) ∧ j' ∈ Aset D Rem (z, i) then 1 else 0) =
      min (D j z).toReal (D j' z).toReal := by
  rcases le_total (val D z j) (val D z j') with h | h
  · rw [min_eq_left (by rw [← val_coe, ← val_coe]; exact_mod_cast h), ← sum_w_mem D Rem j hj z]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Aset, Finset.mem_filter, hj, hj', true_and]
    congr 1
    by_cases h1 : val D z i ≤ val D z j
    · simp [h1, h1.trans h]
    · simp [h1]
  · rw [min_eq_right (by rw [← val_coe, ← val_coe]; exact_mod_cast h), ← sum_w_mem D Rem j' hj' z]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Aset, Finset.mem_filter, hj, hj', true_and]
    congr 1
    by_cases h1 : val D z i ≤ val D z j'
    · simp [h1, h1.trans h]
    · simp [h1]

theorem sumo_mem (Rem : Finset I) (j : I) (hj : j ∈ Rem) :
    ∑ o, w D Rem o * (if j ∈ Aset D Rem o then 1 else 0) = 1 := by
  rw [Fintype.sum_prod_type]
  simp_rw [sum_w_mem D Rem j hj]
  exact pmf_sum_toReal (D j)

theorem sumo_mem2 (Rem : Finset I) (j j' : I) (hj : j ∈ Rem) (hj' : j' ∈ Rem) :
    ∑ o, w D Rem o * (if j ∈ Aset D Rem o ∧ j' ∈ Aset D Rem o then 1 else 0) =
      1 - tv (D j) (D j') := by
  rw [Fintype.sum_prod_type]
  simp_rw [sum_w_mem2 D Rem j j' hj hj']
  unfold tv
  have h2 : ∀ z, min (D j z).toReal (D j' z).toReal =
      ((D j z).toReal + (D j' z).toReal - |(D j z).toReal - (D j' z).toReal|) / 2 := by
    intro z
    rcases le_total (D j z).toReal (D j' z).toReal with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.2 h)]; ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.2 h)]; ring
  simp_rw [h2]
  rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib, pmf_sum_toReal,
    pmf_sum_toReal]
  ring

theorem K_ge_one (Rem : Finset I) (h : Rem.Nonempty) : 1 ≤ K D Rem := by
  obtain ⟨j, hj⟩ := h
  rw [← sumo_mem D Rem j hj, K]
  refine Finset.sum_le_sum fun o _ => ?_
  have := w_nonneg D Rem o
  split_ifs <;> nlinarith

theorem K_pos (Rem : Finset I) (h : Rem.Nonempty) : 0 < K D Rem :=
  lt_of_lt_of_le one_pos (K_ge_one D Rem h)

def trial (Rem : Finset I) (h : Rem.Nonempty) : PMF (V × I) :=
  PMF.ofFintype (fun o => ENNReal.ofReal (w D Rem o / K D Rem)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun o _ => div_nonneg (w_nonneg D Rem o)
      (K_pos D Rem h).le), ← Finset.sum_div]
    rw [show (∑ o, w D Rem o) = K D Rem from rfl, div_self (K_pos D Rem h).ne']
    simp)

theorem trial_toReal (Rem : Finset I) (h : Rem.Nonempty) (o : V × I) :
    (trial D Rem h o).toReal = w D Rem o / K D Rem := by
  unfold trial
  rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (div_nonneg (w_nonneg D Rem o)
    (K_pos D Rem h).le)]

def upd (A : Finset I) (z : V) (f : I → V) : I → V := fun i => if i ∈ A then z else f i

variable [Nonempty V]

def dflt : I → V := fun _ => Classical.arbitrary V

def samp : ℕ → Finset I → PMF (I → V)
  | 0, _ => PMF.pure dflt
  | n + 1, Rem => if h : Rem.Nonempty then (trial D Rem h).bind (fun o =>
      (samp n (Rem \ Aset D Rem o)).map (upd (Aset D Rem o) o.1)) else PMF.pure dflt

theorem card_sdiff_lt (Rem : Finset I) (o : V × I) (ho : o.2 ∈ Rem) :
    (Rem \ Aset D Rem o).card < Rem.card := by
  apply Finset.card_lt_card
  apply Finset.sdiff_ssubset (Finset.filter_subset _ _)
  exact ⟨o.2, Finset.mem_filter.2 ⟨ho, le_rfl⟩⟩

theorem prob_const {Ω : Type} [Fintype Ω] (p : PMF Ω) (P : Prop) [Decidable P] :
    prob p (fun _ => P) = if P then 1 else 0 := by
  by_cases h : P
  · rw [if_pos h]; exact prob_eq_one_of_forall _ _ (fun _ _ => h)
  · rw [if_neg h]; exact prob_eq_zero_of_forall _ _ (fun _ _ => h)

theorem samp_marg : ∀ n (Rem : Finset I), Rem.card ≤ n → ∀ i ∈ Rem, ∀ v,
    prob (samp D n Rem) (fun f => f i = v) = (D i v).toReal := by
  intro n
  induction n with
  | zero =>
    intro Rem hc i hi
    rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hc)] at hi
    exact absurd hi (Finset.notMem_empty i)
  | succ n ih =>
    classical
    intro Rem hc i hi v
    have hne : Rem.Nonempty := ⟨i, hi⟩
    simp only [samp, dif_pos hne]
    rw [prob_bind]
    set c := (D i v).toReal
    have hterm : ∀ o, (trial D Rem hne o).toReal *
        prob ((samp D n (Rem \ Aset D Rem o)).map (upd (Aset D Rem o) o.1)) (fun f => f i = v) =
        w D Rem o / K D Rem * ((if i ∈ Aset D Rem o then (if o.1 = v then 1 else 0) else 0) +
          c - c * (if i ∈ Aset D Rem o then 1 else 0)) := by
      intro o
      rw [trial_toReal]
      by_cases ho : o.2 ∈ Rem
      · congr 1
        rw [prob_map]
        by_cases hA : i ∈ Aset D Rem o
        · simp only [upd, if_pos hA]
          rw [prob_const]; ring
        · simp only [upd, if_neg hA]
          rw [ih _ (Nat.lt_succ_iff.1 (lt_of_lt_of_le (card_sdiff_lt D Rem o ho) hc)) i
            (Finset.mem_sdiff.2 ⟨hi, hA⟩) v]
          ring
      · rw [w_zero D Rem o ho]; ring
    rw [Finset.sum_congr rfl (fun o _ => hterm o)]
    have hS1 : ∑ o, w D Rem o * (if i ∈ Aset D Rem o then (if o.1 = v then 1 else 0) else 0) = c := by
      rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single v]
      · show _ = (D i v).toReal
        rw [← sum_w_mem D Rem i hi v]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> simp_all
      · intro z _ hz
        refine Finset.sum_eq_zero fun j _ => ?_
        split_ifs <;> simp_all
      · intro h; exact absurd (Finset.mem_univ v) h
    have hS2 := sumo_mem D Rem i hi
    have hK := K_pos D Rem hne
    calc ∑ o, w D Rem o / K D Rem * ((if i ∈ Aset D Rem o then (if o.1 = v then 1 else 0) else 0) +
          c - c * (if i ∈ Aset D Rem o then 1 else 0))
        = (∑ o, w D Rem o * (if i ∈ Aset D Rem o then (if o.1 = v then 1 else 0) else 0) +
            c * ∑ o, w D Rem o - c * ∑ o, w D Rem o * (if i ∈ Aset D Rem o then 1 else 0)) /
            K D Rem := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
            Finset.sum_div]
          refine Finset.sum_congr rfl fun o _ => ?_; ring
      _ = c := by
          rw [hS1, hS2, show (∑ o, w D Rem o) = K D Rem from rfl]
          field_simp; ring

theorem samp_pair : ∀ n (Rem : Finset I), Rem.card ≤ n → ∀ i ∈ Rem, ∀ j ∈ Rem,
    prob (samp D n Rem) (fun f => f i ≠ f j) ≤
      2 * tv (D i) (D j) / (1 + tv (D i) (D j)) := by
  intro n
  induction n with
  | zero =>
    intro Rem hc i hi
    rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hc)] at hi
    exact absurd hi (Finset.notMem_empty i)
  | succ n ih =>
    intro Rem hc i hi j hj
    have hne : Rem.Nonempty := ⟨i, hi⟩
    simp only [samp, dif_pos hne]
    rw [prob_bind]
    set t := tv (D i) (D j)
    set Bd := 2 * t / (1 + t)
    have ht0 : 0 ≤ t := tv_nonneg _ _
    have hB0 : 0 ≤ Bd := div_nonneg (by linarith) (by linarith)
    have hB1 : Bd ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith [tv_le_one (D i) (D j)]
    let ia : V × I → ℝ := fun o => if i ∈ Aset D Rem o then 1 else 0
    let ja : V × I → ℝ := fun o => if j ∈ Aset D Rem o then 1 else 0
    let ba : V × I → ℝ := fun o => if i ∈ Aset D Rem o ∧ j ∈ Aset D Rem o then 1 else 0
    have hterm : ∀ o, (trial D Rem hne o).toReal *
        prob ((samp D n (Rem \ Aset D Rem o)).map (upd (Aset D Rem o) o.1))
          (fun f => f i ≠ f j) ≤
        w D Rem o / K D Rem * (ia o + ja o - 2 * ba o + Bd * (1 - ia o - ja o + ba o)) := by
      intro o
      rw [trial_toReal]
      by_cases ho : o.2 ∈ Rem
      · refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (w_nonneg D Rem o)
          (K_pos D Rem hne).le)
        rw [prob_map]
        simp only [ia, ja, ba]
        by_cases hA : i ∈ Aset D Rem o <;> by_cases hB : j ∈ Aset D Rem o
        · simp only [upd, hA, hB, and_self, if_true, ne_eq, not_true_eq_false]
          rw [prob_const]; norm_num
        · simp only [upd, hA, hB, and_false, if_true, if_false]
          linarith [prob_le_one (samp D n (Rem \ Aset D Rem o))
            (fun f => o.1 ≠ f j)]
        · simp only [upd, hA, hB, false_and, if_true, if_false]
          linarith [prob_le_one (samp D n (Rem \ Aset D Rem o))
            (fun f => f i ≠ o.1)]
        · simp only [upd, hA, hB, and_false, if_false]
          have := ih _ (Nat.lt_succ_iff.1 (lt_of_lt_of_le (card_sdiff_lt D Rem o ho) hc)) i
            (Finset.mem_sdiff.2 ⟨hi, hA⟩) j (Finset.mem_sdiff.2 ⟨hj, hB⟩)
          linarith
      · rw [w_zero D Rem o ho]; simp
    refine le_trans (Finset.sum_le_sum fun o _ => hterm o) (le_of_eq ?_)
    have hSi := sumo_mem D Rem i hi
    have hSj := sumo_mem D Rem j hj
    have hSb := sumo_mem2 D Rem i j hi hj
    have hK := K_pos D Rem hne
    have hKs : (∑ o, w D Rem o) = K D Rem := rfl
    calc ∑ o, w D Rem o / K D Rem * (ia o + ja o - 2 * ba o + Bd * (1 - ia o - ja o + ba o))
        = ((∑ o, w D Rem o * ia o) + (∑ o, w D Rem o * ja o) - 2 * (∑ o, w D Rem o * ba o) +
            Bd * ((∑ o, w D Rem o) - (∑ o, w D Rem o * ia o) - (∑ o, w D Rem o * ja o) +
              (∑ o, w D Rem o * ba o))) / K D Rem := by
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
            Finset.sum_div]
          refine Finset.sum_congr rfl fun o _ => ?_; ring
      _ = Bd := by
          simp only [ia, ja, ba]
          rw [hSi, hSj, hSb, hKs]
          have h1t : 0 < 1 + t := by linarith
          simp only [Bd]
          field_simp
          ring

end C1

end CommThresholdPR.StrongConverse

open CommThresholdPR.StrongConverse
open scoped BigOperators


theorem solution {I V : Type} [Fintype I] [Fintype V] (D : I → PMF V) :
    ∃ (k : ℕ) (seed : PMF (Fin k)) (S : I → Fin k → V),
      (∀ i, seed.map (S i) = D i) ∧
      ∀ i j, prob seed (fun r => S i r ≠ S j r) ≤
          2 * tv (D i) (D j) / (1 + tv (D i) (D j)) ∧
        2 * tv (D i) (D j) / (1 + tv (D i) (D j)) ≤ 2 * tv (D i) (D j) := by
  classical
  have hsec : ∀ i j, 2 * tv (D i) (D j) / (1 + tv (D i) (D j)) ≤ 2 * tv (D i) (D j) := by
    intro i j
    have ht := tv_nonneg (D i) (D j)
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  rcases isEmpty_or_nonempty I with hI | ⟨⟨i0⟩⟩
  · exact ⟨1, PMF.pure 0, fun i => isEmptyElim i, fun i => isEmptyElim i,
      fun i => isEmptyElim i⟩
  have : Nonempty V := ⟨(D i0).support_nonempty.some⟩
  let e := Fintype.equivFin (I → V)
  let P := C1.samp D (Fintype.card I) Finset.univ
  refine ⟨Fintype.card (I → V), P.map e, fun i r => (e.symm r) i, ?_, ?_⟩
  · intro i
    ext v
    rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
      l61_map_toReal, prob_map]
    have := C1.samp_marg D (Fintype.card I) Finset.univ (Finset.card_le_univ _) i
      (Finset.mem_univ i) v
    rw [← this]
    refine prob_congr _ (fun f _ => ?_)
    simp
  · intro i j
    refine ⟨?_, hsec i j⟩
    rw [prob_map]
    have := C1.samp_pair D (Fintype.card I) Finset.univ (Finset.card_le_univ _) i
      (Finset.mem_univ i) j (Finset.mem_univ j)
    refine le_trans (le_of_eq ?_) this
    refine prob_congr _ (fun f _ => ?_)
    simp

