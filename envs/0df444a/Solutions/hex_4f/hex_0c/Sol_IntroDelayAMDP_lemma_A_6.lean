-- Prove2me | solution 1 for IntroDelayAMDP.lemma_A_6
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:13:42.256395+00:00
-- url     : https://prove2.me/submissions/ed8c89e6-7bb9-45b0-a756-8d8131624914

import Mathlib
import Definitions.hex_87.hex_17.Def_IntroDelayAMDP_LayeredSpace
import Definitions.hex_09.hex_c0.Def_IntroDelayAMDP_IsTransition
import Definitions.hex_4a.hex_7e.Def_IntroDelayAMDP_tabParams
import Definitions.hex_ca.hex_a0.Def_IntroDelayAMDP_tapeMeasure
import Definitions.hex_c3.hex_c8.Def_IntroDelayAMDP_tapeFilt
import Definitions.hex_b6.hex_cb.Def_IntroDelayAMDP_runState
import Definitions.hex_a7.hex_7f.Def_IntroDelayAMDP_alg1Policy
import Definitions.hex_ae.hex_8f.Def_IntroDelayAMDP_alg1Traj
import Definitions.hex_c0.hex_03.Def_IntroDelayAMDP_alg1Ind
import Definitions.hex_c1.hex_63.Def_IntroDelayAMDP_accProb
import Definitions.hex_f0.hex_85.Def_IntroDelayAMDP_occ
import Theorems.hex_0b.hex_24.Thm_IntroDelayAMDP_Infra_tape_measurability
import Theorems.hex_95.hex_a4.Thm_IntroDelayAMDP_lemma_A_5
import Theorems.hex_67.hex_7b.Thm_IntroDelayAMDP_Infra_traj_condExp
import Theorems.hex_41.hex_29.Thm_IntroDelayAMDP_Infra_trajProb_sums
import Theorems.hex_01.hex_a5.Thm_IntroDelayAMDP_Infra_run_invariants

open MeasureTheory Set
open scoped unitInterval

namespace IntroDelayAMDP.Aux.A6

/-- the uniform product measure on tapes -/
@[reducible] noncomputable def piI (ι : Type) [Fintype ι] : Measure (ι → I) :=
  Measure.pi fun _ => volume

section Mix
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- replace the coordinates in `Q` of `ω` by those of `ω'` -/
def mixT (Q : ι → Prop) [DecidablePred Q] (ω ω' : ι → I) : ι → I :=
  fun c => if Q c then ω' c else ω c

lemma measurable_mixT (Q : ι → Prop) [DecidablePred Q] :
    Measurable (fun x : (ι → I) × (ι → I) => mixT Q x.1 x.2) := by
  refine measurable_pi_lambda _ (fun c => ?_)
  unfold mixT
  by_cases hc : Q c
  · simp only [hc, if_true]; exact (measurable_pi_apply c).comp measurable_snd
  · simp only [hc, if_false]; exact (measurable_pi_apply c).comp measurable_fst


lemma map_mixT (Q : ι → Prop) [DecidablePred Q] :
    ((piI ι).prod (piI ι)).map (fun x : (ι → I) × (ι → I) => mixT Q x.1 x.2) = (piI ι) := by
  symm
  refine Measure.pi_eq (fun s hs => ?_)
  rw [Measure.map_apply (measurable_mixT Q) (MeasurableSet.univ_pi hs)]
  have hpre : (fun x : (ι → I) × (ι → I) => mixT Q x.1 x.2) ⁻¹' (univ.pi s) =
      (univ.pi fun c => if Q c then univ else s c) ×ˢ (univ.pi fun c => if Q c then s c else univ) := by
    ext ⟨ω, ω'⟩
    simp only [mem_preimage, mem_univ_pi, mem_prod, mixT]
    constructor
    · intro h
      refine ⟨fun c => ?_, fun c => ?_⟩
      · by_cases hc : Q c
        · simp [hc]
        · simpa [hc] using h c
      · by_cases hc : Q c
        · simpa [hc] using h c
        · simp [hc]
    · rintro ⟨h1, h2⟩ c
      by_cases hc : Q c
      · simpa [hc] using h2 c
      · simpa [hc] using h1 c
  rw [hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun c _ => ?_)
  by_cases hc : Q c <;> simp [hc]

/-- Fubini over a mixed tape. -/
lemma integral_mixT (Q : ι → Prop) [DecidablePred Q] (Φ : (ι → I) → ℝ) (hΦ : Measurable Φ)
    (B : ℝ) (hB : ∀ ω, |Φ ω| ≤ B) :
    ∫ ω, Φ ω ∂(piI ι) = ∫ ω, (∫ ω', Φ (mixT Q ω ω') ∂(piI ι)) ∂(piI ι) := by
  have hm := measurable_mixT (ι := ι) Q
  conv_lhs => rw [← map_mixT Q]
  rw [integral_map hm.aemeasurable hΦ.aestronglyMeasurable]
  have hint : Integrable (fun x : (ι → I) × (ι → I) => Φ (mixT Q x.1 x.2)) ((piI ι).prod (piI ι)) := by
    refine Integrable.of_bound (C := B) (hΦ.comp hm).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun x => ?_))
    simpa [Real.norm_eq_abs] using hB _
  exact integral_prod _ hint

lemma setIntegral_mixT (Q : ι → Prop) [DecidablePred Q] (Φ : (ι → I) → ℝ) (hΦ : Measurable Φ)
    (B : ℝ) (hB : ∀ ω, |Φ ω| ≤ B) (E : Set (ι → I)) (hE : MeasurableSet E)
    (hsat : ∀ ω ω', (mixT Q ω ω' ∈ E ↔ ω ∈ E)) :
    ∫ ω in E, Φ ω ∂(piI ι) = ∫ ω in E, (∫ ω', Φ (mixT Q ω ω') ∂(piI ι)) ∂(piI ι) := by
  rw [← integral_indicator hE, ← integral_indicator hE]
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB (fun _ => 0))
  rw [integral_mixT Q _ (hΦ.indicator hE) B (fun ω => by
    by_cases h : ω ∈ E <;> simp [indicator, h, hB0, hB ω])]
  congr 1; funext ω
  by_cases h : ω ∈ E
  · simp only [indicator, h, if_true]
    congr 1; funext ω'; simp [(hsat ω ω').2 h]
  · simp only [indicator, h, if_false]
    rw [← integral_zero (α := ι → I) (G := ℝ) (μ := (piI ι))]
    congr 1; funext ω'; simp [mt (hsat ω ω').1 h]

/-- product over disjoint pairs of coordinates -/
lemma integral_prod_pairs {τ : Type} [DecidableEq τ] (J : Finset τ) (p1 p2 : τ → ι)
    (h1 : ∀ i ∈ J, ∀ j ∈ J, p1 i = p1 j → i = j) (h2 : ∀ i ∈ J, ∀ j ∈ J, p2 i = p2 j → i = j)
    (h12 : ∀ i ∈ J, ∀ j ∈ J, p1 i ≠ p2 j)
    (g : τ → I → I → ℝ) (hg : ∀ j, Measurable (fun x : I × I => g j x.1 x.2))
    (hgb : ∀ j u v, |g j u v| ≤ 1) :
    ∫ ω, ∏ j ∈ J, g j (ω (p1 j)) (ω (p2 j)) ∂(piI ι) = ∏ j ∈ J, ∫ ω, g j (ω (p1 j)) (ω (p2 j)) ∂(piI ι) := by
  induction J using Finset.induction_on with
  | empty => simp
  | insert j0 J hj0 ih =>
    have ih' := ih (fun i hi j hj => h1 i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj))
      (fun i hi j hj => h2 i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj))
      (fun i hi j hj => h12 i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj))
    simp_rw [Finset.prod_insert hj0]
    rw [← ih']
    set Q : ι → Prop := fun c => c = p1 j0 ∨ c = p2 j0
    have hmeas : ∀ j, Measurable (fun ω : ι → I => g j (ω (p1 j)) (ω (p2 j))) := fun j =>
      (hg j).comp (f := fun ω : ι → I => (ω (p1 j), ω (p2 j)))
        ((measurable_pi_apply (p1 j)).prodMk (measurable_pi_apply (p2 j)))
    have hΦm : Measurable (fun ω : ι → I =>
        g j0 (ω (p1 j0)) (ω (p2 j0)) * ∏ j ∈ J, g j (ω (p1 j)) (ω (p2 j))) :=
      (hmeas j0).mul (Finset.measurable_prod _ (fun j _ => hmeas j))
    have hprodb : ∀ ω : ι → I, |∏ j ∈ J, g j (ω (p1 j)) (ω (p2 j))| ≤ 1 := by
      intro ω; rw [Finset.abs_prod]
      exact Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun j _ => hgb _ _ _)
    rw [integral_mixT Q _ hΦm 1 (fun ω => by
      rw [abs_mul]; exact mul_le_one₀ (hgb _ _ _) (abs_nonneg _) (hprodb ω))]
    have hA : ∀ ω ω', g j0 (mixT Q ω ω' (p1 j0)) (mixT Q ω ω' (p2 j0)) =
        g j0 (ω' (p1 j0)) (ω' (p2 j0)) := by
      intro ω ω'; simp [mixT, Q]
    have hBq : ∀ ω ω', ∏ j ∈ J, g j (mixT Q ω ω' (p1 j)) (mixT Q ω ω' (p2 j)) =
        ∏ j ∈ J, g j (ω (p1 j)) (ω (p2 j)) := by
      intro ω ω'
      refine Finset.prod_congr rfl (fun j hj => ?_)
      have hjne : j ≠ j0 := fun h => hj0 (h ▸ hj)
      have e1 : ¬ Q (p1 j) := by
        rintro (h | h)
        · exact hjne (h1 j (Finset.mem_insert_of_mem hj) j0 (Finset.mem_insert_self _ _) h)
        · exact h12 j (Finset.mem_insert_of_mem hj) j0 (Finset.mem_insert_self _ _) h
      have e2 : ¬ Q (p2 j) := by
        rintro (h | h)
        · exact h12 j0 (Finset.mem_insert_self _ _) j (Finset.mem_insert_of_mem hj) h.symm
        · exact hjne (h2 j (Finset.mem_insert_of_mem hj) j0 (Finset.mem_insert_self _ _) h)
      simp only [mixT, e1, e2, if_false]
    simp_rw [hA, hBq]
    simp_rw [integral_mul_const, integral_const_mul]

/-- law of a pair of distinct coordinates -/
lemma map_pair (c1 c2 : ι) (hc : c1 ≠ c2) :
    (piI ι).map (fun ω : ι → I => (ω c1, ω c2)) = (volume : Measure I).prod volume := by
  symm
  refine Measure.prod_eq (fun s t hs ht => ?_)
  rw [Measure.map_apply ((measurable_pi_apply c1).prodMk (measurable_pi_apply c2)) (hs.prod ht)]
  have : (fun ω : ι → I => (ω c1, ω c2)) ⁻¹' (s ×ˢ t) =
      univ.pi (fun c => if c = c1 then s else if c = c2 then t else univ) := by
    ext ω; simp only [mem_preimage, mem_prod, mem_univ_pi]
    constructor
    · rintro ⟨h1, h2⟩ c
      by_cases e1 : c = c1
      · subst e1; simpa using h1
      · by_cases e2 : c = c2
        · subst e2; simpa [e1] using h2
        · simp [e1, e2]
    · intro h
      refine ⟨by simpa using h c1, by simpa [Ne.symm hc] using h c2⟩
  rw [this, Measure.pi_pi]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ c1),
    ← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨Ne.symm hc, Finset.mem_univ c2⟩)]
  simp only [if_true, Ne.symm hc, if_false]
  rw [Finset.prod_eq_one]
  · simp
  · intro c hc'
    simp only [Finset.mem_erase] at hc'
    simp [hc'.1, hc'.2.1]

lemma volume_lt (m : ℝ) (h0 : 0 ≤ m) (h1 : m ≤ 1) :
    (volume : Measure I) {u | (u : ℝ) < m} = ENNReal.ofReal m := by
  rw [unitInterval.volume_apply]
  have : Subtype.val '' {u : I | (u : ℝ) < m} = Ico 0 m := by
    ext x; simp only [mem_image, mem_ofPred_eq, mem_Ico]
    constructor
    · rintro ⟨u, hu, rfl⟩; exact ⟨u.2.1, hu⟩
    · rintro ⟨hx0, hxm⟩; exact ⟨⟨x, hx0, by linarith⟩, hxm, rfl⟩
  rw [this, Real.volume_Ico, sub_zero]

end Mix

end IntroDelayAMDP.Aux.A6


open MeasureTheory Set
open scoped unitInterval
open Classical

namespace IntroDelayAMDP.Aux.A6

section Run
variable {St A : Type} [Fintype St] [DecidableEq St] [Fintype A] [Nonempty A] {H K : ℕ}
  (L : LayeredSpace St H) (P : St → A → St → ℝ) (ℓ : ℕ → St → A → ℝ) (p : AlgParams)

lemma runState_succ (ω : Tape St A K H) (κ : ℕ) :
    runState L P ℓ p ω (κ + 1) =
      algStep L P ℓ p (Classical.arbitrary A) (runState L P ℓ p ω κ) κ (coins ω κ) := rfl

lemma pol_eq (ω : Tape St A K H) : ∀ κ k, k < κ →
    (runState L P ℓ p ω κ).pol k = alg1Policy L P ℓ p ω k := by
  intro κ
  induction κ with
  | zero => intro k hk; exact absurd hk (Nat.not_lt_zero _)
  | succ n ih =>
    intro k hk
    rw [runState_succ]
    show (if k = n then _ else _) = _
    split_ifs with h
    · subst h; rfl
    · exact ih k (by omega)

lemma pol_self (ω : Tape St A K H) (κ : ℕ) :
    (runState L P ℓ p ω (κ + 1)).pol κ = alg1Policy L P ℓ p ω κ := pol_eq L P ℓ p ω _ _ (by omega)

lemma traj_self (ω : Tape St A K H) (κ : ℕ) :
    (runState L P ℓ p ω (κ + 1)).traj κ = alg1Traj L P ℓ p ω κ := by
  rw [runState_succ]
  show (if κ = κ then _ else _) = _
  rw [if_pos rfl]; rfl

lemma ind_frozen (ω : Tape St A K H) (k κ : ℕ) (s : St) (a : A) : ∀ n,
    ((runState L P ℓ p ω (κ + 1 + n)).ind k κ s a ↔ (runState L P ℓ p ω (κ + 1)).ind k κ s a) := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show κ + 1 + (n + 1) = (κ + 1 + n) + 1 by omega, runState_succ]
    show (if κ = κ + 1 + n then _ else _) ↔ _
    rw [if_neg (by omega)]; exact ih

lemma ind_eq (ω : Tape St A K H) (k κ : ℕ) (s : St) (a : A) (hκ : κ < K) :
    alg1Ind L P ℓ p ω k κ s a ↔
      ((runState L P ℓ p ω κ).active k s a ∧
        ((((coins ω κ).acc k s a < min 1 (accProb ((runState L P ℓ p ω κ).pol k)
            (alg1Policy L P ℓ p ω κ) (fun i : Fin (L.layer s + 1) => alg1Traj L P ℓ p ω κ i)) ∧
          alg1Traj L P ℓ p ω κ (L.layer s) = (s, a))) ∨
         (¬ (((coins ω κ).acc k s a < min 1 (accProb ((runState L P ℓ p ω κ).pol k)
            (alg1Policy L P ℓ p ω κ) (fun i : Fin (L.layer s + 1) => alg1Traj L P ℓ p ω κ i)) ∧
          alg1Traj L P ℓ p ω κ (L.layer s) = (s, a))) ∧ (coins ω κ).stop k s a < p.gamma))) := by
  unfold alg1Ind
  have hfr := ind_frozen L P ℓ p ω k κ s a (K - κ - 1)
  rw [show κ + 1 + (K - κ - 1) = K by omega] at hfr
  rw [hfr, runState_succ]
  show (if κ = κ then _ else _) ↔ _
  rw [if_pos rfl]
  rfl

lemma runState_congr (ω ω' : Tape St A K H) : ∀ κ, (∀ j < κ, coins ω j = coins ω' j) →
    runState L P ℓ p ω κ = runState L P ℓ p ω' κ := by
  intro κ
  induction κ with
  | zero => intro _; rfl
  | succ n ih =>
    intro h
    rw [runState_succ, runState_succ, ih (fun j hj => h j (by omega)), h n (by omega)]

/-- the acceptance and stop coins of episode `κ` -/
def isCoin (κ : ℕ) : Coord St A K H → Bool
  | Sum.inr (Sum.inr (Sum.inl (_, _, _, j))) => decide ((j : ℕ) = κ)
  | Sum.inr (Sum.inr (Sum.inr (_, _, _, j))) => decide ((j : ℕ) = κ)
  | _ => false

lemma coordEpisode_of_isCoin (κ : ℕ) (c : Coord St A K H) (h : isCoin κ c = true) :
    coordEpisode c = κ := by
  rcases c with c | c | c | c <;> simp_all [isCoin, coordEpisode]

lemma coins_mix_ne (κ j : ℕ) (hj : j ≠ κ) (ω ω' : Tape St A K H) :
    coins (mixT (fun c => isCoin (St := St) (A := A) (K := K) (H := H) κ c = true) ω ω') j =
      coins ω j := by
  unfold coins
  congr 1
  all_goals (funext k; funext s; funext a; split_ifs <;> simp [mixT, isCoin, hj])

lemma coins_mix_self_act (κ : ℕ) (ω ω' : Tape St A K H) :
    (coins (mixT (fun c => isCoin (St := St) (A := A) (K := K) (H := H) κ c = true) ω ω') κ).act =
      (coins ω κ).act := by
  funext h; unfold coins; dsimp only; split_ifs <;> simp [mixT, isCoin]

lemma coins_mix_self_nxt (κ : ℕ) (ω ω' : Tape St A K H) :
    (coins (mixT (fun c => isCoin (St := St) (A := A) (K := K) (H := H) κ c = true) ω ω') κ).nxt =
      (coins ω κ).nxt := by
  funext h; unfold coins; dsimp only; split_ifs <;> simp [mixT, isCoin]

lemma runState_mix (κ : ℕ) (ω ω' : Tape St A K H) (n : ℕ) (hn : n ≤ κ) :
    runState L P ℓ p (mixT (fun c => isCoin (St := St) (A := A) (K := K) (H := H) κ c = true) ω ω') n =
      runState L P ℓ p ω n :=
  runState_congr L P ℓ p _ _ n (fun j hj => coins_mix_ne κ j (by omega) ω ω')

lemma alg1Policy_mix (κ : ℕ) (ω ω' : Tape St A K H) (n : ℕ) (hn : n ≤ κ) :
    alg1Policy L P ℓ p (mixT (fun c => isCoin (St := St) (A := A) (K := K) (H := H) κ c = true) ω ω') n =
      alg1Policy L P ℓ p ω n := by
  unfold alg1Policy; rw [runState_mix L P ℓ p κ ω ω' n hn]

lemma alg1Traj_mix (κ : ℕ) (ω ω' : Tape St A K H) :
    alg1Traj L P ℓ p (mixT (fun c => isCoin (St := St) (A := A) (K := K) (H := H) κ c = true) ω ω') κ =
      alg1Traj L P ℓ p ω κ := by
  unfold alg1Traj
  rw [alg1Policy_mix L P ℓ p κ ω ω' κ le_rfl, coins_mix_self_act, coins_mix_self_nxt]

end Run

lemma meas_factor {Ω : Type*} (m : MeasurableSpace Ω) {D : Type} [Countable D] (d : Ω → D)
    (hd : ∀ x, MeasurableSet[m] {ω | d ω = x}) (Pr : D → Ω → Prop)
    (hPr : ∀ x, MeasurableSet[m] {ω | Pr x ω}) : MeasurableSet[m] {ω | Pr (d ω) ω} := by
  have : {ω | Pr (d ω) ω} = ⋃ x, ({ω | d ω = x} ∩ {ω | Pr x ω}) := by
    ext ω; simp only [mem_setOf_eq, mem_iUnion, mem_inter_iff]
    exact ⟨fun h => ⟨d ω, rfl, h⟩, fun ⟨x, hx, h⟩ => hx ▸ h⟩
  rw [this]; exact MeasurableSet.iUnion (fun x => (hd x).inter (hPr x))

lemma measf_factor {Ω : Type*} (m : MeasurableSpace Ω) {D : Type} [Countable D] (d : Ω → D)
    (hd : ∀ x, MeasurableSet[m] {ω | d ω = x}) (G : D → Ω → ℝ)
    (hG : ∀ x, Measurable[m] (G x)) : Measurable[m] (fun ω => G (d ω) ω) := by
  intro T hT
  exact meas_factor m d hd (fun x ω => G x ω ∈ T) (fun x => hG x hT)

section Meas
variable {St A : Type} [Fintype St] [DecidableEq St] [Fintype A] [Nonempty A] {H K : ℕ}
  (L : LayeredSpace St H) (P : St → A → St → ℝ) (hP : IsTransition L P)
  (ℓ : ℕ → St → A → ℝ) (p : AlgParams)

include hP in
/-- predicates of the state at the start of episode `κ` are `tapeFilt κ`-measurable, also jointly with
an extra `m`-measurable dependence -/
lemma state_meas (m : MeasurableSpace (Tape St A K H)) (κ : ℕ) (hm : tapeFilt St A K H κ ≤ m)
    (Pr : AlgState St A → Tape St A K H → Prop) (hPr : ∀ x, MeasurableSet[m] {ω | Pr x ω}) :
    MeasurableSet[m] {ω | Pr (runState L P ℓ p ω κ) ω} := by
  obtain ⟨D, hD, d, Φ, hfib, heq⟩ := (Infra.tape_measurability (K := K) L P hP ℓ p).2.2.1 κ
  have : {ω | Pr (runState L P ℓ p ω κ) ω} = {ω | Pr (Φ (d ω)) ω} := by
    ext ω; simp [heq ω]
  rw [this]
  exact meas_factor m d (fun x => hm _ (hfib x)) (fun x ω => Pr (Φ x) ω) (fun x => hPr (Φ x))

include hP in
lemma state_measf (m : MeasurableSpace (Tape St A K H)) (κ : ℕ) (hm : tapeFilt St A K H κ ≤ m)
    (G : AlgState St A → Tape St A K H → ℝ) (hG : ∀ x, Measurable[m] (G x)) :
    Measurable[m] (fun ω => G (runState L P ℓ p ω κ) ω) := by
  intro T hT
  exact state_meas L P hP ℓ p m κ hm (fun x ω => G x ω ∈ T) (fun x => hG x hT)

include hP ℓ p in
lemma tapeFilt_le (κ : ℕ) : tapeFilt St A K H κ ≤ (inferInstance : MeasurableSpace (Tape St A K H)) :=
  (Infra.tape_measurability (K := K) L P hP ℓ p).1 κ

include hP in
lemma traj_comap_le (κ : ℕ) :
    MeasurableSpace.comap (alg1Traj L P ℓ p · κ) (⊤ : MeasurableSpace (ℕ → St × A)) ≤
      (inferInstance : MeasurableSpace (Tape St A K H)) := by
  rintro s ⟨T, -, rfl⟩
  have : (fun ω : Tape St A K H => alg1Traj L P ℓ p ω κ) ⁻¹' T =
      {ω | (runState L P ℓ p ω (κ + 1)).traj κ ∈ T} := by
    ext ω; simp [traj_self]
  rw [this]
  exact state_meas L P hP ℓ p _ (κ + 1) (tapeFilt_le L P hP ℓ p (κ + 1))
    (fun x _ => x.traj κ ∈ T) (fun _ => MeasurableSet.const _)

/-- the projection that freezes the coins of episode `κ` -/
def projκ (κ : ℕ) (ω : Tape St A K H) : Tape St A K H :=
  mixT (fun c => isCoin (St := St) (A := A) (K := K) (H := H) κ c = true) ω (fun _ => 0)

lemma measurable_projκ (κ : ℕ) : Measurable (projκ (St := St) (A := A) (K := K) (H := H) κ) :=
  (measurable_mixT _).comp (measurable_id.prodMk measurable_const)

lemma projκ_mix (κ : ℕ) (ω ω' : Tape St A K H) :
    projκ κ (mixT (fun c => isCoin (St := St) (A := A) (K := K) (H := H) κ c = true) ω ω') =
      projκ κ ω := by
  funext c; unfold projκ mixT; split_ifs <;> rfl

include hP in
lemma calG_le_comap (κ : ℕ) :
    tapeFilt St A K H κ ⊔ MeasurableSpace.comap (alg1Traj L P ℓ p · κ) (⊤ : MeasurableSpace (ℕ → St × A))
      ≤ MeasurableSpace.comap (projκ (St := St) (A := A) (K := K) (H := H) κ) inferInstance := by
  refine sup_le ?_ ?_
  · refine iSup₂_le (fun c hc => ?_)
    have hfc : (fun ω : Tape St A K H => ω c) = (fun ω => ω c) ∘ projκ κ := by
      funext ω
      have : isCoin κ c = false := by
        by_contra h
        simp only [Bool.not_eq_false] at h
        have := coordEpisode_of_isCoin κ c h; omega
      simp [projκ, mixT, this]
    rw [hfc, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_apply c).comap_le
  · have hfc : (fun ω : Tape St A K H => alg1Traj L P ℓ p ω κ) =
        (fun ω : Tape St A K H => alg1Traj L P ℓ p ω κ) ∘ projκ κ := by
      funext ω; simp [projκ, alg1Traj_mix]
    rw [hfc, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (traj_comap_le L P hP ℓ p κ)

include hP in
lemma calG_le (κ : ℕ) :
    tapeFilt St A K H κ ⊔ MeasurableSpace.comap (alg1Traj L P ℓ p · κ) (⊤ : MeasurableSpace (ℕ → St × A))
      ≤ (inferInstance : MeasurableSpace (Tape St A K H)) :=
  (calG_le_comap L P hP ℓ p κ).trans (measurable_projκ κ).comap_le

include hP in
lemma calG_sat (κ : ℕ) (s : Set (Tape St A K H))
    (hs : MeasurableSet[tapeFilt St A K H κ ⊔
      MeasurableSpace.comap (alg1Traj L P ℓ p · κ) (⊤ : MeasurableSpace (ℕ → St × A))] s)
    (ω ω' : Tape St A K H) :
    mixT (fun c => isCoin (St := St) (A := A) (K := K) (H := H) κ c = true) ω ω' ∈ s ↔ ω ∈ s := by
  obtain ⟨T, -, rfl⟩ := calG_le_comap L P hP ℓ p κ s hs
  simp only [mem_preimage, projκ_mix]

end Meas

end IntroDelayAMDP.Aux.A6


open MeasureTheory Set
open scoped unitInterval
open Classical

namespace IntroDelayAMDP.Aux.A6

instance tape_prob (St A : Type) [Fintype St] [Fintype A] (K H : ℕ) :
    IsProbabilityMeasure (tapeMeasure St A K H) := by
  unfold tapeMeasure; infer_instance

/-! ### Two independent uniform coins -/

/-- indicator of `u < m` on the unit interval -/
noncomputable def indLt (m : ℝ) (u : I) : ℝ := if (u : ℝ) < m then 1 else 0

lemma measurable_indLt (m : ℝ) : Measurable (indLt m) :=
  Measurable.ite (measurableSet_lt measurable_subtype_coe measurable_const)
    measurable_const measurable_const

lemma integral_indLt (m : ℝ) (h0 : 0 ≤ m) (h1 : m ≤ 1) :
    ∫ u : I, indLt m u = m := by
  have hs : MeasurableSet {u : I | (u : ℝ) < m} :=
    measurableSet_lt measurable_subtype_coe measurable_const
  have : indLt m = {u : I | (u : ℝ) < m}.indicator 1 := by
    funext u; simp [indLt, Set.indicator_apply]
  rw [this, integral_indicator_one hs, measureReal_def, volume_lt m h0 h1, ENNReal.toReal_ofReal h0]

/-- the outcome indicator of the "success or stop" event with acceptance threshold `m`,
stop threshold `γ`, and side condition `T` -/
noncomputable def cfun (m γ : ℝ) (T : Prop) (b : Bool) (u v : I) : ℝ :=
  if ((((u : ℝ) < m ∧ T) ∨ (¬ ((u : ℝ) < m ∧ T) ∧ (v : ℝ) < γ)) ↔ b = true) then 1 else 0

noncomputable def Fc (m γ : ℝ) (T : Prop) (x : I × I) : ℝ :=
  (if T then 1 else 0) * indLt m x.1 + (1 - (if T then 1 else 0) * indLt m x.1) * indLt γ x.2

lemma cfun_eq (m γ : ℝ) (T : Prop) (b : Bool) (x : I × I) :
    cfun m γ T b x.1 x.2 = if b = true then Fc m γ T x else 1 - Fc m γ T x := by
  unfold cfun Fc indLt
  by_cases hT : T <;> by_cases hu : ((x.1 : I) : ℝ) < m <;> by_cases hv : ((x.2 : I) : ℝ) < γ <;>
    cases b <;> simp [hT, hu, hv]

lemma measurable_Fc (m γ : ℝ) (T : Prop) : Measurable (Fc m γ T) := by
  have h1 : Measurable (fun x : I × I => indLt m x.1) := (measurable_indLt m).comp measurable_fst
  have h2 : Measurable (fun x : I × I => indLt γ x.2) := (measurable_indLt γ).comp measurable_snd
  exact (h1.const_mul _).add (((h1.const_mul _).const_sub 1).mul h2)

lemma measurable_cfun (m γ : ℝ) (T : Prop) (b : Bool) :
    Measurable (fun x : I × I => cfun m γ T b x.1 x.2) := by
  have : (fun x : I × I => cfun m γ T b x.1 x.2) =
      fun x => if b = true then Fc m γ T x else 1 - Fc m γ T x := funext (cfun_eq m γ T b)
  rw [this]
  exact Measurable.ite (MeasurableSet.const _) (measurable_Fc m γ T)
    (measurable_const.sub (measurable_Fc m γ T))

lemma abs_cfun_le (m γ : ℝ) (T : Prop) (b : Bool) (u v : I) : |cfun m γ T b u v| ≤ 1 := by
  unfold cfun; split_ifs <;> norm_num

lemma integral_cfun (m γ : ℝ) (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (T : Prop) (b : Bool) :
    ∫ x : I × I, cfun m γ T b x.1 x.2 ∂((volume : Measure I).prod volume) =
      if b = true then γ + (1 - γ) * ((if T then 1 else 0) * m)
      else 1 - (γ + (1 - γ) * ((if T then 1 else 0) * m)) := by
  set μ2 := (volume : Measure I).prod (volume : Measure I)
  have hint : ∀ f : I × I → ℝ, Measurable f → (∀ x, |f x| ≤ 1) → Integrable f μ2 := by
    intro f hf hb
    exact Integrable.of_bound (C := 1) hf.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun x => by simpa [Real.norm_eq_abs] using hb x))
  have hb01 : ∀ (c : ℝ) (u : I), |indLt c u| ≤ 1 := by
    intro c u; unfold indLt; split_ifs <;> norm_num
  have hT01 : |(if T then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
  have h1m : Measurable (fun x : I × I => indLt m x.1) := (measurable_indLt m).comp measurable_fst
  have h2m : Measurable (fun x : I × I => indLt γ x.2) := (measurable_indLt γ).comp measurable_snd
  have hA : ∫ x : I × I, indLt m x.1 * indLt γ x.2 ∂μ2 = m * γ := by
    rw [integral_prod_mul, integral_indLt m hm0 hm1, integral_indLt γ hγ0 hγ1]
  have hA1 : ∫ x : I × I, indLt m x.1 * 1 ∂μ2 = m := by
    have h := integral_prod_mul (μ := (volume : Measure I)) (ν := (volume : Measure I))
      (indLt m) (fun _ => (1 : ℝ))
    beta_reduce at h
    rw [h, integral_indLt m hm0 hm1]; simp
  have hA2 : ∫ x : I × I, 1 * indLt γ x.2 ∂μ2 = γ := by
    have h := integral_prod_mul (μ := (volume : Measure I)) (ν := (volume : Measure I))
      (fun _ => (1 : ℝ)) (indLt γ)
    beta_reduce at h
    rw [h, integral_indLt γ hγ0 hγ1]; simp
  have hFeq : Fc m γ T = fun x => (if T then (1 : ℝ) else 0) * (indLt m x.1 * 1)
      + 1 * indLt γ x.2 - (if T then (1 : ℝ) else 0) * (indLt m x.1 * indLt γ x.2) := by
    funext x; simp only [Fc]; ring
  have hi1 : Integrable (fun x : I × I => indLt m x.1 * 1) μ2 :=
    hint _ (by simpa using h1m) (fun x => by simpa using hb01 m x.1)
  have hi2 : Integrable (fun x : I × I => 1 * indLt γ x.2) μ2 :=
    hint _ (by simpa using h2m) (fun x => by simpa using hb01 γ x.2)
  have hi3 : Integrable (fun x : I × I => indLt m x.1 * indLt γ x.2) μ2 :=
    hint _ (h1m.mul h2m) (fun x => by
      rw [abs_mul]; nlinarith [hb01 m x.1, hb01 γ x.2, abs_nonneg (indLt m x.1),
        abs_nonneg (indLt γ x.2)])
  have hF : ∫ x, Fc m γ T x ∂μ2 = γ + (1 - γ) * ((if T then 1 else 0) * m) := by
    rw [hFeq]
    rw [integral_sub, integral_add, integral_const_mul, hA1, hA2, integral_const_mul, hA]
    · ring
    all_goals (first | exact hi2 | exact hi1.const_mul _ | exact hi3.const_mul _ | exact (hi1.const_mul _).add hi2)
  have hFi : Integrable (Fc m γ T) μ2 := by
    rw [hFeq]; exact ((hi1.const_mul _).add hi2).sub (hi3.const_mul _)
  have : (fun x : I × I => cfun m γ T b x.1 x.2) =
      fun x => if b = true then Fc m γ T x else 1 - Fc m γ T x := funext (cfun_eq m γ T b)
  rw [this]
  cases b
  · simp only [Bool.false_eq_true, if_false]
    rw [integral_sub (integrable_const 1) hFi, hF]
    simp
  · simp only [if_true]
    exact hF

lemma exp_quarter_lt_two : Real.exp (1 / 4) < 2 := by
  have h := Real.exp_one_lt_d9
  have h4 : Real.exp (1 / 4) ^ 4 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; norm_num
  by_contra hc
  push Not at hc
  have : (2 : ℝ) ^ 4 ≤ Real.exp (1 / 4) ^ 4 := pow_le_pow_left₀ (by norm_num) hc 4
  rw [h4] at this
  norm_num at this h
  linarith

/-! ### The parameters -/

lemma params (C : ℝ) (hC : 100 ≤ C) (S A H K : ℕ) (hS : 1 ≤ S) (hA : 1 ≤ A) (hH : 1 ≤ H)
    (hK : 1 ≤ K) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    0 ≤ (tabParams C 0 S A H K δ).nu ∧ 1 ≤ (tabParams C 0 S A H K δ).M ∧
      0 ≤ (tabParams C 0 S A H K δ).gamma ∧ (tabParams C 0 S A H K δ).gamma ≤ 1 := by
  set p := tabParams C 0 S A H K δ with hpdef
  have hiota : p.iota = 2 * Real.log (C * S * A * H * K / δ) := rfl
  have hnu : p.nu = 10 * p.iota ^ 2 := rfl
  have heta : p.eta = min (1 / (C ^ 3 * (H : ℝ) ^ 2 * (p.nu + H) * (p.iota + ((0 : ℕ) : ℝ))))
      (Real.sqrt ((H * Real.log A + p.iota ^ 3) / ((H : ℝ) ^ 3 * (p.nu + H) * p.iota * S * A * K))) :=
    rfl
  have hgamma : p.gamma = p.eta * (H : ℝ) ^ 2 := rfl
  have htheta : p.theta = C ^ 2 * p.eta * (H : ℝ) ^ 2 * (p.nu + H) * p.iota := rfl
  have hMdef : p.M = Nat.ceil (4 * p.iota / p.theta) := rfl
  have hS' : (1 : ℝ) ≤ S := by exact_mod_cast hS
  have hA' : (1 : ℝ) ≤ A := by exact_mod_cast hA
  have hH' : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hprod : C ≤ C * S * A * H * K := by
    have h1 : C ≤ C * S := le_mul_of_one_le_right (by linarith) hS'
    have h2 : C * S ≤ C * S * A := le_mul_of_one_le_right (by nlinarith) hA'
    have h3 : C * S * A ≤ C * S * A * H := le_mul_of_one_le_right (by nlinarith) hH'
    have h4 : C * S * A * H ≤ C * S * A * H * K := le_mul_of_one_le_right (by nlinarith) hK'
    linarith
  have hx : (100 : ℝ) ≤ C * S * A * H * K / δ := by
    rw [le_div_iff₀ hδ0]; nlinarith
  have hlog : 1 ≤ Real.log (C * S * A * H * K / δ) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9; linarith
  have hι : 1 ≤ p.iota := by rw [hiota]; linarith
  have hν : 0 ≤ p.nu := by rw [hnu]; positivity
  have hC0 : 0 < C := by linarith
  have hx1 : 0 < 1 / (C ^ 3 * (H : ℝ) ^ 2 * (p.nu + H) * (p.iota + ((0 : ℕ) : ℝ))) := by
    have : 0 < p.iota := by linarith
    have : 0 < (H : ℝ) := by linarith
    positivity
  have hlogA : 0 ≤ Real.log A := Real.log_nonneg hA'
  have hx2 : 0 < Real.sqrt ((H * Real.log A + p.iota ^ 3) /
      ((H : ℝ) ^ 3 * (p.nu + H) * p.iota * S * A * K)) := by
    apply Real.sqrt_pos.2
    have : 0 < p.iota := by linarith
    have : 0 < (H : ℝ) := by linarith
    have : 0 < (S : ℝ) := by linarith
    have : 0 < (A : ℝ) := by linarith
    have : 0 < (K : ℝ) := by linarith
    positivity
  have hη : 0 < p.eta := by rw [heta]; exact lt_min hx1 hx2
  have hηle : p.eta ≤ 1 / (C ^ 3 * (H : ℝ) ^ 2 * (p.nu + H) * (p.iota + ((0 : ℕ) : ℝ))) := by
    rw [heta]; exact min_le_left _ _
  refine ⟨hν, ?_, ?_, ?_⟩
  · rw [hMdef]
    apply Nat.one_le_iff_ne_zero.2
    apply Nat.pos_iff_ne_zero.1
    apply Nat.ceil_pos.2
    have : 0 < p.theta := by
      rw [htheta]
      have : 0 < p.iota := by linarith
      have : 0 < (H : ℝ) := by linarith
      positivity
    have : 0 < p.iota := by linarith
    positivity
  · rw [hgamma]; positivity
  · rw [hgamma]
    have hH0 : 0 < (H : ℝ) := by linarith
    have hden : 1 ≤ C ^ 3 * (p.nu + H) * p.iota := by
      have : 1 ≤ C ^ 3 := one_le_pow₀ (by linarith)
      have : 1 ≤ p.nu + H := by linarith
      have h1 : 1 ≤ C ^ 3 * (p.nu + H) := by nlinarith
      nlinarith
    calc p.eta * (H : ℝ) ^ 2
        ≤ 1 / (C ^ 3 * (H : ℝ) ^ 2 * (p.nu + H) * (p.iota + ((0 : ℕ) : ℝ))) * (H : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right hηle (by positivity)
      _ = 1 / (C ^ 3 * (p.nu + H) * p.iota) := by
          push_cast; rw [add_zero]; field_simp
      _ ≤ 1 := by rw [div_le_one (by linarith)]; exact hden

end IntroDelayAMDP.Aux.A6


open MeasureTheory Set
open scoped unitInterval
open Classical

namespace IntroDelayAMDP.Aux.A6

section Parts
variable {St A : Type} [Fintype St] [DecidableEq St] [Fintype A] [Nonempty A] {H K : ℕ}
  (L : LayeredSpace St H) (P : St → A → St → ℝ) (hP : IsTransition L P)
  (ℓ : ℕ → St → A → ℝ) (p : AlgParams)

/-- the conclusion of Lemma A.5 with `dbar = 0` -/
def A5Hyp (K : ℕ) : Prop :=
  ∀ ω : Tape St A K H, ∀ k κ : ℕ, k < K → κ < K → ((k : ℤ) - κ).natAbs ≤ p.M + 2 * 0 →
    ∀ h < H, ∀ t : Fin (h + 1) → St × A,
      Real.exp (-(1 / 4)) ≤ ∏ i, alg1Policy L P ℓ p ω k (t i).1 (t i).2 /
          alg1Policy L P ℓ p ω κ (t i).1 (t i).2 ∧
        ∏ i, alg1Policy L P ℓ p ω k (t i).1 (t i).2 / alg1Policy L P ℓ p ω κ (t i).1 (t i).2 ≤
          Real.exp (1 / 4)

lemma acc_bd (hM : 1 ≤ p.M) (hν : 0 ≤ p.nu) (hA5 : A5Hyp L P ℓ p K) (κ : ℕ) (hκ : κ < K)
    (k : ℕ) (s : St) (a : A) (ω : Tape St A K H) (hω : (runState L P ℓ p ω κ).active k s a)
    (t : Fin (L.layer s + 1) → St × A) :
    k < κ ∧ 0 ≤ accProb (alg1Policy L P ℓ p ω k) (alg1Policy L P ℓ p ω κ) t ∧
      accProb (alg1Policy L P ℓ p ω k) (alg1Policy L P ℓ p ω κ) t ≤ Real.exp (1 / 4) / 2 := by
  obtain ⟨h1, h2, -⟩ := (Infra.run_invariants L P ℓ p hM hν ω).1 κ k s a hω
  have hb := hA5 ω k κ (by omega) hκ (by omega) (L.layer s) (L.layer_lt s) t
  have he := Real.exp_pos (-(1 / 4))
  refine ⟨h1, ?_, ?_⟩ <;> unfold accProb <;> nlinarith [hb.1, hb.2]

omit [Fintype St] [DecidableEq St] in
lemma expPolicy_pos' (η : ℝ) (G : St → A → ℝ) (s : St) (a : A) : 0 < expPolicy η G s a :=
  div_pos (Real.exp_pos _) (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty)

omit [Fintype St] [DecidableEq St] in
lemma expPolicy_isPolicy' (η : ℝ) (G : St → A → ℝ) : IsPolicy (expPolicy η G) := by
  intro s
  have hpos : 0 < ∑ a', Real.exp (-η * G s a') :=
    Finset.sum_pos (fun a _ => Real.exp_pos _) Finset.univ_nonempty
  refine ⟨fun a => div_nonneg (Real.exp_pos _).le hpos.le, ?_⟩
  unfold expPolicy
  rw [← Finset.sum_div, div_self hpos.ne']

omit [Fintype St] [Fintype A] [Nonempty A] in
lemma traj_acc {h : ℕ} (πk πκ : St → A → ℝ) (hpos : ∀ s a, 0 < πκ s a)
    (t : Fin (h + 1) → St × A) :
    trajProb L P πκ t * accProb πk πκ t = (1 / 2) * trajProb L P πk t := by
  unfold accProb trajProb
  have : (∏ i, πk (t i).1 (t i).2 / πκ (t i).1 (t i).2) * ∏ i, πκ (t i).1 (t i).2 =
      ∏ i, πk (t i).1 (t i).2 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun i _ => div_mul_cancel₀ _ (hpos _ _).ne')
  calc _ = 1 / 2 * ((if (t 0).1 = L.s0 then 1 else 0) *
          (∏ i : Fin h, P (t i.castSucc).1 (t i.castSucc).2 (t i.succ).1)) *
          ((∏ i, πk (t i).1 (t i).2 / πκ (t i).1 (t i).2) * ∏ i, πκ (t i).1 (t i).2) := by ring
    _ = _ := by rw [this]; ring

include hP in
lemma part2 (hM : 1 ≤ p.M) (hν : 0 ≤ p.nu) (hA5 : A5Hyp L P ℓ p K) (κ : ℕ) (hκ : κ < K)
    (k : ℕ) (s : St) (a : A) :
    (tapeMeasure St A K H)[{ω | (runState L P ℓ p ω κ).active k s a}.indicator
        (fun ω => (if alg1Traj L P ℓ p ω κ (L.layer s) = (s, a) then 1 else 0) *
          accProb (alg1Policy L P ℓ p ω k) (alg1Policy L P ℓ p ω κ)
            (fun i : Fin (L.layer s + 1) => alg1Traj L P ℓ p ω κ i)) | tapeFilt St A K H κ]
      =ᵐ[tapeMeasure St A K H] {ω | (runState L P ℓ p ω κ).active k s a}.indicator
        (fun ω => occ L P (alg1Policy L P ℓ p ω k) s a / 2) := by
  have hh : L.layer s < H := L.layer_lt s
  let G : AlgState St A → (Fin (L.layer s + 1) → St × A) → ℝ := fun x t =>
    if x.active k s a then (if t (Fin.last (L.layer s)) = (s, a) then 1 else 0) *
      accProb (x.pol k) (expPolicy p.eta x.cumG) t else 0
  let f : Tape St A K H → (Fin (L.layer s + 1) → St × A) → ℝ :=
    fun ω t => G (runState L P ℓ p ω κ) t
  have hfω : ∀ ω t, (runState L P ℓ p ω κ).active k s a → f ω t =
      (if t (Fin.last (L.layer s)) = (s, a) then 1 else 0) *
        accProb (alg1Policy L P ℓ p ω k) (alg1Policy L P ℓ p ω κ) t := by
    intro ω t hω
    have hk := (acc_bd L P ℓ p hM hν hA5 κ hκ k s a ω hω t).1
    simp only [f, G, if_pos hω]
    rw [pol_eq L P ℓ p ω κ k hk]; rfl
  have hf0 : ∀ ω t, ¬ (runState L P ℓ p ω κ).active k s a → f ω t = 0 := by
    intro ω t hω; simp only [f, G, if_neg hω]
  have hfm : ∀ t, Measurable[tapeFilt St A K H κ] (fun ω => f ω t) := fun t =>
    state_measf L P hP ℓ p _ κ le_rfl (fun x _ => G x t) (fun x => measurable_const)
  have hfb : ∃ B : ℝ, ∀ ω t, |f ω t| ≤ B := by
    refine ⟨1, fun ω t => ?_⟩
    by_cases hω : (runState L P ℓ p ω κ).active k s a
    · rw [hfω ω t hω]
      obtain ⟨-, h0, h1⟩ := acc_bd L P ℓ p hM hν hA5 κ hκ k s a ω hω t
      have := exp_quarter_lt_two
      split_ifs <;> rw [abs_le] <;> constructor <;> nlinarith
    · rw [hf0 ω t hω]; simp
  have hcongr : {ω | (runState L P ℓ p ω κ).active k s a}.indicator
      (fun ω => (if alg1Traj L P ℓ p ω κ (L.layer s) = (s, a) then 1 else 0) *
          accProb (alg1Policy L P ℓ p ω k) (alg1Policy L P ℓ p ω κ)
            (fun i : Fin (L.layer s + 1) => alg1Traj L P ℓ p ω κ i)) =
      fun ω => f ω (fun i => alg1Traj L P ℓ p ω κ i) := by
    funext ω
    by_cases hω : (runState L P ℓ p ω κ).active k s a
    · rw [indicator_of_mem (show ω ∈ {ω | (runState L P ℓ p ω κ).active k s a} from hω),
        hfω ω (fun i => alg1Traj L P ℓ p ω κ i) hω]
      simp [Fin.val_last]
    · rw [indicator_of_notMem (show ω ∉ {ω | (runState L P ℓ p ω κ).active k s a} from hω),
        hf0 ω (fun i => alg1Traj L P ℓ p ω κ i) hω]
  rw [hcongr]
  refine (Infra.traj_condExp L P hP ℓ p κ hκ (L.layer s) hh f hfm hfb).trans
    (Filter.Eventually.of_forall (fun ω => ?_))
  by_cases hω : (runState L P ℓ p ω κ).active k s a
  · rw [indicator_of_mem (show ω ∈ {ω | (runState L P ℓ p ω κ).active k s a} from hω)]
    simp only [hfω ω _ hω]
    have hsum := (Infra.trajProb_sums L P hP (alg1Policy L P ℓ p ω k)
      (expPolicy_isPolicy' _ _)).2.1 (L.layer s) hh s a rfl
    calc ∑ t, trajProb L P (alg1Policy L P ℓ p ω κ) t *
          ((if t (Fin.last (L.layer s)) = (s, a) then 1 else 0) *
            accProb (alg1Policy L P ℓ p ω k) (alg1Policy L P ℓ p ω κ) t)
        = ∑ t : Fin (L.layer s + 1) → St × A, (1 / 2) * (trajProb L P (alg1Policy L P ℓ p ω k) t *
            (if t (Fin.last (L.layer s)) = (s, a) then 1 else 0)) := by
          refine Finset.sum_congr rfl (fun t _ => ?_)
          have := traj_acc L P (alg1Policy L P ℓ p ω k) (alg1Policy L P ℓ p ω κ)
            (fun s a => expPolicy_pos' _ _ s a) t
          linear_combination (if t (Fin.last (L.layer s)) = (s, a) then (1 : ℝ) else 0) * this
      _ = occ L P (alg1Policy L P ℓ p ω k) s a / 2 := by
          rw [← Finset.mul_sum, hsum]; ring
  · rw [indicator_of_notMem (show ω ∉ {ω | (runState L P ℓ p ω κ).active k s a} from hω)]
    simp [hf0 ω _ hω]

set_option warn.classDefReducibility false in
/-- the σ-algebra generated by the past episodes and the trajectory of episode `κ` -/
noncomputable def calG (κ : ℕ) : MeasurableSpace (Tape St A K H) :=
  tapeFilt St A K H κ ⊔
    MeasurableSpace.comap (fun ω => alg1Traj L P ℓ p ω κ) (⊤ : MeasurableSpace (ℕ → St × A))

/-- coordinate of the acceptance coin of estimate `i` in episode `κ` -/
def accC (κ : ℕ) (hκ : κ < K) (i : ℕ × St × A) : Coord St A K H :=
  Sum.inr (Sum.inr (Sum.inl (⟨min i.1 (K - 1), by omega⟩, i.2.1, i.2.2, ⟨κ, hκ⟩)))

/-- coordinate of the stop coin of estimate `i` in episode `κ` -/
def stopC (κ : ℕ) (hκ : κ < K) (i : ℕ × St × A) : Coord St A K H :=
  Sum.inr (Sum.inr (Sum.inr (⟨min i.1 (K - 1), by omega⟩, i.2.1, i.2.2, ⟨κ, hκ⟩)))

omit [DecidableEq St] [Nonempty A] [Fintype St] [Fintype A] in
lemma coins_acc_mix (κ : ℕ) (hκ : κ < K) (ω ω' : Tape St A K H) (k : ℕ) (hk : k < K) (s : St) (a : A) :
    (coins (mixT (fun c => isCoin (St := St) (A := A) (K := K) (H := H) κ c = true) ω ω') κ).acc
      k s a = (ω' (accC κ hκ (k, s, a)) : ℝ) := by
  have hc : accC (H := H) κ hκ (k, s, a) = Sum.inr (Sum.inr (Sum.inl (⟨k, hk⟩, s, a, ⟨κ, hκ⟩))) := by
    simp only [accC, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq, Fin.mk.injEq, and_true]
    omega
  unfold coins
  simp only
  rw [dif_pos ⟨hk, hκ⟩, hc]
  simp [mixT, isCoin]

omit [DecidableEq St] [Nonempty A] [Fintype St] [Fintype A] in
lemma coins_stop_mix (κ : ℕ) (hκ : κ < K) (ω ω' : Tape St A K H) (k : ℕ) (hk : k < K) (s : St) (a : A) :
    (coins (mixT (fun c => isCoin (St := St) (A := A) (K := K) (H := H) κ c = true) ω ω') κ).stop
      k s a = (ω' (stopC κ hκ (k, s, a)) : ℝ) := by
  have hc : stopC (H := H) κ hκ (k, s, a) = Sum.inr (Sum.inr (Sum.inr (⟨k, hk⟩, s, a, ⟨κ, hκ⟩))) := by
    simp only [stopC, Sum.inr.injEq, Prod.mk.injEq, Fin.mk.injEq, and_true]
    omega
  unfold coins
  simp only
  rw [dif_pos ⟨hk, hκ⟩, hc]
  simp [mixT, isCoin]

include hP in
lemma part3 (hM : 1 ≤ p.M) (hν : 0 ≤ p.nu) (hA5 : A5Hyp L P ℓ p K) (hγ0 : 0 ≤ p.gamma)
    (hγ1 : p.gamma ≤ 1) (κ : ℕ) (hκ : κ < K)
    (J : Finset (ℕ × St × A)) (b : ℕ × St × A → Bool) :
    (tapeMeasure St A K H)[(⋂ i ∈ J, {ω | (runState L P ℓ p ω κ).active i.1 i.2.1 i.2.2}).indicator
        (fun ω => ∏ i ∈ J,
          if (alg1Ind L P ℓ p ω i.1 κ i.2.1 i.2.2 ↔ b i = true) then (1 : ℝ) else 0) |
        tapeFilt St A K H κ ⊔
          MeasurableSpace.comap (fun ω => alg1Traj L P ℓ p ω κ) (⊤ : MeasurableSpace (ℕ → St × A))]
      =ᵐ[tapeMeasure St A K H]
        (⋂ i ∈ J, {ω | (runState L P ℓ p ω κ).active i.1 i.2.1 i.2.2}).indicator (fun ω => ∏ i ∈ J,
          if b i = true then p.gamma + (1 - p.gamma) *
              ((if alg1Traj L P ℓ p ω κ (L.layer i.2.1) = (i.2.1, i.2.2) then 1 else 0) *
                accProb (alg1Policy L P ℓ p ω i.1) (alg1Policy L P ℓ p ω κ)
                  (fun j : Fin (L.layer i.2.1 + 1) => alg1Traj L P ℓ p ω κ j))
          else 1 - (p.gamma + (1 - p.gamma) *
              ((if alg1Traj L P ℓ p ω κ (L.layer i.2.1) = (i.2.1, i.2.2) then 1 else 0) *
                accProb (alg1Policy L P ℓ p ω i.1) (alg1Policy L P ℓ p ω κ)
                  (fun j : Fin (L.layer i.2.1 + 1) => alg1Traj L P ℓ p ω κ j)))) := by
  change (tapeMeasure St A K H)[_ | calG (K := K) L P ℓ p κ] =ᵐ[tapeMeasure St A K H] _
  have hG : calG (K := K) L P ℓ p κ ≤ (MeasurableSpace.pi : MeasurableSpace (Tape St A K H)) :=
    calG_le L P hP ℓ p κ
  have hEeq : (⋂ i ∈ J, {ω : Tape St A K H | (runState L P ℓ p ω κ).active i.1 i.2.1 i.2.2}) =
      {ω | ∀ i ∈ J, (runState L P ℓ p ω κ).active i.1 i.2.1 i.2.2} := by
    ext ω; simp [mem_iInter₂]
  rw [hEeq]
  set E := {ω : Tape St A K H | ∀ i ∈ J, (runState L P ℓ p ω κ).active i.1 i.2.1 i.2.2} with hEdef
  -- the integrand and the claimed conditional expectation
  set g : Tape St A K H → ℝ := E.indicator (fun ω => ∏ i ∈ J,
    if (alg1Ind L P ℓ p ω i.1 κ i.2.1 i.2.2 ↔ b i = true) then (1 : ℝ) else 0) with hgdef
  set q : Tape St A K H → ℕ × St × A → ℝ := fun ω i => p.gamma + (1 - p.gamma) *
    ((if alg1Traj L P ℓ p ω κ (L.layer i.2.1) = (i.2.1, i.2.2) then 1 else 0) *
      accProb (alg1Policy L P ℓ p ω i.1) (alg1Policy L P ℓ p ω κ)
        (fun j : Fin (L.layer i.2.1 + 1) => alg1Traj L P ℓ p ω κ j)) with hqdef
  set hf : Tape St A K H → ℝ := E.indicator (fun ω => ∏ i ∈ J,
    if b i = true then q ω i else 1 - q ω i) with hfdef
  -- measurability
  have hEm : ∀ m : MeasurableSpace (Tape St A K H), tapeFilt St A K H κ ≤ m → MeasurableSet[m] E :=
    fun m hm => state_meas L P hP ℓ p m κ hm
      (fun x _ => ∀ i ∈ J, x.active i.1 i.2.1 i.2.2) (fun _ => MeasurableSet.const _)
  have hgm : Measurable g := by
    refine Measurable.indicator ?_ (hEm _ (tapeFilt_le L P hP ℓ p κ))
    refine Finset.measurable_prod J (fun i _ => ?_)
    exact state_measf L P hP ℓ p _ K (tapeFilt_le L P hP ℓ p K)
      (fun x _ => if (x.ind i.1 κ i.2.1 i.2.2 ↔ b i = true) then (1 : ℝ) else 0)
      (fun _ => measurable_const)
  have hgb : ∀ ω, |g ω| ≤ 1 := by
    intro ω
    simp only [hgdef, Set.indicator]
    split_ifs
    · rw [abs_of_nonneg (Finset.prod_nonneg (fun i _ => by split_ifs <;> norm_num))]
      exact Finset.prod_le_one (fun i _ => by split_ifs <;> norm_num)
        (fun i _ => by split_ifs <;> norm_num)
    · simp
  have hgint : Integrable g (tapeMeasure St A K H) :=
    Integrable.of_bound (C := 1) hgm.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun ω => by simpa [Real.norm_eq_abs] using hgb ω))
  have htrm : ∀ F : (ℕ → St × A) → ℝ, Measurable[calG (K := K) L P ℓ p κ] (fun ω => F (alg1Traj L P ℓ p ω κ)) := by
    intro F T _
    exact (le_sup_right : MeasurableSpace.comap (fun ω => alg1Traj L P ℓ p ω κ)
      (⊤ : MeasurableSpace (ℕ → St × A)) ≤ calG (K := K) L P ℓ p κ) _ ⟨F ⁻¹' T, MeasurableSpace.measurableSet_top, rfl⟩
  let Hx : AlgState St A → (ℕ → St × A) → ℝ := fun x tr =>
    if (∀ i ∈ J, x.active i.1 i.2.1 i.2.2) then ∏ i ∈ J,
      (if b i = true then p.gamma + (1 - p.gamma) *
        ((if tr (L.layer i.2.1) = (i.2.1, i.2.2) then 1 else 0) *
          accProb (x.pol i.1) (expPolicy p.eta x.cumG) (fun j : Fin (L.layer i.2.1 + 1) => tr j))
      else 1 - (p.gamma + (1 - p.gamma) *
        ((if tr (L.layer i.2.1) = (i.2.1, i.2.2) then 1 else 0) *
          accProb (x.pol i.1) (expPolicy p.eta x.cumG) (fun j : Fin (L.layer i.2.1 + 1) => tr j))))
    else 0
  have hfHx : hf = fun ω => Hx (runState L P ℓ p ω κ) (alg1Traj L P ℓ p ω κ) := by
    funext ω
    by_cases hE : ω ∈ E
    · rw [hfdef, indicator_of_mem hE]
      simp only [Hx, if_pos (show ∀ i ∈ J, (runState L P ℓ p ω κ).active i.1 i.2.1 i.2.2 from hE)]
      refine Finset.prod_congr rfl (fun i hi => ?_)
      have hk := (acc_bd L P ℓ p hM hν hA5 κ hκ i.1 i.2.1 i.2.2 ω (hE i hi)
        (fun j => alg1Traj L P ℓ p ω κ j)).1
      rw [pol_eq L P ℓ p ω κ i.1 hk]
      rfl
    · rw [hfdef, indicator_of_notMem hE]
      simp only [Hx, if_neg (show ¬ ∀ i ∈ J, (runState L P ℓ p ω κ).active i.1 i.2.1 i.2.2 from hE)]
  have hfm : Measurable[calG (K := K) L P ℓ p κ] hf := by
    rw [hfHx]
    exact state_measf L P hP ℓ p (calG (K := K) L P ℓ p κ) κ le_sup_left (fun x ω => Hx x (alg1Traj L P ℓ p ω κ))
      (fun x => htrm (Hx x))
  -- the pointwise computation over the coins of episode `κ`
  have hpt : ∀ ω, ∫ ω', g (mixT (fun c => isCoin (St := St) (A := A) (K := K) (H := H) κ c = true)
      ω ω') ∂(piI (Coord St A K H)) = hf ω := by
    intro ω
    have hEmix : ∀ ω', (mixT (fun c => isCoin (St := St) (A := A) (K := K) (H := H) κ c = true)
        ω ω' ∈ E ↔ ω ∈ E) := by
      intro ω'
      simp only [hEdef, mem_ofPred_eq, runState_mix L P ℓ p κ ω ω' κ le_rfl]
    by_cases hE : ω ∈ E
    · have hk : ∀ i ∈ J, i.1 < κ := fun i hi =>
        (acc_bd L P ℓ p hM hν hA5 κ hκ i.1 i.2.1 i.2.2 ω (hE i hi)
          (fun j => alg1Traj L P ℓ p ω κ j)).1
      set m : ℕ × St × A → ℝ := fun i => min 1 (accProb ((runState L P ℓ p ω κ).pol i.1)
        (alg1Policy L P ℓ p ω κ) (fun j : Fin (L.layer i.2.1 + 1) => alg1Traj L P ℓ p ω κ j))
        with hmdef
      set gg : ℕ × St × A → I → I → ℝ := fun i u v =>
        cfun (m i) p.gamma (alg1Traj L P ℓ p ω κ (L.layer i.2.1) = (i.2.1, i.2.2)) (b i) u v
        with hggdef
      have hstep : ∀ ω', g (mixT (fun c => isCoin (St := St) (A := A) (K := K) (H := H) κ c = true)
          ω ω') = ∏ i ∈ J, gg i (ω' (accC κ hκ i)) (ω' (stopC κ hκ i)) := by
        intro ω'
        rw [hgdef, indicator_of_mem ((hEmix ω').2 hE)]
        refine Finset.prod_congr rfl (fun i hi => ?_)
        have hiK : i.1 < K := by have := hk i hi; omega
        simp only [hggdef, hmdef, cfun]
        rw [ind_eq L P ℓ p _ i.1 κ i.2.1 i.2.2 hκ, runState_mix L P ℓ p κ ω ω' κ le_rfl,
          alg1Policy_mix L P ℓ p κ ω ω' κ le_rfl, alg1Traj_mix L P ℓ p κ ω ω',
          coins_acc_mix κ hκ ω ω' i.1 hiK, coins_stop_mix κ hκ ω ω' i.1 hiK]
        simp only [hE i hi, true_and]
      have hm01 : ∀ i ∈ J, m i = accProb (alg1Policy L P ℓ p ω i.1) (alg1Policy L P ℓ p ω κ)
          (fun j : Fin (L.layer i.2.1 + 1) => alg1Traj L P ℓ p ω κ j) ∧
          0 ≤ m i ∧ m i ≤ 1 := by
        intro i hi
        obtain ⟨hk', h0, h1⟩ := acc_bd L P ℓ p hM hν hA5 κ hκ i.1 i.2.1 i.2.2 ω (hE i hi)
          (fun j => alg1Traj L P ℓ p ω κ j)
        have h2 := exp_quarter_lt_two
        have hle : accProb (alg1Policy L P ℓ p ω i.1) (alg1Policy L P ℓ p ω κ)
          (fun j : Fin (L.layer i.2.1 + 1) => alg1Traj L P ℓ p ω κ j) ≤ 1 := by linarith
        simp only [hmdef]
        rw [pol_eq L P ℓ p ω κ i.1 hk', min_eq_right hle]
        exact ⟨rfl, h0, hle⟩
      have hinj1 : ∀ i ∈ J, ∀ j ∈ J, accC (H := H) κ hκ i = accC κ hκ j → i = j := by
        intro i hi j hj h
        have hi' := hk i hi; have hj' := hk j hj
        simp only [accC, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq, Fin.mk.injEq] at h
        obtain ⟨h1, h2, h3, -⟩ := h
        have : i.1 = j.1 := by omega
        exact Prod.ext this (Prod.ext h2 h3)
      have hinj2 : ∀ i ∈ J, ∀ j ∈ J, stopC (H := H) κ hκ i = stopC κ hκ j → i = j := by
        intro i hi j hj h
        have hi' := hk i hi; have hj' := hk j hj
        simp only [stopC, Sum.inr.injEq, Prod.mk.injEq, Fin.mk.injEq] at h
        obtain ⟨h1, h2, h3, -⟩ := h
        have : i.1 = j.1 := by omega
        exact Prod.ext this (Prod.ext h2 h3)
      have h12 : ∀ i ∈ J, ∀ j ∈ J, accC (H := H) κ hκ i ≠ stopC κ hκ j := by
        intro i _ j _ h
        simp [accC, stopC] at h
      rw [funext hstep, integral_prod_pairs J (accC κ hκ) (stopC κ hκ) hinj1 hinj2 h12 gg
        (fun i => measurable_cfun _ _ _ _) (fun i u v => abs_cfun_le _ _ _ _ _ _)]
      rw [hfdef, indicator_of_mem hE]
      refine Finset.prod_congr rfl (fun i hi => ?_)
      have hne : accC (H := H) κ hκ i ≠ stopC κ hκ i := h12 i hi i hi
      have hφ : Measurable (fun ω : Tape St A K H => (ω (accC κ hκ i), ω (stopC κ hκ i))) :=
        (measurable_pi_apply _).prodMk (measurable_pi_apply _)
      have hmap := integral_map (μ := piI (Coord St A K H)) hφ.aemeasurable
        (f := fun x : I × I => gg i x.1 x.2) (measurable_cfun _ _ _ _).aestronglyMeasurable
      rw [map_pair _ _ hne] at hmap
      rw [← hmap]
      obtain ⟨hmeq, hm0, hm1⟩ := hm01 i hi
      simp only [hggdef]
      rw [integral_cfun (m i) p.gamma hm0 hm1 hγ0 hγ1, hmeq]
      simp only [hqdef]
      congr
    · have h0 : ∀ ω', g (mixT (fun c => isCoin (St := St) (A := A) (K := K) (H := H) κ c = true)
          ω ω') = 0 := fun ω' => by
        rw [hgdef, indicator_of_notMem (fun h => hE ((hEmix ω').1 h))]
      simp only [h0, integral_zero]
      rw [hfdef, indicator_of_notMem hE]
  have hfb : ∀ ω, |hf ω| ≤ 1 := by
    intro ω
    rw [← hpt ω, ← Real.norm_eq_abs]
    have := norm_integral_le_of_norm_le_const (μ := piI (Coord St A K H))
      (f := fun ω' => g (mixT (fun c => isCoin (St := St) (A := A) (K := K) (H := H) κ c = true)
        ω ω')) (C := 1) (Filter.Eventually.of_forall (fun ω' => by
          simpa [Real.norm_eq_abs] using hgb _))
    simpa using this
  have hfint : Integrable hf (tapeMeasure St A K H) :=
    Integrable.of_bound (C := 1) (hfm.mono hG le_rfl).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun ω => by simpa [Real.norm_eq_abs] using hfb ω))
  refine (ae_eq_condExp_of_forall_setIntegral_eq hG hgint (fun s _ _ => hfint.integrableOn)
    (fun s hs _ => ?_) hfm.stronglyMeasurable.aestronglyMeasurable).symm
  have hsat := setIntegral_mixT (fun c => isCoin (St := St) (A := A) (K := K) (H := H) κ c = true)
    g hgm 1 hgb s (hG s hs) (fun ω ω' => calG_sat L P hP ℓ p κ s hs ω ω')
  change ∫ x in s, hf x ∂(piI (Coord St A K H)) = ∫ x in s, g x ∂(piI (Coord St A K H))
  rw [hsat]
  exact setIntegral_congr_fun (hG s hs) (fun ω _ => (hpt ω).symm)

end Parts

end IntroDelayAMDP.Aux.A6


open MeasureTheory Set
open scoped unitInterval
open IntroDelayAMDP IntroDelayAMDP.Aux.A6

open Classical in
theorem solution :
    ∃ C₀ : ℝ, ∀ C ≥ C₀,
      ∀ (St A : Type) [Fintype St] [DecidableEq St] [Fintype A] [Nonempty A] (H K : ℕ)
      (L : LayeredSpace St H) (P : St → A → St → ℝ), IsTransition L P →
      ∀ ℓ : ℕ → St → A → ℝ, (∀ k < K, ∀ s a, 0 ≤ ℓ k s a ∧ ℓ k s a ≤ 1) →
      ∀ δ : ℝ, 0 < δ → δ < 1 → 1 ≤ K →
      let p := tabParams C 0 (Fintype.card St) (Fintype.card A) H K δ
      let μ := tapeMeasure St A K H
      let att : ℕ → St → A → ℕ → Set (Tape St A K H) :=
        fun k s a κ => {ω | (runState L P ℓ p ω κ).active k s a}
      let α : ℕ → St → ℕ → Tape St A K H → ℝ := fun k s κ ω =>
        accProb (alg1Policy L P ℓ p ω k) (alg1Policy L P ℓ p ω κ)
          (fun i : Fin (L.layer s + 1) => alg1Traj L P ℓ p ω κ i)
      let αb : ℕ → St → A → ℕ → Tape St A K H → ℝ := fun k s a κ ω =>
        (if alg1Traj L P ℓ p ω κ (L.layer s) = (s, a) then 1 else 0) * α k s κ ω
      ∀ κ < K,
        (∀ k s a, ∀ ω ∈ att k s a κ, α k s κ ω ≤ Real.exp (1 / 4) / 2) ∧
        (∀ k s a, μ[(att k s a κ).indicator (αb k s a κ) | tapeFilt St A K H κ] =ᵐ[μ]
          (att k s a κ).indicator (fun ω => occ L P (alg1Policy L P ℓ p ω k) s a / 2)) ∧
        (∀ (J : Finset (ℕ × St × A)) (b : ℕ × St × A → Bool),
          μ[(⋂ i ∈ J, att i.1 i.2.1 i.2.2 κ).indicator (fun ω => ∏ i ∈ J,
              if (alg1Ind L P ℓ p ω i.1 κ i.2.1 i.2.2 ↔ b i = true) then (1 : ℝ) else 0) |
            tapeFilt St A K H κ ⊔
              MeasurableSpace.comap (fun ω => alg1Traj L P ℓ p ω κ) (⊤ : MeasurableSpace (ℕ → St × A))]
          =ᵐ[μ] (⋂ i ∈ J, att i.1 i.2.1 i.2.2 κ).indicator (fun ω => ∏ i ∈ J,
              if b i = true then p.gamma + (1 - p.gamma) * αb i.1 i.2.1 i.2.2 κ ω
              else 1 - (p.gamma + (1 - p.gamma) * αb i.1 i.2.1 i.2.2 κ ω))) := by
  obtain ⟨C5, hC5⟩ := IntroDelayAMDP.lemma_A_5
  refine ⟨max 100 C5, fun C hC St A _ _ _ _ H K L P hP ℓ hℓ δ hδ0 hδ1 hK => ?_⟩
  intro p μ att α αb κ hκ
  have hA5 : A5Hyp L P ℓ p K :=
    hC5 C (le_of_max_le_right hC) St A H K L P hP ℓ hℓ δ hδ0 hδ1 hK 0 (Nat.zero_le _)
  by_cases hSt : Nonempty St
  · obtain ⟨s0⟩ := hSt
    have hH : 1 ≤ H := by have := L.layer_lt s0; omega
    have hS : 1 ≤ Fintype.card St := Fintype.card_pos_iff.2 ⟨s0⟩
    have hA : 1 ≤ Fintype.card A := Fintype.card_pos
    obtain ⟨hν, hM, hγ0, hγ1⟩ := params C (le_of_max_le_left hC) _ _ H K hS hA hH hK δ hδ0 hδ1
    refine ⟨fun k s a ω hω => (acc_bd L P ℓ p hM hν hA5 κ hκ k s a ω hω _).2.2,
      fun k s a => part2 L P hP ℓ p hM hν hA5 κ hκ k s a,
      fun J b => part3 L P hP ℓ p hM hν hA5 hγ0 hγ1 κ hκ J b⟩
  · refine ⟨fun k s a => (hSt ⟨s⟩).elim, fun k s a => (hSt ⟨s⟩).elim, fun J b => ?_⟩
    have hJ : J = ∅ := Finset.eq_empty_of_forall_notMem (fun i _ => hSt ⟨i.2.1⟩)
    subst hJ
    have hG := calG_le (K := K) L P hP ℓ p κ
    simp only [Finset.notMem_empty, iInter_of_empty, iInter_univ, indicator_univ,
      Finset.prod_empty]
    rw [condExp_const hG]
