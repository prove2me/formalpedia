-- Prove2me | solution 1 for UninformedMG.lemma_B_6
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T10:23:52.985348+00:00
-- url     : https://prove2.me/submissions/9ce1d906-b4f6-483e-9065-cffe64de495c

import Mathlib
import Definitions.hex_d2.hex_d7.Def_UninformedMG_grid
import Definitions.hex_d8.hex_56.Def_UninformedMG_Phi
import Theorems.hex_99.hex_46.Thm_UninformedMG_lemma_B_5

section
namespace UninformedMG

namespace Dev.B6

variable {H : ℕ} {G : Game H} {V : CandClass G}

/-- Continuity of the bandit cost term, including the points where the denominator vanishes. -/
lemma term_cont (v : V.C) (wv : ℝ) (p : V.C → ℝ) (hp : ∀ u, 0 ≤ p u) :
    ContinuousOn (fun q : V.C → ℝ => q v / wv * (q v * p v / ∑ u, q u * p u))
      {q | ∀ u, 0 ≤ q u} := by
  intro q0 hq0
  have hden : Continuous (fun q : V.C → ℝ => ∑ u, q u * p u) := by fun_prop
  by_cases h : ∑ u, q0 u * p u = 0
  swap
  · refine ContinuousAt.continuousWithinAt ?_
    exact (((continuous_apply v).div_const wv).continuousAt).mul
      ((((continuous_apply v).mul continuous_const).continuousAt).div hden.continuousAt h)
  · have h0 : q0 v * p v = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun u _ => mul_nonneg (hq0 u) (hp u))).1 h v
        (Finset.mem_univ _)
    rcases mul_eq_zero.1 h0 with hq | hpv
    swap
    · have : (fun q : V.C → ℝ => q v / wv * (q v * p v / ∑ u, q u * p u)) = fun _ => 0 := by
        funext q; simp [hpv]
      rw [this]; exact continuousWithinAt_const
    · unfold ContinuousWithinAt
      have e : q0 v / wv * (q0 v * p v / ∑ u, q0 u * p u) = 0 := by simp [hq]
      change Filter.Tendsto (fun q : V.C → ℝ => q v / wv * (q v * p v / ∑ u, q u * p u))
        (nhdsWithin q0 {q | ∀ u, 0 ≤ q u}) (nhds (q0 v / wv * (q0 v * p v / ∑ u, q0 u * p u)))
      rw [e]
      have hb : Filter.Tendsto (fun q : V.C → ℝ => |q v / wv|)
          (nhdsWithin q0 {q | ∀ u, 0 ≤ q u}) (nhds 0) := by
        have hcont : Continuous (fun q : V.C → ℝ => |q v / wv|) := by fun_prop
        have : ContinuousAt (fun q : V.C → ℝ => |q v / wv|) q0 := hcont.continuousAt
        have := this.continuousWithinAt (s := {q | ∀ u, 0 ≤ q u})
        unfold ContinuousWithinAt at this
        simpa [hq] using this
      refine squeeze_zero_norm' ?_ hb
      refine eventually_nhdsWithin_of_forall (fun q hqs => ?_)
      have hnn : 0 ≤ q v * p v := mul_nonneg (hqs v) (hp v)
      have hS : 0 ≤ ∑ u, q u * p u := Finset.sum_nonneg (fun u _ => mul_nonneg (hqs u) (hp u))
      have hle : q v * p v ≤ ∑ u, q u * p u :=
        Finset.single_le_sum (f := fun u => q u * p u)
          (fun u _ => mul_nonneg (hqs u) (hp u)) (Finset.mem_univ v)
      have h1 : |q v * p v / ∑ u, q u * p u| ≤ 1 := by
        rw [abs_of_nonneg (div_nonneg hnn hS)]
        exact div_le_one_of_le₀ hle hS
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) h1

lemma Jbar_eq (w : V.C → ℝ) (π : CPolicy V) (q : Mixing V) (h : Fin H) (s : G.St h.castSucc) :
    Jbar V w π q h s = 2 * ∑ v, (q h s v ^ 2 / w v +
      ∑ a, q h s v / w v * (q h s v * π h s v a / ∑ u, q h s u * π h s u a)) := by
  unfold Jbar mixPol
  congr 1
  refine Finset.sum_congr rfl (fun v _ => ?_)
  rw [mul_add, mul_one, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl (fun a _ => by ring)

/-- The set of nonnegative mixing tables. -/
def nn (V : CandClass G) : Set (Mixing V) := {q | ∀ h s v, 0 ≤ q h s v}

lemma Jbar_cont (w : V.C → ℝ) (π : CPolicy V) (hπ : ∀ h s v a, 0 ≤ π h s v a) (h : Fin H)
    (s : G.St h.castSucc) : ContinuousOn (fun q : Mixing V => Jbar V w π q h s) (nn V) := by
  simp only [Jbar_eq]
  refine continuousOn_const.mul (continuousOn_finsetSum _ (fun v _ => ?_))
  refine ContinuousOn.add (Continuous.continuousOn (by fun_prop)) ?_
  refine continuousOn_finsetSum _ (fun a _ => ?_)
  have h1 := term_cont (V := V) v (w v) (fun u => π h s u a) (fun u => hπ h s u a)
  have h2 : ContinuousOn (fun q : Mixing V => q h s) (nn V) :=
    Continuous.continuousOn (by fun_prop)
  exact h1.comp h2 (fun q hq u => hq h s u)

lemma visit_zero (π : CPolicy V) (q : Mixing V) (T : Kernel G) (s₁ s : G.St 0) :
    visit V π q T s₁ 0 s = if s = s₁ then 1 else 0 := rfl

lemma visit_succ (π : CPolicy V) (q : Mixing V) (T : Kernel G) (s₁ : G.St 0) (i : Fin H)
    (s' : G.St i.succ) : visit V π q T s₁ i.succ s' =
      ∑ s, ∑ v, ∑ a, visit V π q T s₁ i.castSucc s * q i s v * π i s v a * T i s a s' := rfl

lemma visit_cont {X : Type*} [TopologicalSpace X] (π : CPolicy V) (q : X → Mixing V)
    (T : X → Kernel G) (s₁ : G.St 0) (hq : Continuous q) (hT : Continuous T)
    (h : Fin (H + 1)) (s : G.St h) : Continuous (fun x => visit V π (q x) (T x) s₁ h s) := by
  induction h using Fin.induction with
  | zero =>
    simp only [visit_zero]
    exact continuous_const
  | succ i ih =>
    simp only [visit_succ]
    refine continuous_finsetSum _ (fun s _ => continuous_finsetSum _ (fun v _ =>
      continuous_finsetSum _ (fun a _ => ?_)))
    have := ih s
    exact ((this.mul (by fun_prop)).mul continuous_const).mul (by fun_prop)

lemma drift_cont {X : Type*} [TopologicalSpace X] (π : CPolicy V) (q : X → Mixing V)
    (T : X → Kernel G) (s₁ : G.St 0) (hq : Continuous q) (hT : Continuous T) :
    Continuous (fun x => drift V π (q x) (T x) s₁) := by
  unfold drift
  refine continuous_finsetSum _ (fun h _ => continuous_finsetSum _ (fun s _ =>
    continuous_finsetSum _ (fun v _ => continuous_finsetSum _ (fun a _ => ?_))))
  have := visit_cont π q T s₁ hq hT h.castSucc s
  exact ((this.mul (by fun_prop)).mul continuous_const).mul (by fun_prop)

lemma kernel_compact : IsCompact {T : Kernel G | IsKernel G T} := by
  have e : {T : Kernel G | IsKernel G T} =
      Set.univ.pi (fun h => Set.univ.pi (fun s => Set.univ.pi
        (fun (_ : G.Act h) => stdSimplex ℝ (G.St h.succ)))) := by
    ext T
    simp [IsKernel, Set.mem_pi]
  rw [e]
  exact isCompact_univ_pi (fun h => isCompact_univ_pi (fun s => isCompact_univ_pi
    (fun a => isCompact_stdSimplex ℝ _)))

instance kernel_nonempty : Nonempty {T : Kernel G // IsKernel G T} :=
  ⟨⟨fun h _ _ _ => 1 / (Fintype.card (G.St h.succ) : ℝ), fun h s a => ⟨fun _ => by positivity, by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div, div_self]
    exact_mod_cast Fintype.card_ne_zero⟩⟩⟩

lemma obj_bdd (lam : ℝ) (w : V.C → ℝ) (π : CPolicy V) (q : Mixing V) (s₁ : G.St 0) :
    BddAbove (Set.range (fun T : {T : Kernel G // IsKernel G T} =>
      drift V π q T.1 s₁ + lam * Jcost V w π q T.1 s₁)) := by
  have hc : Continuous (fun T : Kernel G => drift V π q T s₁ + lam * Jcost V w π q T s₁) := by
    refine (drift_cont π (fun _ => q) (fun T => T) s₁ continuous_const continuous_id).add
      (continuous_const.mul ?_)
    unfold Jcost
    refine continuous_finsetSum _ (fun h _ => continuous_finsetSum _ (fun s _ => ?_))
    exact (visit_cont π (fun _ => q) (fun T => T) s₁ continuous_const continuous_id _ _).mul
      continuous_const
  obtain ⟨b, hb⟩ := (kernel_compact (G := G)).bddAbove_image hc.continuousOn
  refine ⟨b, ?_⟩
  rintro x ⟨T, rfl⟩
  exact hb ⟨T.1, T.2, rfl⟩

end Dev.B6

open Dev.B6 in
theorem chk_lemma_B_6 {H K : ℕ} (hH : 2 ≤ H) (hK : 1 ≤ K) (G : Game H) (A : ℕ)
    (hA : ∀ h, Fintype.card (G.Act h) ≤ A)
    (lam : ℝ) (hlam0 : 0 < lam) (hlam : lam ≤ 1 / (2 * (G.numStates : ℝ)))
    (w : (grid G K).C → ℝ) (π : CPolicy (grid G K)) (hz : IsJoint (grid G K) w π) (s₁ : G.St 0) :
    ∃ q : Mixing (grid G K), feasibleMix (grid G K) lam w q ∧
      (∀ q', feasibleMix (grid G K) lam w q' → Phi (grid G K) lam w π q s₁ ≤ Phi (grid G K) lam w π q' s₁) ∧
      Phi (grid G K) lam w π q s₁ ≤ 2 * (G.numStates : ℝ) * ((A : ℝ) + 1) * lam := by
  have hπnn : ∀ h s v a, 0 ≤ π h s v a := fun h s v a => (hz.2 h s v).1 a
  have hwnn : ∀ v, 0 ≤ w v := hz.1.1
  set c : ℝ := 2 * ((A : ℝ) + 1) * lam with hc
  set Rc : (h : Fin H) → G.St h.castSucc → ((grid G K).C → ℝ) → ℝ :=
    fun h s p => lam * (2 * ∑ v, p v ^ 2 / w v *
      (1 + ∑ a, π h s v a / ∑ u, p u * π h s u a)) with hRc
  have hA1 : (0:ℝ) ≤ A := by positivity
  have hHK : (0:ℝ) < (H:ℝ) * K := by
    have : (0:ℝ) < H := by exact_mod_cast (by omega : 0 < H)
    have : (0:ℝ) < K := by exact_mod_cast (by omega : 0 < K)
    positivity
  have hbd : ∀ (h : Fin (H + 1)), gridBound H K h ≤ K * (H - h.val) := by
    intro h
    unfold gridBound
    split_ifs <;> omega
  obtain ⟨q0, hq0f, hq0⟩ := lemma_B_5 (H := H) hH G (grid G K)
    (by
      intro (n : GridPt G K) s
      change gridVal G K n 0 s = 0
      have h1 := (n 0 s).isLt
      have h2 : gridBound H K 0 = 0 := by simp [gridBound]
      have : (n 0 s).val = 0 := by omega
      simp [gridVal, this])
    (by
      intro (n : GridPt G K) s
      change gridVal G K n (Fin.last H) s = 0
      have h1 := (n (Fin.last H) s).isLt
      have h2 : gridBound H K (Fin.last H) = 0 := by
        have := hbd (Fin.last H)
        simp only [Fin.val_last, Nat.sub_self, mul_zero] at this
        omega
      have : (n (Fin.last H) s).val = 0 := by omega
      simp [gridVal, this])
    (by
      intro (n : GridPt G K) h s
      change 0 ≤ gridVal G K n h s
      unfold gridVal
      positivity)
    (by
      intro (n : GridPt G K) h s
      change gridVal G K n h s ≤ 1
      unfold gridVal
      rw [div_le_one hHK]
      have h1 : (n h s).val ≤ H * K := by
        have h2 := (n h s).isLt
        have h3 := hbd h
        have h4 : K * (H - h.val) ≤ K * H := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
        rw [Nat.mul_comm H K]
        omega
      exact_mod_cast h1)
    lam hlam0 hlam w π hz Rc
    (by
      intro h s p hp _
      rw [hRc]
      refine mul_nonneg hlam0.le (mul_nonneg zero_le_two (Finset.sum_nonneg (fun v _ => ?_)))
      refine mul_nonneg (div_nonneg (sq_nonneg _) (hwnn v))
        (add_nonneg zero_le_one (Finset.sum_nonneg (fun a _ => ?_)))
      exact div_nonneg (hπnn _ _ _ _)
        (Finset.sum_nonneg (fun u _ => mul_nonneg (hp.1 u) (hπnn _ _ _ _))))
    c
    (by
      rw [hc]
      have := mul_nonneg hA1 hlam0.le
      linarith)
    (by
      intro Gs hne hpos h s
      set m := ∑ u ∈ Gs, w u with hm
      have hm0 : 0 < m := Finset.sum_pos hpos hne
      set p : (grid G K).C → ℝ := fun v => w v * (if v ∈ Gs then 1 else 0) / m with hp
      set μ : G.Act h → ℝ := fun a => ∑ u, p u * π h s u a with hμ
      have hpnn : ∀ v, 0 ≤ p v := by
        intro v
        refine div_nonneg (mul_nonneg (hwnn v) ?_) hm0.le
        split_ifs <;> norm_num
      have hsq : ∀ v, p v ^ 2 / w v = p v / m := by
        intro v
        by_cases hv : v ∈ Gs
        · have := (hpos v hv).ne'
          simp only [hp, if_pos hv]
          field_simp
        · simp [hp, hv]
      have hsum : ∑ v, p v = 1 := by
        simp only [hp, ← Finset.sum_div, mul_ite, mul_one, mul_zero, Finset.sum_ite_mem,
          Finset.univ_inter]
        exact div_self hm0.ne'
      have hkey : ∑ v, p v ^ 2 / w v * (1 + ∑ a, π h s v a / μ a) ≤ (1 + (A:ℝ)) / m := by
        have e : ∑ v, p v ^ 2 / w v * (1 + ∑ a, π h s v a / μ a)
            = (1 + ∑ a, μ a / μ a) / m := by
          have : ∀ a, μ a / μ a = ∑ v, p v * π h s v a / μ a := by
            intro a
            rw [← Finset.sum_div]
          rw [Finset.sum_congr rfl (fun a _ => this a), Finset.sum_comm]
          have h1' : (1:ℝ) + ∑ v, ∑ a, p v * π h s v a / μ a
              = ∑ v, (p v + ∑ a, p v * π h s v a / μ a) := by
            rw [Finset.sum_add_distrib, hsum]
          rw [h1', Finset.sum_div]
          refine Finset.sum_congr rfl (fun v _ => ?_)
          rw [hsq, div_mul_eq_mul_div, mul_add, mul_one, Finset.mul_sum]
          congr 2
          exact Finset.sum_congr rfl (fun a _ => by ring)
        rw [e]
        gcongr
        refine le_trans (Finset.sum_le_card_nsmul _ _ 1 (fun a _ => div_self_le_one _)) ?_
        simp only [Finset.card_univ, nsmul_eq_mul, mul_one]
        exact_mod_cast hA h
      have := mul_le_mul_of_nonneg_left hkey (by positivity : (0:ℝ) ≤ lam * 2)
      change lam * (2 * ∑ v, p v ^ 2 / w v * (1 + ∑ a, π h s v a / μ a)) ≤ c / m
      rw [← mul_assoc]
      refine le_trans this (le_of_eq ?_)
      rw [hc]
      ring)
  -- identify the two objectives
  have hPhi : ∀ q, PhiR (grid G K) π Rc q s₁ = Phi (grid G K) lam w π q s₁ := by
    intro q
    unfold PhiR Phi
    refine congrArg _ (funext (fun T => ?_))
    congr 1
    unfold Jcost
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun h _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    have : Rc h s (q h s) = lam * Jbar (grid G K) w π q h s := rfl
    rw [this]
    ring
  -- compactness
  set Q : Set (Mixing (grid G K)) := {q | feasibleMix (grid G K) lam w q} with hQ
  have hQne : Q.Nonempty := ⟨q0, hq0f⟩
  have hQnn : Q ⊆ nn (grid G K) := fun q hq h s v => (hq.1 h s).1 v
  have hQc : IsCompact Q := by
    have hbig : IsCompact (Set.univ.pi (fun h : Fin H => Set.univ.pi
        (fun _ : G.St h.castSucc => stdSimplex ℝ (grid G K).C))) :=
      isCompact_univ_pi (fun h => isCompact_univ_pi (fun s => isCompact_stdSimplex ℝ _))
    have hcl1 : IsClosed {q : Mixing (grid G K) | ∀ (h : Fin H), h.val = 0 → ∀ s, q h s = w} := by
      simp only [Set.setOf_forall]
      exact isClosed_iInter (fun h => isClosed_iInter (fun _ => isClosed_iInter (fun s =>
        isClosed_eq (by fun_prop) continuous_const)))
    have hcl2 : IsClosed {q : Mixing (grid G K) | ∀ h s v, lam * q h s v ≤ w v} := by
      simp only [Set.setOf_forall]
      exact isClosed_iInter (fun h => isClosed_iInter (fun s => isClosed_iInter (fun v =>
        isClosed_le (by fun_prop) continuous_const)))
    have e : Q = (Set.univ.pi (fun h : Fin H => Set.univ.pi
        (fun _ : G.St h.castSucc => stdSimplex ℝ (grid G K).C))) ∩
        ({q | ∀ (h : Fin H), h.val = 0 → ∀ s, q h s = w} ∩ {q | ∀ h s v, lam * q h s v ≤ w v}) := by
      ext q
      simp only [hQ, feasibleMix, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_pi, Set.mem_univ,
        true_implies]
    rw [e]
    exact hbig.inter_right (hcl1.inter hcl2)
  have hlsc : LowerSemicontinuousOn (fun q => Phi (grid G K) lam w π q s₁) Q := by
    unfold Phi
    refine lowerSemicontinuousOn_ciSup (fun q _ => obj_bdd lam w π q s₁) (fun T => ?_)
    refine ContinuousOn.lowerSemicontinuousOn ?_
    refine (drift_cont π (fun q => q) (fun _ => T.1) s₁ continuous_id
      continuous_const).continuousOn.add (continuousOn_const.mul ?_)
    unfold Jcost
    refine continuousOn_finsetSum _ (fun h _ => continuousOn_finsetSum _ (fun s _ => ?_))
    exact (visit_cont π (fun q => q) (fun _ => T.1) s₁ continuous_id continuous_const _
      _).continuousOn.mul ((Jbar_cont w π hπnn h s).mono hQnn)
  obtain ⟨q, hqQ, hmin⟩ := hlsc.exists_isMinOn hQne hQc
  refine ⟨q, hqQ, fun q' hq' => hmin hq', ?_⟩
  refine le_trans (hmin (show q0 ∈ Q from hq0f)) ?_
  change Phi (grid G K) lam w π q0 s₁ ≤ _
  rw [← hPhi]
  refine le_trans (hq0 s₁) (le_of_eq ?_)
  rw [hc]
  ring

end UninformedMG
end

theorem solution : type_of% @UninformedMG.chk_lemma_B_6 := @UninformedMG.chk_lemma_B_6
