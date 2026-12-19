-- Prove2me | solution 1 for SelectiveDisclosure.LP.lpVal_continuousOn
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T12:36:02.68703+00:00
-- url     : https://prove2.me/submissions/8f212a14-69e8-4fb7-8b46-686ba919488a

import Mathlib
import Definitions.hex_19.hex_f3.Def_SelectiveDisclosure_recLP

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Filter Topology

namespace SelectiveDisclosure

namespace LPContB

/-- **Berge (upper half).** -/
theorem usc_sSup_of_isClosed {X P : Type*} [TopologicalSpace X] [TopologicalSpace P]
    {G : Set (X × P)} (hG : IsClosed G) {K : Set P} (hK : IsCompact K)
    (hGK : ∀ z ∈ G, z.2 ∈ K) {f : X × P → ℝ} (hf : Continuous f) {S : Set X}
    (hne : ∀ x ∈ S, ∃ p, (x, p) ∈ G) :
    UpperSemicontinuousOn (fun x => sSup ((fun p => f (x, p)) '' {p | (x, p) ∈ G})) S := by
  have hfib : ∀ x, IsCompact {p | (x, p) ∈ G} := fun x =>
    hK.of_isClosed_subset (hG.preimage (continuous_const.prodMk continuous_id))
      (fun p hp => hGK _ hp)
  have hcont : ∀ x, ContinuousOn (fun p => f (x, p)) {p | (x, p) ∈ G} := fun x =>
    (hf.comp (continuous_const.prodMk continuous_id)).continuousOn
  intro x0 hx0 y hy
  have hP : ∀ p ∈ K, ∀ᶠ z : X × P in 𝓝 (x0, p), ((z.1, z.2) ∈ G → f (z.1, z.2) < y) := by
    intro p _
    by_cases hmem : (x0, p) ∈ G
    · have hlt : f (x0, p) < y :=
        lt_of_le_of_lt (le_csSup ((hfib x0).bddAbove_image (hcont x0)) ⟨p, hmem, rfl⟩) hy
      filter_upwards [hf.continuousAt.eventually (gt_mem_nhds hlt)] with z hz _
      exact hz
    · filter_upwards [hG.isOpen_compl.mem_nhds hmem] with z hz hzG
      exact absurd hzG hz
  have h := hK.eventually_forall_of_forall_eventually
    (P := fun x p => (x, p) ∈ G → f (x, p) < y) hP
  filter_upwards [nhdsWithin_le_nhds h, self_mem_nhdsWithin] with x hx hxS
  obtain ⟨p0, hp0⟩ := hne x hxS
  exact ((hfib x).sSup_lt_iff_of_continuous ⟨p0, hp0⟩ (hcont x) y).2 fun p hp => hx p (hGK _ hp) hp

end LPContB

namespace LP

namespace LPCont

variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
variable (E : Environment Θ A)

theorem continuous_lpObj (v : ℝ) : Continuous (lpObj E v) := by
  unfold lpObj; fun_prop

theorem lpObj_add (v : ℝ) (J J' : Θ → Option A → ℝ) :
    lpObj E v (J + J') = lpObj E v J + lpObj E v J' := by
  unfold lpObj; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem lpObj_smul (v c : ℝ) (J : Θ → Option A → ℝ) : lpObj E v (c • J) = c * lpObj E v J := by
  unfold lpObj; simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; congr 1; ext; congr 1
  ext; ring

theorem isClosed_jointSet (b : Θ → ℝ) : IsClosed (jointSet E b) := by
  have h1 : IsClosed {J : Θ → Option A → ℝ | ∀ θ o, 0 ≤ J θ o} := by
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun θ => isClosed_iInter fun o =>
      isClosed_le continuous_const ((continuous_apply o).comp (continuous_apply θ))
  have h2 : IsClosed {J : Θ → Option A → ℝ | ∀ θ, ∑ o, J θ o = b θ} := by
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun θ => isClosed_eq (by fun_prop) continuous_const
  have h3 : IsClosed {J : Θ → Option A → ℝ | Obedient E J} := by
    simp only [Obedient, Set.setOf_forall]
    exact isClosed_iInter fun a => isClosed_iInter fun a' => isClosed_le continuous_const
      (by fun_prop)
  exact h1.inter (h2.inter h3)

theorem jointSet_bound {b : Θ → ℝ} {J : Θ → Option A → ℝ} (hJ : J ∈ jointSet E b) (θ : Θ)
    (o : Option A) : J θ o ≤ b θ := by
  rw [← hJ.2.1 θ]
  exact Finset.single_le_sum (fun o _ => hJ.1 θ o) (Finset.mem_univ o)

theorem isCompact_jointSet (b : Θ → ℝ) : IsCompact (jointSet E b) := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_jointSet E b) ?_
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨∑ θ, |b θ|, fun J hJ => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun θ _ => abs_nonneg _)).2 fun θ => ?_
  refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun θ _ => abs_nonneg _)).2 fun o => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (hJ.1 θ o)]
  exact (jointSet_bound E hJ θ o).trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun θ => |b θ|) (fun θ _ => abs_nonneg _) (Finset.mem_univ θ)))

/-- the all-conceal joint -/
def concealJ (b : Θ → ℝ) : Θ → Option A → ℝ := fun θ o => if o = none then b θ else 0

theorem concealJ_mem {b : Θ → ℝ} (hb : ∀ θ, 0 ≤ b θ) : concealJ b ∈ jointSet E b := by
  refine ⟨fun θ o => ?_, fun θ => ?_, fun a a' => ?_⟩
  · unfold concealJ; split_ifs; exact hb θ; exact le_refl _
  · simp [concealJ]
  · simp [concealJ]

theorem convex_jointSet (b : Θ → ℝ) : Convex ℝ (jointSet E b) := by
  intro J hJ J' hJ' c d hc hd hcd
  refine ⟨fun θ o => ?_, fun θ => ?_, fun a a' => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg hc (hJ.1 θ o)) (mul_nonneg hd (hJ'.1 θ o))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hJ.2.1 θ, hJ'.2.1 θ]
    rw [← add_mul, hcd, one_mul]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib]
    have h1 := hJ.2.2 a a'
    have h2 := hJ'.2.2 a a'
    have e1 : ∑ θ, c * J θ (some a) * (E.ur θ a - E.ur θ a') =
        c * ∑ θ, J θ (some a) * (E.ur θ a - E.ur θ a') := by
      rw [Finset.mul_sum]; congr 1; ext; ring
    have e2 : ∑ θ, d * J' θ (some a) * (E.ur θ a - E.ur θ a') =
        d * ∑ θ, J' θ (some a) * (E.ur θ a - E.ur θ a') := by
      rw [Finset.mul_sum]; congr 1; ext; ring
    rw [e1, e2]
    exact add_nonneg (mul_nonneg hc h1) (mul_nonneg hd h2)

theorem bddAbove_lpObj (v : ℝ) (b : Θ → ℝ) : BddAbove (lpObj E v '' jointSet E b) :=
  ((isCompact_jointSet E b).image (continuous_lpObj E v)).isBounded.bddAbove

theorem le_lpVal {v : ℝ} {b : Θ → ℝ} {J : Θ → Option A → ℝ} (hJ : J ∈ jointSet E b) :
    lpObj E v J ≤ lpVal E v b :=
  le_csSup (bddAbove_lpObj E v b) ⟨J, hJ, rfl⟩

/-- an optimal joint exists -/
theorem exists_opt (v : ℝ) {b : Θ → ℝ} (hb : ∀ θ, 0 ≤ b θ) :
    ∃ J ∈ jointSet E b, lpObj E v J = lpVal E v b := by
  obtain ⟨J, hJ, hmax⟩ := (isCompact_jointSet E b).exists_isMaxOn ⟨_, concealJ_mem E hb⟩
    (continuous_lpObj E v).continuousOn
  refine ⟨J, hJ, le_antisymm (le_lpVal E hJ) (csSup_le ⟨_, _, concealJ_mem E hb, rfl⟩ ?_)⟩
  rintro _ ⟨J', hJ', rfl⟩
  exact hmax hJ'

theorem lpObj_concealJ (v : ℝ) (c : Θ → ℝ) : lpObj E v (concealJ c) = ∑ θ, c θ * v := by
  unfold lpObj concealJ
  refine Finset.sum_congr rfl fun θ _ => ?_
  rw [Fintype.sum_option]
  simp [val]

theorem exists_pos_lb {b : Θ → ℝ} (hb : b ∈ stdSimplex ℝ Θ) :
    ∃ β > 0, ∀ θ, 0 < b θ → β ≤ b θ := by
  classical
  let T := (Finset.univ.filter fun θ => 0 < b θ).image b
  have hne : T.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.image_eq_empty, Finset.filter_eq_empty_iff] at h
    have : ∑ θ, b θ = 0 := Finset.sum_eq_zero fun θ _ =>
      le_antisymm (not_lt.1 (h (Finset.mem_univ θ))) (hb.1 θ)
    rw [hb.2] at this; exact one_ne_zero this
  refine ⟨T.min' hne, ?_, fun θ hθ => ?_⟩
  · obtain ⟨θ, hθ, heq⟩ := Finset.mem_image.1 (T.min'_mem hne)
    rw [← heq]
    exact (Finset.mem_filter.1 hθ).2
  · exact T.min'_le _ (Finset.mem_image_of_mem b (Finset.mem_filter.2 ⟨Finset.mem_univ θ, hθ⟩))

/-- **Lower semicontinuity of the program value** (the feasible set is lower hemicontinuous: scale
an optimal joint down and conceal the remainder). -/
theorem lpVal_lsc :
    LowerSemicontinuousOn (fun q : ℝ × (Θ → ℝ) => lpVal E q.1 q.2)
      (Set.univ ×ˢ stdSimplex ℝ Θ) := by
  intro q0 hq0 y hy
  have hb0 : q0.2 ∈ stdSimplex ℝ Θ := hq0.2
  obtain ⟨J, hJ, hJv⟩ := exists_opt E q0.1 hb0.1
  obtain ⟨β, hβ, hβle⟩ := exists_pos_lb hb0
  let s : (Θ → ℝ) → ℝ := fun b => 1 - ‖b - q0.2‖ / β
  let Φ : ℝ × (Θ → ℝ) → ℝ := fun q =>
    s q.2 * lpObj E q.1 J + ∑ θ, (q.2 θ - s q.2 * q0.2 θ) * q.1
  have hs0 : s q0.2 = 1 := by simp [s]
  have hΦ0 : Φ q0 = lpObj E q0.1 J := by
    simp only [Φ, hs0, one_mul, sub_self, zero_mul, Finset.sum_const_zero, add_zero]
  have hscont : Continuous s := continuous_const.sub
    ((continuous_id.sub continuous_const).norm.div_const β)
  have hΦc : Continuous Φ := by
    have hlp : Continuous fun q : ℝ × (Θ → ℝ) => lpObj E q.1 J := by
      unfold lpObj
      refine continuous_finsetSum _ fun θ _ => continuous_finsetSum _ fun o _ => ?_
      refine continuous_const.mul ?_
      cases o with
      | none => exact continuous_fst
      | some a => exact continuous_const
    refine ((hscont.comp continuous_snd).mul hlp).add
      (continuous_finsetSum _ fun θ _ => ?_)
    exact (((continuous_apply θ).comp continuous_snd).sub
      ((hscont.comp continuous_snd).mul continuous_const)).mul continuous_fst
  have h1 : ∀ᶠ q in 𝓝 q0, y < Φ q :=
    hΦc.continuousAt.eventually (lt_mem_nhds (by rw [hΦ0, hJv]; exact hy))
  have h2 : ∀ᶠ q : ℝ × (Θ → ℝ) in 𝓝 q0, ‖q.2 - q0.2‖ < β := by
    have hc : Continuous fun q : ℝ × (Θ → ℝ) => ‖q.2 - q0.2‖ :=
      (continuous_snd.sub continuous_const).norm
    exact hc.continuousAt.eventually (gt_mem_nhds (by simpa using hβ))
  filter_upwards [nhdsWithin_le_nhds h1, nhdsWithin_le_nhds h2, self_mem_nhdsWithin]
    with q hq1 hq2 hqS
  have hbq : q.2 ∈ stdSimplex ℝ Θ := hqS.2
  set d := ‖q.2 - q0.2‖
  have hsq : s q.2 = 1 - d / β := rfl
  have hspos : 0 ≤ s q.2 := by
    rw [hsq]; have : d / β < 1 := (div_lt_one hβ).2 hq2; linarith
  have hcoord : ∀ θ, |q.2 θ - q0.2 θ| ≤ d := fun θ => by
    have := norm_le_pi_norm (q.2 - q0.2) θ
    simpa [Real.norm_eq_abs] using this
  have hrem : ∀ θ, 0 ≤ q.2 θ - s q.2 * q0.2 θ := by
    intro θ
    by_cases h0 : q0.2 θ = 0
    · rw [h0, mul_zero, sub_zero]; exact hbq.1 θ
    · have hpos : 0 < q0.2 θ := lt_of_le_of_ne (hb0.1 θ) (Ne.symm h0)
      have hβθ := hβle θ hpos
      have hd0 : 0 ≤ d := norm_nonneg _
      have h3 : d ≤ d / β * q0.2 θ := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hβ]
        exact mul_le_mul_of_nonneg_left hβθ hd0
      have h4 := hcoord θ
      rw [abs_le] at h4
      rw [hsq]; nlinarith
  let J' : Θ → Option A → ℝ := s q.2 • J + concealJ (fun θ => q.2 θ - s q.2 * q0.2 θ)
  have hJ' : J' ∈ jointSet E q.2 := by
    refine ⟨fun θ o => ?_, fun θ => ?_, fun a a' => ?_⟩
    · simp only [J', Pi.add_apply, Pi.smul_apply, smul_eq_mul, concealJ]
      refine add_nonneg (mul_nonneg hspos (hJ.1 θ o)) ?_
      split_ifs
      · exact hrem θ
      · exact le_refl _
    · simp only [J', Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hJ.2.1 θ]
      simp [concealJ]
    · have h := hJ.2.2 a a'
      simp only [J', Pi.add_apply, Pi.smul_apply, smul_eq_mul, concealJ, reduceCtorEq,
        if_false, add_zero]
      have e : ∑ θ, s q.2 * J θ (some a) * (E.ur θ a - E.ur θ a') =
          s q.2 * ∑ θ, J θ (some a) * (E.ur θ a - E.ur θ a') := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun θ _ => by ring
      rw [e]; exact mul_nonneg hspos h
  have hval : lpObj E q.1 J' = Φ q := by
    simp only [J', lpObj_add, lpObj_smul, lpObj_concealJ, Φ]
  calc y < Φ q := hq1
    _ = lpObj E q.1 J' := hval.symm
    _ ≤ lpVal E q.1 q.2 := le_lpVal E hJ'

/-- **Continuity of the program value** on `ℝ × Δ(Θ)`. -/
theorem lpVal_continuousOn :
    ContinuousOn (fun q : ℝ × (Θ → ℝ) => lpVal E q.1 q.2) (Set.univ ×ˢ stdSimplex ℝ Θ) := by
  rw [continuousOn_iff_lower_upperSemicontinuousOn]
  refine ⟨lpVal_lsc E, ?_⟩
  let G : Set ((ℝ × (Θ → ℝ)) × (Θ → Option A → ℝ)) :=
    {z | z.1.2 ∈ stdSimplex ℝ Θ ∧ z.2 ∈ jointSet E z.1.2}
  let K : Set (Θ → Option A → ℝ) := Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => Set.Icc 0 1
  have hG : IsClosed G := by
    have e : G = {z | (∀ θ, 0 ≤ z.1.2 θ) ∧ ∑ θ, z.1.2 θ = 1} ∩
        ({z | ∀ θ o, 0 ≤ z.2 θ o} ∩ ({z | ∀ θ, ∑ o, z.2 θ o = z.1.2 θ} ∩
          {z | ∀ a a', 0 ≤ ∑ θ, z.2 θ (some a) * (E.ur θ a - E.ur θ a')})) := by
      ext z; simp only [G, Set.mem_setOf_eq, Set.mem_inter_iff, stdSimplex, jointSet, Obedient]
    rw [e]
    refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))
    · rw [Set.setOf_and, Set.setOf_forall]
      exact (isClosed_iInter fun θ => isClosed_le continuous_const
        (show Continuous fun z : (ℝ × (Θ → ℝ)) × (Θ → Option A → ℝ) => z.1.2 θ by fun_prop)).inter
        (isClosed_eq (show Continuous fun z : (ℝ × (Θ → ℝ)) × (Θ → Option A → ℝ) => ∑ θ, z.1.2 θ by fun_prop) continuous_const)
    · simp only [Set.setOf_forall]
      exact isClosed_iInter fun θ => isClosed_iInter fun o => isClosed_le continuous_const
        (show Continuous fun z : (ℝ × (Θ → ℝ)) × (Θ → Option A → ℝ) => z.2 θ o by fun_prop)
    · simp only [Set.setOf_forall]
      exact isClosed_iInter fun θ => isClosed_eq
        (show Continuous fun z : (ℝ × (Θ → ℝ)) × (Θ → Option A → ℝ) => ∑ o, z.2 θ o by fun_prop)
        (show Continuous fun z : (ℝ × (Θ → ℝ)) × (Θ → Option A → ℝ) => z.1.2 θ by fun_prop)
    · simp only [Set.setOf_forall]
      exact isClosed_iInter fun a => isClosed_iInter fun a' => isClosed_le continuous_const
        (show Continuous fun z : (ℝ × (Θ → ℝ)) × (Θ → Option A → ℝ) => ∑ θ, z.2 θ (some a) * (E.ur θ a - E.ur θ a') by fun_prop)
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hGK : ∀ z ∈ G, z.2 ∈ K := by
    intro z hz θ _ o _
    refine ⟨hz.2.1 θ o, (jointSet_bound E hz.2 θ o).trans ?_⟩
    exact (Finset.single_le_sum (fun θ' _ => hz.1.1 θ') (Finset.mem_univ θ)).trans_eq hz.1.2
  have hf : Continuous fun z : (ℝ × (Θ → ℝ)) × (Θ → Option A → ℝ) => lpObj E z.1.1 z.2 := by
    unfold lpObj
    refine continuous_finsetSum _ fun θ _ => continuous_finsetSum _ fun o _ => ?_
    refine (show Continuous fun z : (ℝ × (Θ → ℝ)) × (Θ → Option A → ℝ) => z.2 θ o by fun_prop).mul ?_
    cases o with
    | none => exact continuous_fst.comp continuous_fst
    | some a => exact continuous_const
  have h := LPContB.usc_sSup_of_isClosed hG hK hGK hf (S := Set.univ ×ˢ stdSimplex ℝ Θ)
    (fun q hq => ⟨concealJ q.2, hq.2, concealJ_mem E hq.2.1⟩)
  have heq : ∀ q ∈ Set.univ ×ˢ stdSimplex ℝ Θ, lpVal E q.1 q.2 =
      sSup ((fun J => lpObj E (q, J).1.1 (q, J).2) '' {J | (q, J) ∈ G}) := by
    intro q hq
    unfold lpVal
    congr 1
    ext r
    simp only [Set.mem_image, Set.mem_setOf_eq, G]
    exact ⟨fun ⟨J, hJ, h⟩ => ⟨J, ⟨hq.2, hJ⟩, h⟩, fun ⟨J, hJ, h⟩ => ⟨J, hJ.2, h⟩⟩
  intro q hq y hy
  have hy' := hy
  simp only at hy'
  rw [heq q hq] at hy'
  filter_upwards [h q hq y hy', self_mem_nhdsWithin] with q' hq' hq'S
  show lpVal E q'.1 q'.2 < y
  rw [heq q' hq'S]; exact hq'

end LPCont

end LP

end SelectiveDisclosure

open SelectiveDisclosure in
theorem solution {Θ A : Type*} [Fintype Θ] [Fintype A] (E : SelectiveDisclosure.Environment Θ A) :
    ContinuousOn (fun q : ℝ × (Θ → ℝ) => SelectiveDisclosure.LP.lpVal E q.1 q.2)
      (Set.univ ×ˢ stdSimplex ℝ Θ) := by
  classical
  exact SelectiveDisclosure.LP.LPCont.lpVal_continuousOn E
