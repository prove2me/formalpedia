-- Prove2me | solution 1 for TimePriorityAuction.appB1_winner_payoff_concave
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T18:28:12.464151+00:00
-- url     : https://prove2.me/submissions/437ce1c1-1baf-40e1-9476-fc087e717601

import Mathlib


set_option autoImplicit false

open Set Filter Topology

private lemma ratioD {m x : ℝ} (h : 0 < m + x) :
    HasDerivAt (fun y => y / (m+y)) (m / (m+x)^2) x := by
  exact ((hasDerivAt_id' x).div ((hasDerivAt_id' x).const_add m) h.ne').congr_deriv (by ring)

private lemma ratioDD {m x : ℝ} (h : 0 < m + x) :
    HasDerivAt (fun y => m / (m+y)^2) (-2 * m / (m+x)^3) x := by
  apply ((hasDerivAt_const x m).div (((hasDerivAt_id' x).const_add m).pow 2)
    (pow_ne_zero 2 h.ne')).congr_deriv
  simp only [Pi.pow_apply]
  field_simp
  ring

set_option maxHeartbeats 1200000 in
theorem solution (V C τ Km Kl : ℝ) (hV : 0 < V) (hC : 0 < C) (hτ : 0 ≤ τ)
    (hKm : 0 ≤ Km) (hKl : 0 ≤ Kl) :
    ConcaveOn ℝ {x : ℝ | 0 ≤ x ∧ 0 < Km + x}
        (fun x => V * (x / (Km + x) * (1 - Kl / (Kl + Km + x) * Real.exp (-(τ * (Km + x))))) -
          C * x) ∧
      ((Km, Kl) ≠ (0, 0) →
        StrictConcaveOn ℝ {x : ℝ | 0 ≤ x ∧ 0 < Km + x}
          (fun x => V * (x / (Km + x) * (1 - Kl / (Kl + Km + x) * Real.exp (-(τ * (Km + x))))) -
            C * x)) := by
  let D := {x : ℝ | 0 ≤ x ∧ 0 < Km + x}
  have hD : Convex ℝ D := by
    have e : D = Ici 0 ∩ Ioi (-Km) := by
      ext x
      simp only [D, mem_ofPred_eq,mem_inter_iff,mem_Ici,mem_Ioi]
      constructor <;> rintro ⟨a,b⟩ <;> exact ⟨a,by linarith⟩
    rw [e]
    exact (convex_Ici _).inter (convex_Ioi _)
  by_cases hz : (Km,Kl) = (0,0)
  · refine ⟨?_,fun h => (h hz).elim⟩
    have hf : ConcaveOn ℝ D (fun x => V - C*x) := by
      refine ⟨hD,?_⟩
      intro x _ y _ a b _ _ hab
      simp only [smul_eq_mul]
      nlinarith only [congrArg (fun z : ℝ => z * V) hab]
    apply hf.congr
    intro x hx
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hz
    have xp : 0 < x := by simpa using hx.2
    simp [xp.ne']
  suffices hs : StrictConcaveOn ℝ D (fun x => V * (x / (Km + x) *
      (1 - Kl / (Kl + Km + x) * Real.exp (-(τ * (Km + x))))) - C*x) from
    ⟨hs.concaveOn, fun _ => hs⟩
  let m := Kl + Km
  have hm : 0 < m := by
    by_contra! bad
    exact hz (Prod.ext (by change Km = 0; unfold m at bad; linarith)
      (by change Kl = 0; unfold m at bad; linarith))
  let E := fun x => Real.exp (-(τ * (Km+x)))
  let a := fun x => x / (Km+x)
  let b := fun x => x / (m+x)
  let da := fun x => Km / (Km+x)^2
  let db := fun x => m / (m+x)^2
  let f := fun x => V * (a x - E x * (a x - b x)) - C*x
  let g := fun x => V * (da x - (E x * (-τ) * (a x - b x) + E x * (da x - db x))) - C
  have dE (x : ℝ) : HasDerivAt E (E x * (-τ)) x := by
    simpa [E] using (((hasDerivAt_id' x).const_add Km).const_mul τ).neg.exp
  have df (x : ℝ) (hx : 0 < Km+x) : HasDerivAt f (g x) x := by
    have hy : 0 < m+x := by unfold m; linarith
    have ha := ratioD hx
    have hb := ratioD hy
    exact (((ha.sub ((dE x).mul (ha.sub hb))).const_mul V).sub
      ((hasDerivAt_id' x).const_mul C)).congr_deriv (by simp [g,da,db,a,b])
  have heq : EqOn f (fun x => V * (x / (Km + x) *
      (1 - Kl / (Kl + Km + x) * Real.exp (-(τ * (Km + x))))) - C*x) D := by
    intro x hx
    have h := hx.2
    have h' := add_pos_of_pos_of_nonneg hm hx.1
    change V * (x / (Km+x) - E x * (x / (Km+x) - x / (m+x))) - C*x =
      V * (x / (Km + x) * (1 - Kl / (m+x) * E x)) - C*x
    field_simp
    unfold m
    ring
  apply StrictConcaveOn.congr _ heq
  apply strictConcaveOn_of_deriv2_neg' hD (fun x hx => (df x hx.2).continuousAt.continuousWithinAt)
  intro x hx
  have h := hx.2
  have hx0 := hx.1
  have h' := add_pos_of_pos_of_nonneg hm hx0
  have hfg : deriv f =ᶠ[𝓝 x] g := by
    filter_upwards [lt_mem_nhds (show -Km < x by linarith)] with y hy
    exact (df y (by linarith)).deriv
  have ha := ratioD h
  have hb := ratioD h'
  have hda := ratioDD h
  have hdb := ratioDD h'
  have dg := ((hda.sub ((((dE x).mul_const (-τ)).mul (ha.sub hb)).add
    ((dE x).mul (hda.sub hdb)))).const_mul V).sub_const C
  change deriv (deriv f) x < 0
  rw [hfg.deriv_eq]
  have dg' : deriv g x = V * (
      -2 * Km / (Km+x)^3 * (1 - E x * (1 + τ * (Km+x))) -
      2 * m / (m+x)^3 * E x * (1 + τ * (m+x)) -
      τ^2 * E x * (a x - b x)) := by
    apply HasDerivAt.deriv
    apply dg.congr_deriv
    simp only [Pi.sub_apply, a,b]
    field_simp
    ring
  rw [dg']
  have he : 0 < E x := Real.exp_pos _
  have h1 : 0 ≤ 1 - E x * (1 + τ * (Km+x)) := by
    apply sub_nonneg.mpr
    unfold E
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), mul_one, add_comm]
    exact Real.add_one_le_exp _
  have hab : 0 ≤ a x - b x := sub_nonneg.mpr
    (div_le_div_of_nonneg_left hx0 h (by unfold m; linarith))
  have hp : 0 < 2 * m / (m+x)^3 * E x * (1 + τ * (m+x)) := by positivity
  have hn : -2 * Km / (Km+x)^3 * (1 - E x * (1 + τ * (Km+x))) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hKm) (by positivity)) h1
  exact mul_neg_of_pos_of_neg hV (sub_neg.mpr ((sub_neg.mpr (hn.trans_lt hp)).trans_le
    (mul_nonneg (by positivity) hab)))
