-- Prove2me | solution 1 for HumanAIProd.proposition_B_1
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T18:57:01.475167+00:00
-- url     : https://prove2.me/submissions/7a27a1d3-b69f-4d6d-8e6b-46f461356d43

import Mathlib
import Definitions.hex_b5.hex_e4.Def_HumanAIProd_Model

open HumanAIProd Set Filter

private lemma sorted {N : ℕ} {s : ℕ → ℝ} (hs : ∀ i, 1 ≤ i → i < N → s i ≤ s (i+1))
    {i k : ℕ} (hi : 1 ≤ i) (hik : i ≤ k) (hk : k ≤ N) : s i ≤ s k := by
  induction k, hik using Nat.le_induction with
  | base => exact le_rfl
  | succ k hik ih => exact (ih (by omega)).trans (hs k (by omega) (by omega))

private lemma positiveSlope {f : ℝ → ℝ} {u : ℝ} (hc : ConcaveOn ℝ (Ici u) f)
    (hm : StrictMonoOn f (Ici u)) (hd : Differentiable ℝ f) (x : ℝ) (hx : u ≤ x) :
    0 < deriv f x := by
  have hy : x < x+1 := by linarith
  have h := hc.slope_le_deriv hx (hx.trans hy.le) hy (hd x)
  rw [slope_def_field] at h
  exact (div_pos (sub_pos.2 (hm hx (hx.trans hy.le) hy)) (sub_pos.2 hy)).trans_le h

private lemma crossing {f : ℝ → ℝ} {u v C D : ℝ} (hc : ConcaveOn ℝ (Ici u) f)
    (hm : StrictMonoOn f (Ici u)) (hd : Differentiable ℝ f) (hv : u ≤ v)
    (hs : Tendsto f atTop atTop ∨ Tendsto (deriv f) atTop (nhds 0)) (hC : 0 < C) (hD : 0 < D) :
    ∃ t, v < t ∧ ∀ x, v < x → (0 < C - deriv f x * D / (f x - f v) ↔ t < x) := by
  let F := fun x => C * (f x-f v) - deriv f x * D
  have hanti := hc.antitoneOn_deriv (fun x _ => hd x)
  have inc : StrictMonoOn F (Ici u) := by
    intro x hx y hy hxy
    unfold F
    linarith only [mul_lt_mul_of_pos_left (hm hx hy hxy) hC,
      mul_le_mul_of_nonneg_right (hanti hx hy hxy.le) hD.le]
  have h0 : F v < 0 := by
    simpa [F] using neg_neg_of_pos (mul_pos (positiveSlope hc hm hd v hv) hD)
  obtain ⟨b,hb,hb'⟩ : ∃ b, v < b ∧ 0 < F b := by
    rcases hs with hs|hs
    · obtain ⟨b,hb,hb'⟩ := ((eventually_gt_atTop v).and
        (hs.eventually (eventually_gt_atTop (f v+deriv f v*D/C)))).exists
      refine ⟨b,hb,sub_pos.2 ?_⟩
      apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right (hanti hv (hv.trans hb.le) hb.le) hD.le)
      exact (div_lt_iff₀' hC).mp (by linarith)
    · have h1 : v < v+1 := by linarith
      have h2 := hm hv (hv.trans h1.le) h1
      obtain ⟨b,hb,hb'⟩ := ((eventually_gt_atTop (v+1)).and (hs.eventually
        (gt_mem_nhds (div_pos (mul_pos hC (sub_pos.2 h2)) hD)))).exists
      refine ⟨b,h1.trans hb,sub_pos.2 ?_⟩
      exact ((lt_div_iff₀ hD).1 hb').trans (mul_lt_mul_of_pos_left (sub_lt_sub_right
        (hm (hv.trans h1.le) (hv.trans (h1.trans hb).le) hb) _) hC)
  let g := fun x => Real.exp (-(C/D)*x) * (f x-f v)
  let g' := fun x => Real.exp (-(C/D)*x) * (-F x / D)
  have derivG (x : ℝ) : HasDerivAt g (g' x) x := by
    convert! ((hasDerivAt_id' x).const_mul (-(C/D))).exp.mul ((hd x).hasDerivAt.sub_const (f v)) using 1
    dsimp [g',F]
    field_simp
    ring
  have gl : 0 < g' v := mul_pos (Real.exp_pos _) (div_pos (neg_pos.mpr h0) hD)
  have gr : g' b < 0 := mul_neg_of_pos_of_neg (Real.exp_pos _) (div_neg_of_neg_of_pos (neg_neg_of_pos hb') hD)
  obtain ⟨t,ht,hgt⟩ := exists_hasDerivWithinAt_eq_of_lt_of_gt hb.le
    (fun x _ => (derivG x).hasDerivWithinAt) gl gr
  have ht' : F t = 0 := by
    simp [g',hD.ne'] at hgt
    exact hgt
  refine ⟨t,ht.1,fun x hx => ?_⟩
  have hf := sub_pos.2 (hm hv (hv.trans hx.le) hx)
  rw [sub_pos,div_lt_iff₀ hf,← sub_pos]
  change 0 < F x ↔ _
  rw [← ht',inc.lt_iff_lt (hv.trans ht.1.le) (hv.trans hx.le)]

theorem solution (p φ b w lam : ℝ → ℝ) (γ : ℝ) (m : ℕ) (s : ℕ → ℝ) (g0 : ℝ)
    (hγ : 0 < γ) (hp : IsProductionFn p γ) (hh : IsInteraction (fun s a => φ (b s + w a)))
    (hb : StrictMonoOn b (Ici 0)) (hw : StrictMonoOn w (Ici 0))
    (hφ : StrictMono φ) (hφd : Differentiable ℝ φ) (hlam : IsTransition lam)
    (hm : 1 ≤ m) (hs0 : 0 ≤ s 1) (hs : ∀ i, 1 ≤ i → i < m → s i < s (i + 1))
    (hconc : ConcaveOn ℝ (Ici (b 0 + w 0)) (p ∘ φ))
    (hcond : Tendsto (p ∘ φ) atTop atTop ∨
      ((∀ u, b 0 + w 0 ≤ u → 0 < deriv (p ∘ φ) u) ∧ Tendsto (deriv (p ∘ φ)) atTop (nhds 0)))
    (hg0 : IsGEnd (fun s a => φ (b s + w a)) (xstar p γ) (s m) g0)
    (hbu : ∀ M : ℝ, ∃ t, 0 ≤ t ∧ M < b t) (hw' : 0 < deriv w g0) :
    ∃ sbar : ℝ, s m < sbar ∧ ∀ t : ℝ, s m < t →
      (0 < deltaGap p (fun s a => φ (b s + w a)) lam (xstar p γ) s m t g0 ↔ sbar < t) := by
  let f := p ∘ φ
  let u := b 0 + w 0
  let z := fun t => b t+w g0
  let L := fun j : ℕ => xstar p γ - φ (z (s j))
  let C := ∑ j ∈ Finset.Icc 1 m,
    -(deriv (fun a => lam (xstar p γ - φ (b (s j) + w a))) g0) / lam (L j)
  have fd : Differentiable ℝ f := hp.diff.comp hφd
  have fm : StrictMonoOn f (Ici u) := by
    rcases hcond with h|h
    · intro x hx y hy hxy
      obtain ⟨t,ht,ht'⟩ := ((eventually_gt_atTop y).and (h.eventually (eventually_gt_atTop (f y)))).exists
      have hsl := hconc.slope_anti_adjacent hx ((show u ≤ y from hy).trans ht.le) hxy ht
      exact sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.2 hxy)).mp
        ((div_pos (sub_pos.2 ht') (sub_pos.2 ht)).trans_le hsl))
    · exact strictMonoOn_of_deriv_pos (convex_Ici _) fd.continuous.continuousOn
        (fun x hx => h.1 x (interior_subset hx))
  have h0 : 0 ∈ Ici (0:ℝ) := mem_Ici.mpr le_rfl
  have hu (t : ℝ) (ht : 0 ≤ t) : u ≤ z t := add_le_add (hb.monotoneOn h0 ht ht)
    (hw.monotoneOn h0 hg0.1 hg0.1)
  have s0 (j : ℕ) (hj : j ∈ Finset.Icc 1 m) : 0 ≤ s j := hs0.trans
    (sorted (fun i hi hi' => (hs i hi hi').le) le_rfl (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2)
  have sm := s0 m (Finset.mem_Icc.mpr ⟨hm,le_rfl⟩)
  have hwD := (differentiableAt_of_deriv_ne_zero hw'.ne').hasDerivAt
  have hval : φ (z (s m)) = xstar p γ := hg0.2
  have hC : 0 < C := by
    apply Finset.sum_pos _ ⟨m,Finset.mem_Icc.mpr ⟨hm,le_rfl⟩⟩
    intro j hj
    have hj0 := s0 j hj
    have hjm := sorted (fun i hi hi' => (hs i hi hi').le)
      (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2 le_rfl
    have hL : 0 ≤ L j := sub_nonneg.2 ((hφ.monotone (add_le_add_left
      (hb.monotoneOn hj0 sm hjm) _)).trans hval.le)
    have hP : 0 ≤ deriv φ (z (s j)) := hφ.monotone.deriv_nonneg
    have hP' : 0 < deriv φ (z (s j)) := by
      have h := positiveSlope hconc fm fd _ (hu (s j) hj0)
      change 0 < deriv (p ∘ φ) (z (s j)) at h
      rw [deriv_comp _ (hp.diff _) (hφd _)] at h
      exact hP.lt_of_ne (fun he => by rw [← he, mul_zero] at h; exact lt_irrefl _ h)
    have hφ' := (hφd (z (s j))).hasDerivAt.comp g0 (hwD.const_add (b (s j)))
    have hrate : HasDerivAt (fun a => lam (xstar p γ - φ (b (s j) + w a)))
        (deriv lam (L j) * -(deriv φ (z (s j))*deriv w g0)) g0 :=
      (hlam.diff (L j)).hasDerivAt.comp g0 (hφ'.const_sub (xstar p γ))
    rw [hrate.deriv, mul_neg, neg_neg]
    exact div_pos (mul_pos (positiveSlope hlam.concave hlam.mono hlam.diff _ hL)
      (mul_pos hP' hw')) (hlam.pos _ hL)
  obtain ⟨r,hr,hiff⟩ := crossing hconc fm fd (hu (s m) sm) (hcond.imp_right And.right) hC hw'
  obtain ⟨T,hT,hT'⟩ := hbu (r-w g0)
  have hTr : r < z T := by unfold z; linarith
  have hsm : s m ≤ T := by
    by_contra! hn
    exact (hr.trans hTr).not_ge (add_le_add_left (hb hT sm hn).le _)
  obtain ⟨t,ht,ht'⟩ := intermediate_value_Icc hsm (hh.diff_s g0).continuous.continuousOn
    (show φ r ∈ Icc (φ (z (s m))) (φ (z T)) from ⟨(hφ hr).le,(hφ hTr).le⟩)
  have htr : z t = r := hφ.injective ht'
  have ht0 := sm.trans ht.1
  have zmono : StrictMonoOn z (Ici 0) := fun x hx y hy hxy => add_lt_add_left (hb hx hy hxy) _
  refine ⟨t,(zmono.lt_iff_lt sm ht0).mp (htr.symm ▸ hr),fun y hy => ?_⟩
  have hy0 := sm.trans hy.le
  have he : HasDerivAt (fun a => p (φ (b y+w a))) (deriv f (z y)*deriv w g0) g0 :=
    by
      have d := (fd (z y)).hasDerivAt.comp g0 (hwD.const_add (b y))
      exact d
  unfold deltaGap
  rw [he.deriv]
  have hpv : p (xstar p γ) = f (z (s m)) := congrArg p hval.symm
  rw [hpv,← zmono.lt_iff_lt ht0 hy0,htr]
  exact hiff _ (zmono sm hy0 hy)
