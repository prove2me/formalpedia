-- Prove2me | solution 1 for ConvexRMDP.Supplement.theorem_4_2
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:57:13.202812+00:00
-- url     : https://prove2.me/submissions/d5c23071-8c5a-4271-9ed7-cc3be7962f3f

import Mathlib
import Definitions.hex_20.hex_25.Def_ConvexRMDP_RMDP_tOp
import Definitions.hex_e4.hex_8b.Def_ConvexRMDP_Supplement_robustOp

open ConvexRMDP
open ConvexRMDP.Supplement

/-- **Theorem 4.2** (Grand-Clément & Petrik, arXiv:2209.10187v2, p.14). Suppose that `ε > 0` and
`b ≥ log(|A|)/(ε(1−γ))`. Let `x̃⋆ ∈ ℝ^S` be an optimal solution to (4.7),
`max {∑_s x_s | 1 ≤ x_s ≤ t̃(x)_s, ∀ s}`, and let `ṽ⋆ = log_b(x̃⋆)`. Then `ṽ⋆_s ≤ v⋆_s ≤ ṽ⋆_s + ε` for each
`s ∈ S`, where `v⋆` is the fixed point of the robust Bellman operator `T` (p.14: "`v⋆`, the
fixed-point of `T`").

**Formalization Note.** "Optimal solution" is: feasible for (4.7) and objective-maximal among
feasible points; the conclusion is asserted for every such `x̃⋆` and every fixed point `v⋆` of
`T = robustOp`. `log_b(z) = log(z)/b` is the published `logB`. The regularization scalar satisfies
`b > 0` (standing assumption of §4; when `|A| = 1` the printed bound alone only gives `b ≥ 0`). `A` is
nonempty. -/
theorem solution {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (M : RMDP S A) (b ε : ℝ) (hb : 0 < b) (hε : 0 < ε)
    (hbε : Real.log (Fintype.card A) / (ε * (1 - M.γ)) ≤ b)
    (xt : S → ℝ) (hxt_feas : ∀ s, 1 ≤ xt s ∧ xt s ≤ M.tOp b xt s)
    (hxt_opt : ∀ x : S → ℝ, (∀ s, 1 ≤ x s ∧ x s ≤ M.tOp b x s) → ∑ s, x s ≤ ∑ s, xt s)
    (vs : S → ℝ) (hvs : robustOp M vs = vs) (s : S) :
    logB b (xt s) ≤ vs s ∧ vs s ≤ logB b (xt s) + ε := by
      classical
      have hγ0 := M.γ_pos
      have hγ1 := M.γ_lt_one
      have hA : (0:ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
      have hsimp : ∀ s a p, p ∈ M.U s a → (∀ s', 0 ≤ p s') ∧ ∑ s', p s' = 1 :=
        fun s a p hp => M.U_subset s a hp
      have hprod : ∀ (u : S → ℝ) (p : S → ℝ),
          ∏ s', Real.exp (b * u s') ^ (M.γ * p s') = Real.exp (b * M.γ * ∑ s', p s' * u s') := by
        intro u p
        have : ∀ s', Real.exp (b * u s') ^ (M.γ * p s') = Real.exp (b * M.γ * (p s' * u s')) := by
          intro s'; rw [← Real.exp_mul]; ring_nf
        simp_rw [this, ← Real.exp_sum, Finset.mul_sum]
      have hpos_prod : ∀ x : S → ℝ, (∀ s, 0 < x s) → ∀ p : S → ℝ, 0 ≤ ∏ s', x s' ^ (M.γ * p s') :=
        fun x hx p => Finset.prod_nonneg (fun i _ => Real.rpow_nonneg (hx i).le _)
      have hbdd : ∀ x : S → ℝ, (∀ s, 0 < x s) → ∀ s a,
          BddBelow ((fun p : S → ℝ => ∏ s', x s' ^ (M.γ * p s')) '' M.U s a) := by
        intro x hx s a
        exact ⟨0, by rintro _ ⟨p, _, rfl⟩; exact hpos_prod x hx p⟩
      have hne : ∀ (x : S → ℝ) s a,
          ((fun p : S → ℝ => ∏ s', x s' ^ (M.γ * p s')) '' M.U s a).Nonempty :=
        fun x s a => (M.U_nonempty s a).image _
      have homega : ∀ s a, M.omega b s a = Real.exp (b * M.r s a) / Fintype.card A := fun _ _ => rfl
      have homega_nn : ∀ s a, 0 ≤ M.omega b s a := fun s a => by rw [homega]; positivity
      have hmono : ∀ x y : S → ℝ, (∀ s, 0 < x s) → (∀ s, x s ≤ y s) →
          ∀ s, M.tOp b x s ≤ M.tOp b y s := by
        intro x y hx hxy s
        unfold RMDP.tOp
        apply Finset.sum_le_sum; intro a _
        apply mul_le_mul_of_nonneg_left _ (homega_nn s a)
        apply le_csInf (hne y s a)
        rintro _ ⟨p, hp, rfl⟩
        refine le_trans (csInf_le (hbdd x hx s a) ⟨p, hp, rfl⟩) ?_
        apply Finset.prod_le_prod (fun i _ => Real.rpow_nonneg (hx i).le _)
        intro i _
        exact Real.rpow_le_rpow (hx i).le (hxy i) (mul_nonneg hγ0.le ((hsimp s a p hp).1 i))
      have hfix : ∀ s, ∃ a, vs s = M.r s a + M.γ * M.worst vs s a := by
        intro s
        obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := A))
          (fun a => M.r s a + M.γ * M.worst vs s a)
        exact ⟨a, by rw [← ha]; exact (congrFun hvs s).symm⟩
      have hle : ∀ s a, M.r s a + M.γ * M.worst vs s a ≤ vs s := by
        intro s a
        rw [← congrFun hvs s]
        exact Finset.le_sup' (fun a => M.r s a + M.γ * M.worst vs s a) (Finset.mem_univ a)
      have hwbdd : ∀ s a, BddBelow ((fun p : S → ℝ => ∑ s', p s' * vs s') '' M.U s a) := by
        intro s a
        refine ⟨-(∑ s', |vs s'|), ?_⟩
        rintro _ ⟨p, hp, rfl⟩
        have h1 := hsimp s a p hp
        calc -(∑ s', |vs s'|) = ∑ s', p s' * (-(∑ s', |vs s'|)) := by
              rw [← Finset.sum_mul, h1.2, one_mul]
          _ ≤ ∑ s', p s' * vs s' := by
              apply Finset.sum_le_sum; intro i _
              apply mul_le_mul_of_nonneg_left _ (h1.1 i)
              have : |vs i| ≤ ∑ s', |vs s'| :=
                Finset.single_le_sum (f := fun s' => |vs s'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
              linarith [neg_abs_le (vs i)]
      have hxexp : ∀ s, xt s = Real.exp (b * logB b (xt s)) := by
        intro s; unfold logB; rw [mul_div_cancel₀ _ hb.ne']
        exact (Real.exp_log (by linarith [(hxt_feas s).1])).symm
      have hxpos : ∀ s, 0 < xt s := fun s => by linarith [(hxt_feas s).1]
      -- upper bound on tOp
      have hU : ∀ (d η : ℝ), 0 < η → ∀ s,
          M.tOp b (fun s' => Real.exp (b * (vs s' + d))) s ≤ Real.exp (b * (vs s + M.γ * d + η)) := by
        intro d η hη s
        unfold RMDP.tOp
        calc ∑ a, M.omega b s a * sInf ((fun p : S → ℝ => ∏ s', (fun s' => Real.exp (b * (vs s' + d))) s' ^ (M.γ * p s')) '' M.U s a)
            ≤ ∑ _a : A, Real.exp (b * (vs s + M.γ * d + η)) / Fintype.card A := by
              apply Finset.sum_le_sum; intro a _
              have hlt : M.worst vs s a < M.worst vs s a + η / M.γ := by
                have : 0 < η / M.γ := div_pos hη hγ0
                linarith
              obtain ⟨_, ⟨p, hp, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt ((M.U_nonempty s a).image _) hlt
              have h1 : sInf ((fun p : S → ℝ => ∏ s', (fun s' => Real.exp (b * (vs s' + d))) s' ^ (M.γ * p s')) '' M.U s a)
                  ≤ Real.exp (b * M.γ * ∑ s', p s' * (vs s' + d)) := by
                refine (csInf_le (hbdd _ (fun _ => Real.exp_pos _) s a) ⟨p, hp, rfl⟩).trans (le_of_eq ?_)
                exact hprod (fun s' => vs s' + d) p
              have hsum : ∑ s', p s' * (vs s' + d) = ∑ s', p s' * vs s' + d := by
                simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, (hsimp s a p hp).2, one_mul]
              rw [hsum] at h1
              have hγη : M.γ * (∑ s', p s' * vs s') ≤ M.γ * M.worst vs s a + η := by
                have := mul_lt_mul_of_pos_left hlt hγ0
                rw [mul_add, mul_div_cancel₀ _ hγ0.ne'] at this
                linarith
              have key : M.r s a + M.γ * (∑ s', p s' * vs s' + d) ≤ vs s + M.γ * d + η := by
                have := hle s a
                nlinarith
              rw [homega, div_mul_eq_mul_div]
              apply div_le_div_of_nonneg_right _ hA.le
              calc Real.exp (b * M.r s a) * sInf _ ≤ Real.exp (b * M.r s a) * Real.exp (b * M.γ * (∑ s', p s' * vs s' + d)) :=
                    mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
                _ = Real.exp (b * (M.r s a + M.γ * (∑ s', p s' * vs s' + d))) := by
                    rw [← Real.exp_add]; ring_nf
                _ ≤ Real.exp (b * (vs s + M.γ * d + η)) :=
                    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left key hb.le)
          _ = Real.exp (b * (vs s + M.γ * d + η)) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp
      constructor
      · -- lower bound
        by_contra hcon
        rw [not_le] at hcon
        obtain ⟨s0, _, hs0⟩ := Finset.exists_max_image Finset.univ
          (fun s => logB b (xt s) - vs s) ⟨s, Finset.mem_univ s⟩
        set d := logB b (xt s0) - vs s0 with hd
        have hdpos : 0 < d := by have := hs0 s (Finset.mem_univ s); linarith
        have hxle : ∀ s', xt s' ≤ Real.exp (b * (vs s' + d)) := by
          intro s'
          rw [hxexp s']
          apply Real.exp_le_exp.mpr
          apply mul_le_mul_of_nonneg_left _ hb.le
          have := hs0 s' (Finset.mem_univ s'); linarith
        have hη : 0 < (1 - M.γ) * d / 2 := by
          have : 0 < 1 - M.γ := by linarith
          positivity
        have h1 := (hxt_feas s0).2
        have h2 := hmono xt _ hxpos hxle s0
        have h3 := hU d _ hη s0
        have h4 : xt s0 ≤ Real.exp (b * (vs s0 + M.γ * d + (1 - M.γ) * d / 2)) := by linarith
        rw [hxexp s0, Real.exp_le_exp] at h4
        have h5 := le_of_mul_le_mul_left h4 hb
        nlinarith
      · -- upper bound
        have hlogA : Real.log (Fintype.card A) ≤ b * (ε * (1 - M.γ)) := by
          have : 0 < ε * (1 - M.γ) := mul_pos hε (by linarith)
          rwa [div_le_iff₀ this] at hbε
        have hone : ∀ s, 1 ≤ M.tOp b (fun _ => 1) s := by
          intro s
          unfold RMDP.tOp
          have hI : ∀ a, 1 ≤ sInf ((fun p : S → ℝ => ∏ s', (fun _ : S => (1:ℝ)) s' ^ (M.γ * p s')) '' M.U s a) := by
            intro a
            apply le_csInf (hne _ s a)
            rintro _ ⟨p, _, rfl⟩
            simp
          calc (1:ℝ) = ∑ _a : A, 1 / (Fintype.card A : ℝ) := by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp
            _ ≤ _ := by
              apply Finset.sum_le_sum; intro a _
              have hw : 1 / (Fintype.card A : ℝ) ≤ M.omega b s a := by
                rw [homega]
                apply div_le_div_of_nonneg_right _ hA.le
                exact Real.one_le_exp (mul_nonneg hb.le (M.r_nonneg s a))
              calc 1 / (Fintype.card A : ℝ) ≤ M.omega b s a := hw
                _ = M.omega b s a * 1 := (mul_one _).symm
                _ ≤ _ := mul_le_mul_of_nonneg_left (hI a) (homega_nn s a)
        have hlow : ∀ s, Real.exp (b * (vs s - ε)) ≤
            M.tOp b (fun s' => Real.exp (b * (vs s' - ε))) s := by
          intro s
          obtain ⟨a, ha⟩ := hfix s
          unfold RMDP.tOp
          have hI : Real.exp (b * M.γ * (M.worst vs s a - ε)) ≤
              sInf ((fun p : S → ℝ => ∏ s', (fun s' => Real.exp (b * (vs s' - ε))) s' ^ (M.γ * p s')) '' M.U s a) := by
            apply le_csInf (hne _ s a)
            rintro _ ⟨p, hp, rfl⟩
            have e := hprod (fun s' => vs s' - ε) p
            simp only at e ⊢
            rw [e]
            apply Real.exp_le_exp.mpr
            have hsum : ∑ s', p s' * (vs s' - ε) = ∑ s', p s' * vs s' - ε := by
              simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, (hsimp s a p hp).2, one_mul]
            rw [hsum]
            have : M.worst vs s a ≤ ∑ s', p s' * vs s' := csInf_le (hwbdd s a) ⟨p, hp, rfl⟩
            have hbg : 0 ≤ b * M.γ := by positivity
            nlinarith
          have hterm_nn : ∀ a', 0 ≤ M.omega b s a' * sInf ((fun p : S → ℝ => ∏ s', (fun s' => Real.exp (b * (vs s' - ε))) s' ^ (M.γ * p s')) '' M.U s a') := by
            intro a'
            apply mul_nonneg (homega_nn s a')
            apply le_csInf (hne _ s a')
            rintro _ ⟨p, _, rfl⟩
            exact hpos_prod _ (fun _ => Real.exp_pos _) p
          refine le_trans ?_ (Finset.single_le_sum (fun a' _ => hterm_nn a') (Finset.mem_univ a))
          refine le_trans ?_ (mul_le_mul_of_nonneg_left hI (homega_nn s a))
          rw [homega, div_mul_eq_mul_div, le_div_iff₀ hA, ← Real.exp_add]
          have hc : (Fintype.card A : ℝ) ≤ Real.exp (b * (ε * (1 - M.γ))) := by
            rw [← Real.exp_log hA]; exact Real.exp_le_exp.mpr hlogA
          calc Real.exp (b * (vs s - ε)) * Fintype.card A
              ≤ Real.exp (b * (vs s - ε)) * Real.exp (b * (ε * (1 - M.γ))) :=
                mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le
            _ = Real.exp (b * M.r s a + b * M.γ * (M.worst vs s a - ε)) := by
                rw [← Real.exp_add, ha]; ring_nf
        set x : S → ℝ := fun s => max 1 (Real.exp (b * (vs s - ε))) with hxdef
        have hxpos' : ∀ s, 0 < x s := fun s => lt_of_lt_of_le one_pos (le_max_left _ _)
        have hxfeas : ∀ s, x s ≤ M.tOp b x s := by
          intro s
          apply max_le
          · exact (hone s).trans (hmono _ _ (fun _ => one_pos) (fun s' => le_max_left _ _) s)
          · exact (hlow s).trans (hmono _ _ (fun _ => Real.exp_pos _) (fun s' => le_max_right _ _) s)
        set y : S → ℝ := fun s => max (xt s) (x s) with hydef
        have hyfeas : ∀ s, 1 ≤ y s ∧ y s ≤ M.tOp b y s := by
          intro s
          refine ⟨(hxt_feas s).1.trans (le_max_left _ _), max_le ?_ ?_⟩
          · exact (hxt_feas s).2.trans (hmono _ _ hxpos (fun s' => le_max_left _ _) s)
          · exact (hxfeas s).trans (hmono _ _ hxpos' (fun s' => le_max_right _ _) s)
        have hopt := hxt_opt y hyfeas
        have hxs : x s ≤ xt s := by
          by_contra hc
          rw [not_le] at hc
          have : ∑ s, xt s < ∑ s, y s :=
            Finset.sum_lt_sum (fun i _ => le_max_left _ _)
              ⟨s, Finset.mem_univ s, lt_of_lt_of_le hc (le_max_right _ _)⟩
          linarith
        have h1 : Real.exp (b * (vs s - ε)) ≤ xt s := (le_max_right _ _).trans hxs
        rw [← Real.le_log_iff_exp_le (hxpos s)] at h1
        unfold logB
        have : vs s - ε ≤ Real.log (xt s) / b := by
          rw [le_div_iff₀ hb]; linarith
        linarith
