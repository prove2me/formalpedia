-- Prove2me | solution 1 for DualityStability.StrongDuality.Supplement.theorem_4
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:24:44.917527+00:00
-- url     : https://prove2.me/submissions/8b974bd4-7613-4aeb-8117-6c755bb2061e

import Definitions.hex_4e.hex_99.Def_DualityStability_StrongDuality_Supplement_Solution

open DualityStability
open DualityStability.StrongDuality
open DualityStability.StrongDuality.Supplement

open DualityStability.StrongDuality

variable {E E' F F' : Type*}
  [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
  [TopologicalSpace E'] [AddCommGroup E'] [Module ℝ E']
  [IsTopologicalAddGroup E'] [ContinuousSMul ℝ E'] [LocallyConvexSpace ℝ E'] [T2Space E']
  [TopologicalSpace F] [AddCommGroup F] [Module ℝ F]
  [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F] [T2Space F]
  [TopologicalSpace F'] [AddCommGroup F'] [Module ℝ F']
  [IsTopologicalAddGroup F'] [ContinuousSMul ℝ F'] [LocallyConvexSpace ℝ F'] [T2Space F']

/-- Theorem 4, p. 179: if (P) and (P*) are both stably set, then both have solutions and
`+∞ > min (P) = max (P*) > -∞`. -/
theorem solution (p : Program E E' F F')
    (hP : StablySet p.h) (hD : StablySet p.dualH) :
    (∃ x : E, IsPrimalSolution p x) ∧ (∃ y' : F', IsDualSolution p y') ∧
      p.h 0 = p.dualValue ∧ p.h 0 ≠ ⊤ ∧ p.h 0 ≠ ⊥ := by
        set_option maxHeartbeats 1200000 in
          classical
          have hfn : ∀ x', p.fstar x' ≠ ⊥ := by
            intro x'
            obtain ⟨x, hx⟩ := p.f_some_finite
            have hf : (p.ePair.pair x x' : EReal) - p.f x ≠ ⊥ := by
              rw [sub_eq_add_neg, EReal.add_ne_bot_iff]
              exact ⟨EReal.coe_ne_bot _, by simpa using hx⟩
            exact ne_bot_of_le_ne_bot hf (le_iSup (fun x => (p.ePair.pair x x' : EReal) - p.f x) x)
          have hgn : ∀ y', p.gstar y' ≠ ⊤ := by
            intro y'
            obtain ⟨y, hy⟩ := p.g_some_finite
            have hg : (p.fPair.pair y y' : EReal) - p.g y ≠ ⊤ := by
              apply EReal.add_ne_top (EReal.coe_ne_top _) (by simpa using hy)
            exact ne_top_of_le_ne_top hg (iInf_le (fun y => (p.fPair.pair y y' : EReal) - p.g y) y)
          have hprn : ∀ z x, p.primalAt z x ≠ ⊥ := by
            intro z x
            rw [Program.primalAt, sub_eq_add_neg, EReal.add_ne_bot_iff]
            exact ⟨p.f_no_neg_inf x, by simpa using p.g_no_pos_inf (p.A x - z)⟩
          have hdn : ∀ y', p.dualAt y' ≠ ⊤ := by
            intro y'
            exact EReal.add_ne_top (hgn y') (by simpa using hfn (p.Astar y'))
          have hd0 : p.dualH 0 = -p.dualValue := by
            have hi : -p.dualValue = ⨅ y', -p.dualAt y' :=
              EReal.negOrderIso.map_iSup _
            rw [hi]
            unfold Program.dualH
            simp only [sub_zero]
            apply iInf_congr
            intro y'
            simp only [Program.dualH, Program.dualAt, sub_zero]
            simpa only [sub_eq_add_neg, neg_neg] using
              (EReal.neg_sub (Or.inr (hfn (p.Astar y'))) (Or.inl (hgn y'))).symm
          have hdv : p.dualValue ≠ ⊥ := by
            have hh := hD.1
            rw [hd0] at hh
            simpa using hh.ne
          have hweakAt : ∀ x y', p.dualAt y' ≤ p.primalAt 0 x := by
            intro x y'
            have hg := iInf_le (fun y => (p.fPair.pair y y' : EReal) - p.g y) (p.A x)
            have hf := le_iSup (fun x => (p.ePair.pair x (p.Astar y') : EReal) - p.f x) x
            change p.gstar y' ≤ _ at hg
            change _ ≤ p.fstar (p.Astar y') at hf
            calc
              p.dualAt y' ≤ ((p.fPair.pair (p.A x) y' : EReal) - p.g (p.A x)) -
                  ((p.ePair.pair x (p.Astar y') : EReal) - p.f x) := EReal.sub_le_sub hg hf
              _ = p.primalAt 0 x := by
                rw [p.adjoint]
                simp only [Program.primalAt, sub_zero]
                rcases eq_or_ne (p.f x) ⊤ with hfx | hfx
                · rw [hfx, EReal.sub_top, EReal.sub_bot (by
                    exact EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _, by simpa using p.g_no_pos_inf (p.A x)⟩),
                    EReal.top_sub (p.g_no_pos_inf _)]
                rcases eq_or_ne (p.g (p.A x)) ⊥ with hgy | hgy
                · rw [hgy, EReal.coe_sub_bot, EReal.top_sub, EReal.sub_bot (p.f_no_neg_inf _)]
                  exact EReal.add_ne_top (EReal.coe_ne_top _) (by simpa using p.f_no_neg_inf x)
                lift p.f x to ℝ using ⟨hfx, p.f_no_neg_inf x⟩ with a ha
                lift p.g (p.A x) to ℝ using ⟨p.g_no_pos_inf _, hgy⟩ with b hb
                norm_cast
                ring
          have hweak : p.dualValue ≤ p.h 0 := by
            exact iSup_le fun y' => le_iInf fun x => hweakAt x y'
          have hpbot : p.h 0 ≠ ⊥ := ne_bot_of_le_ne_bot hdv hweak
          have hptop : p.h 0 ≠ ⊤ := hP.1.ne
          have hdtop : p.dualValue ≠ ⊤ := ne_top_of_le_ne_top hptop hweak
          have hfiniteP : ∃ r : ℝ, p.h 0 = (r : EReal) := by
            exact ⟨(p.h 0).toReal, (EReal.coe_toReal hptop hpbot).symm⟩
          have hfiniteD : ∃ r : ℝ, p.dualH 0 = (r : EReal) := by
            rw [hd0]
            exact ⟨(-p.dualValue).toReal, (EReal.coe_toReal (by simpa using hdv) (by simpa using hdtop)).symm⟩
          have hprfinite : ∀ z x, p.primalAt z x ≠ ⊤ ↔
              p.f x ≠ ⊤ ∧ p.g (p.A x - z) ≠ ⊥ := by
            intro z x
            rw [Program.primalAt, sub_eq_add_neg,
              EReal.add_ne_top_iff_ne_top₂ (p.f_no_neg_inf _) (by simpa using p.g_no_pos_inf _)]
            simp
          have hstrict : Convex ℝ {q : F × ℝ | p.h q.1 < (q.2 : EReal)} := by
            intro q₁ h₁ q₂ h₂ a b ha hb hab
            change (⨅ x, p.primalAt q₁.1 x) < (q₁.2 : EReal) at h₁
            change (⨅ x, p.primalAt q₂.1 x) < (q₂.2 : EReal) at h₂
            obtain ⟨x₁, hx₁⟩ := iInf_lt_iff.mp h₁
            obtain ⟨x₂, hx₂⟩ := iInf_lt_iff.mp h₂
            obtain ⟨hf₁, hg₁⟩ := (hprfinite q₁.1 x₁).mp (ne_top_of_lt hx₁)
            obtain ⟨hf₂, hg₂⟩ := (hprfinite q₂.1 x₂).mp (ne_top_of_lt hx₂)
            let r₁ := (p.f x₁).toReal
            let r₂ := (p.f x₂).toReal
            let s₁ := (-p.g (p.A x₁ - q₁.1)).toReal
            let s₂ := (-p.g (p.A x₂ - q₂.1)).toReal
            have hr₁ : (r₁ : EReal) = p.f x₁ := EReal.coe_toReal hf₁ (p.f_no_neg_inf _)
            have hr₂ : (r₂ : EReal) = p.f x₂ := EReal.coe_toReal hf₂ (p.f_no_neg_inf _)
            have hs₁ : (s₁ : EReal) = -p.g (p.A x₁ - q₁.1) :=
              EReal.coe_toReal (by simpa using hg₁) (by simpa using p.g_no_pos_inf _)
            have hs₂ : (s₂ : EReal) = -p.g (p.A x₂ - q₂.1) :=
              EReal.coe_toReal (by simpa using hg₂) (by simpa using p.g_no_pos_inf _)
            have ht₁ : r₁ + s₁ < q₁.2 := by
              have he : p.primalAt q₁.1 x₁ = ((r₁ + s₁ : ℝ) : EReal) := by
                simp only [Program.primalAt, sub_eq_add_neg, EReal.coe_add, hr₁, hs₁]
              exact_mod_cast he ▸ hx₁
            have ht₂ : r₂ + s₂ < q₂.2 := by
              have he : p.primalAt q₂.1 x₂ = ((r₂ + s₂ : ℝ) : EReal) := by
                simp only [Program.primalAt, sub_eq_add_neg, EReal.coe_add, hr₂, hs₂]
              exact_mod_cast he ▸ hx₂
            have hf := p.f_convex (show (x₁, r₁) ∈ {q : E × ℝ | p.f q.1 ≤ (q.2 : EReal)} from hr₁.ge)
              (show (x₂, r₂) ∈ {q : E × ℝ | p.f q.1 ≤ (q.2 : EReal)} from hr₂.ge) ha hb hab
            have hg := p.g_concave
              (show (p.A x₁ - q₁.1, s₁) ∈ {q : F × ℝ | -p.g q.1 ≤ (q.2 : EReal)} from hs₁.ge)
              (show (p.A x₂ - q₂.1, s₂) ∈ {q : F × ℝ | -p.g q.1 ≤ (q.2 : EReal)} from hs₂.ge) ha hb hab
            change p.f (a • x₁ + b • x₂) ≤ ((a * r₁ + b * r₂ : ℝ) : EReal) at hf
            change -p.g (a • (p.A x₁ - q₁.1) + b • (p.A x₂ - q₂.1)) ≤
              ((a * s₁ + b * s₂ : ℝ) : EReal) at hg
            have he : p.A (a • x₁ + b • x₂) - (a • q₁.1 + b • q₂.1) =
                a • (p.A x₁ - q₁.1) + b • (p.A x₂ - q₂.1) := by
              simp only [map_add, map_smul, smul_sub]
              abel
            change p.h (a • q₁.1 + b • q₂.1) < ((a * q₁.2 + b * q₂.2 : ℝ) : EReal)
            calc
              p.h (a • q₁.1 + b • q₂.1) ≤ p.primalAt (a • q₁.1 + b • q₂.1) (a • x₁ + b • x₂) :=
                iInf_le _ _
              _ ≤ ((a * r₁ + b * r₂ + (a * s₁ + b * s₂) : ℝ) : EReal) := by
                rw [Program.primalAt, he]
                simpa only [sub_eq_add_neg, EReal.coe_add] using add_le_add hf hg
              _ < ((a * q₁.2 + b * q₂.2 : ℝ) : EReal) := by
                apply EReal.coe_lt_coe_iff.mpr
                have hta : 0 < a * (q₁.2 - (r₁ + s₁)) + b * (q₂.2 - (r₂ + s₂)) := by
                  by_cases haz : a = 0
                  · subst a
                    simp only [zero_add] at hab
                    subst b
                    linarith
                  · exact add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne ha (Ne.symm haz)) (by linarith))
                      (mul_nonneg hb (by linarith))
                nlinarith only [hta]
          obtain ⟨r, hr⟩ := hfiniteP
          have hslope : ∀ (z : F) (a t δ : ℝ), 0 < a → 0 < δ →
              p.h (a • z) < ((r + a * t : ℝ) : EReal) →
              rightDerivative p.h r z ≤ ((t + δ : ℝ) : EReal) := by
            intro z a t δ ha hδ hend
            unfold rightDerivative
            apply Filter.liminf_le_of_frequently_le'
            have hev : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < ε ∧ ε < a := by
              filter_upwards [self_mem_nhdsWithin,
                (show ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), ε < a from
                  nhdsWithin_le_nhds (eventually_lt_nhds ha))] with ε hε hεa
              exact ⟨hε, hεa⟩
            apply Filter.Eventually.frequently
            filter_upwards [hev] with ε hε
            have hratio : 0 < ε / a := div_pos hε.1 ha
            have hratio₁ : ε / a < 1 := (div_lt_one ha).mpr hε.2
            have hzero : (0, r + ε * δ) ∈ {q : F × ℝ | p.h q.1 < (q.2 : EReal)} := by
              change p.h 0 < ((r + ε * δ : ℝ) : EReal)
              rw [hr]
              exact EReal.coe_lt_coe_iff.mpr (by nlinarith only [hε.1, hδ])
            have hh := hstrict hzero
              (show (a • z, r + a * t) ∈ {q : F × ℝ | p.h q.1 < (q.2 : EReal)} from hend)
              (sub_nonneg.mpr hratio₁.le) hratio.le (sub_add_cancel 1 (ε / a))
            have hz : (1 - ε / a) • (0 : F) + (ε / a) • (a • z) = ε • z := by
              simp only [smul_zero, zero_add, smul_smul, div_mul_cancel₀ _ ha.ne']
            have ht : (1 - ε / a) * (r + ε * δ) + (ε / a) * (r + a * t) ≤
                r + ε * (t + δ) := by
              have hm : ε / a * (ε * δ) ≥ 0 := mul_nonneg hratio.le (mul_nonneg hε.1.le hδ.le)
              have hc : ε / a * a = ε := div_mul_cancel₀ _ ha.ne'
              have heq : (1 - ε / a) * (r + ε * δ) + (ε / a) * (r + a * t) =
                  r + ε * (t + δ) - (ε / a) * (ε * δ) := by
                field_simp [ha.ne']
                <;> ring
              rw [heq]
              exact sub_le_self _ hm
            change p.h ((1 - ε / a) • (0 : F) + (ε / a) • (a • z)) <
              (((1 - ε / a) * (r + ε * δ) + (ε / a) * (r + a * t) : ℝ) : EReal) at hh
            rw [hz] at hh
            have hh' : p.h (ε • z) ≤ ((r + ε * (t + δ) : ℝ) : EReal) :=
              hh.le.trans (EReal.coe_le_coe_iff.mpr ht)
            have hs := EReal.sub_le_sub hh' (le_refl (r : EReal))
            have hm := mul_le_mul_of_nonneg_left hs
              (show (0 : EReal) ≤ ((ε⁻¹ : ℝ) : EReal) from EReal.coe_nonneg.mpr (inv_nonneg.mpr hε.1.le))
            change ((ε⁻¹ : ℝ) : EReal) * (p.h (ε • z) - (r : EReal)) ≤ ((t + δ : ℝ) : EReal)
            calc
              _ ≤ ((ε⁻¹ : ℝ) : EReal) * (((r + ε * (t + δ) : ℝ) : EReal) - (r : EReal)) := hm
              _ = ((t + δ : ℝ) : EReal) := by
                rw [← EReal.coe_sub, ← EReal.coe_mul]
                congr 1
                field_simp [hε.1.ne']
                <;> ring
          have hnot : ¬ ∀ U ∈ nhds (0 : F), ∀ M : ℝ, ∃ z ∈ U,
              rightDerivative p.h r z < ((-M : ℝ) : EReal) := by
            intro hh
            exact hP.2 ⟨r, hr, hh⟩
          push_neg at hnot
          obtain ⟨U, hU, M, hM⟩ := hnot
          obtain ⟨V, ⟨hV0, hVo, hVc⟩, hVU⟩ :=
            (LocallyConvexSpace.convex_open_basis_zero (𝕜 := ℝ) (E := F)).mem_iff.mp hU
          let S : Set (F × ℝ) := {q | p.h q.1 < ((r + q.2 : ℝ) : EReal)}
          have hSc : Convex ℝ S := by
            intro x hx y hy a b ha hb hab
            have hh := hstrict (show (x.1, r + x.2) ∈ {q : F × ℝ | p.h q.1 < (q.2 : EReal)} from hx)
              (show (y.1, r + y.2) ∈ {q : F × ℝ | p.h q.1 < (q.2 : EReal)} from hy) ha hb hab
            change p.h (a • x.1 + b • y.1) < ((r + (a * x.2 + b * y.2) : ℝ) : EReal)
            change p.h (a • x.1 + b • y.1) < ((a * (r + x.2) + b * (r + y.2) : ℝ) : EReal) at hh
            have heq : a * (r + x.2) + b * (r + y.2) = r + (a * x.2 + b * y.2) := by
              linear_combination r * hab
            rwa [heq] at hh
          let C : ConvexCone ℝ (F × ℝ) := ConvexCone.hull ℝ S
          have hdis : Disjoint (V ×ˢ Set.Iio (-M)) (C : Set (F × ℝ)) := by
            apply Set.disjoint_left.mpr
            intro q hq hqC
            obtain ⟨a, ha, v, hv, he⟩ := (ConvexCone.mem_hull_of_convex hSc).mp hqC
            have hqeq : q = a • v := he.symm
            have hza : a⁻¹ • q.1 = v.1 := by simp [hqeq, smul_smul, ha.ne']
            have hta : a⁻¹ * q.2 = v.2 := by simp [hqeq, ha.ne']
            have hend : p.h (a⁻¹ • q.1) < ((r + a⁻¹ * q.2 : ℝ) : EReal) := by
              rw [hza, hta]
              exact hv
            have hs := hslope q.1 a⁻¹ q.2 ((-M - q.2) / 2) (inv_pos.mpr ha)
              (by have htq : q.2 < -M := hq.2; linarith) hend
            have hm := hM q.1 (hVU hq.1)
            have ht : ((q.2 + (-M - q.2) / 2 : ℝ) : EReal) < ((-M : ℝ) : EReal) :=
              EReal.coe_lt_coe_iff.mpr (by have htq : q.2 < -M := hq.2; linarith)
            exact (hs.trans_lt ht).not_ge hm
          obtain ⟨l, u, hlV, hlC⟩ := geometric_hahn_banach_open
            (hVc.prod (convex_Iio (-M))) (hVo.prod isOpen_Iio) C.convex hdis
          have hCn : ∀ q ∈ C, 0 ≤ l q := by
            intro q hq
            by_contra hqneg
            have hneg : l q < 0 := lt_of_not_ge hqneg
            have ha : 0 < (|u| + 1) / (-l q) := div_pos (by positivity) (by linarith)
            have hh := hlC (((|u| + 1) / (-l q)) • q) (C.smul_mem ha hq)
            rw [map_smul, smul_eq_mul] at hh
            have hc : (|u| + 1) / (-l q) * l q = -(|u| + 1) := by
              field_simp [ne_of_lt hneg]
              <;> ring
            rw [hc] at hh
            have hu : -|u| ≤ u := neg_abs_le u
            linarith
          have hu : u ≤ 0 := by
            have hv : ((0 : F), (1 : ℝ)) ∈ C := by
              apply ConvexCone.subset_hull
              change p.h 0 < ((r + 1 : ℝ) : EReal)
              rw [hr]
              exact EReal.coe_lt_coe_iff.mpr (by linarith)
            by_contra hpos
            have hu' : 0 < u := lt_of_not_ge hpos
            have hn := hCn (0, 1) hv
            have ha : 0 < u / (2 * (|l (0, 1)| + 1)) := by positivity
            have hh := hlC ((u / (2 * (|l (0, 1)| + 1))) • (0, 1)) (C.smul_mem ha hv)
            rw [map_smul, smul_eq_mul] at hh
            rw [div_mul_eq_mul_div] at hh
            have hh' := (le_div_iff₀ (show 0 < 2 * (|l (0, 1)| + 1) by positivity)).mp hh
            nlinarith [le_abs_self (l (0, 1))]
          have hβ : 0 < l (0, 1) := by
            have hv := hlV (0, -M - 1) (show (0, -M - 1) ∈ V ×ˢ Set.Iio (-M) from ⟨hV0, by change -M - 1 < -M; linarith⟩)
            have hde : l (0, -M - 1) = (-M - 1) * l (0, 1) := by
              have he : ((0 : F), (-M - 1 : ℝ)) = (-M - 1) • ((0 : F), (1 : ℝ)) := by simp
              rw [he, map_smul, smul_eq_mul]
            have hn : 0 ≤ l (0, 1) := by
              apply hCn
              apply ConvexCone.subset_hull
              change p.h 0 < ((r + 1 : ℝ) : EReal)
              rw [hr]
              exact EReal.coe_lt_coe_iff.mpr (by linarith)
            rw [hde] at hv
            by_contra hh
            have heq : l (0, 1) = 0 := le_antisymm (le_of_not_gt hh) hn
            rw [heq] at hv
            linarith
          let L : F →L[ℝ] ℝ := (- (l (0, 1))⁻¹) • (l.comp (ContinuousLinearMap.inl ℝ F ℝ))
          have hsupport : ∀ z : F, (r : EReal) + (L z : EReal) ≤ p.h z := by
            intro z
            apply le_of_forall_gt
            intro t ht
            obtain ⟨s, hs₁, hs₂⟩ := EReal.exists_between_coe_real ht
            have hc : (z, s - r) ∈ C := by
              apply ConvexCone.subset_hull
              change p.h z < ((r + (s - r) : ℝ) : EReal)
              simpa using hs₁
            have hh := hCn (z, s - r) hc
            have he : l (z, s - r) = l (z, 0) + (s - r) * l (0, 1) := by
              have heq : (z, s - r) = (z, 0) + (s - r) • ((0 : F), (1 : ℝ)) := by simp
              rw [heq, map_add, map_smul, smul_eq_mul]
            have hLs : L z = -(l (z, 0)) / l (0, 1) := by simp [L, div_eq_mul_inv]; ring
            have hreal : r + L z ≤ s := by
              rw [he] at hh
              rw [hLs]
              have hc : -(l (z, 0)) / l (0, 1) ≤ s - r := by
                apply (div_le_iff₀ hβ).mpr
                nlinarith only [hh]
              linarith only [hc]
            have hcoe : (r : EReal) + (L z : EReal) ≤ (s : EReal) := by
              simpa only [← EReal.coe_add] using EReal.coe_le_coe_iff.mpr hreal
            exact hcoe.trans_lt hs₂
          obtain ⟨y', hy', -⟩ := p.fPair.represents_left L
          have hLy : ∀ z, L z = p.fPair.pair z y' := hy'
          have hcross : ∀ (x : E) (y : F),
              ((p.ePair.pair x (p.Astar y') : EReal) - p.f x) + (r : EReal) ≤
                (p.fPair.pair y y' : EReal) - p.g y := by
            intro x y
            by_cases hfx : p.f x = ⊤
            · simp [hfx]
            by_cases hgy : p.g y = ⊥
            · simp [hgy]
            have hh := (hsupport (p.A x - y)).trans (iInf_le (fun v => p.primalAt (p.A x - y) v) x)
            have hy : p.A x - (p.A x - y) = y := by abel
            rw [Program.primalAt, hy] at hh
            rw [hLy, map_sub] at hh
            simp only [LinearMap.sub_apply] at hh
            have hfp := EReal.coe_toReal hfx (p.f_no_neg_inf x)
            have hgp := EReal.coe_toReal (p.g_no_pos_inf y) hgy
            rw [← hfp, ← hgp, ← EReal.coe_add, ← EReal.coe_sub] at hh
            rw [← hfp, ← hgp, ← p.adjoint, ← EReal.coe_sub, ← EReal.coe_add, ← EReal.coe_sub]
            apply EReal.coe_le_coe_iff.mpr
            have hhr : r + (p.fPair.pair (p.A x) y' - p.fPair.pair y y') ≤
                (p.f x).toReal - (p.g y).toReal := EReal.coe_le_coe_iff.mp hh
            linarith only [hhr]
          have hgr : p.fstar (p.Astar y') + (r : EReal) ≤ p.gstar y' := by
            apply le_iInf
            intro y
            have hfb : p.fstar (p.Astar y') ≤ ((p.fPair.pair y y' : EReal) - p.g y) - (r : EReal) := by
              apply iSup_le
              intro x
              exact (EReal.le_sub_iff_add_le (Or.inl (EReal.coe_ne_bot r))
                (Or.inl (EReal.coe_ne_top r))).mpr (hcross x y)
            exact EReal.add_le_of_le_sub hfb
          have hrd : (r : EReal) ≤ p.dualAt y' :=
            (EReal.le_sub_iff_add_le (Or.inl (hfn _)) (Or.inr (hgn _))).mpr (by simpa [add_comm] using hgr)
          have heq : p.h 0 = p.dualValue := by
            apply le_antisymm
            · rw [hr]
              exact hrd.trans (le_iSup p.dualAt y')
            · exact hweak
          have hdual : ∃ y' : F', IsDualSolution p y' := by
            refine ⟨y', ?_, hdv⟩
            apply le_antisymm (le_iSup p.dualAt y')
            change p.dualValue ≤ p.dualAt y'
            rw [← heq, hr]
            exact hrd
          have hfstarC : EpiConvex p.fstar := by
            clear * - p
            intro q₁ h₁ q₂ h₂ a b ha hb hab
            change (⨆ x, (p.ePair.pair x (a • q₁.1 + b • q₂.1) : EReal) - p.f x) ≤
              ((a * q₁.2 + b * q₂.2 : ℝ) : EReal)
            apply iSup_le
            intro x
            by_cases hx : p.f x = ⊤
            · simp [hx]
            let c := (p.f x).toReal
            have hc : (c : EReal) = p.f x := EReal.coe_toReal hx (p.f_no_neg_inf _)
            have hh₁ := (le_iSup (fun x => (p.ePair.pair x q₁.1 : EReal) - p.f x) x).trans h₁
            have hh₂ := (le_iSup (fun x => (p.ePair.pair x q₂.1 : EReal) - p.f x) x).trans h₂
            rw [← hc, ← EReal.coe_sub] at hh₁ hh₂ ⊢
            apply EReal.coe_le_coe_iff.mpr
            have hh₁' := EReal.coe_le_coe_iff.mp hh₁
            have hh₂' := EReal.coe_le_coe_iff.mp hh₂
            change (p.ePair.pair x) (a • q₁.1 + b • q₂.1) - c ≤ a * q₁.2 + b * q₂.2
            simp only [map_add, map_smul, smul_eq_mul]
            have hsum : a * c + b * c = c := by linear_combination c * hab
            have hha := mul_le_mul_of_nonneg_left hh₁' ha
            have hhb := mul_le_mul_of_nonneg_left hh₂' hb
            nlinarith only [hsum, hha, hhb]
          have hgstarC : EpiConvex (fun y' => -p.gstar y') := by
            clear * - p
            intro q₁ h₁ q₂ h₂ a b ha hb hab
            apply EReal.neg_le.mpr
            apply le_iInf
            intro y
            change -((a * q₁.2 + b * q₂.2 : ℝ) : EReal) ≤
              (p.fPair.pair y (a • q₁.1 + b • q₂.1) : EReal) - p.g y
            by_cases hy : p.g y = ⊥
            · rw [hy, EReal.coe_sub_bot]
              exact le_top
            let c := (p.g y).toReal
            have hc : (c : EReal) = p.g y := EReal.coe_toReal (p.g_no_pos_inf _) hy
            have hh₁ : -(q₁.2 : EReal) ≤ (p.fPair.pair y q₁.1 : EReal) - p.g y :=
              (EReal.neg_le.mp h₁).trans (iInf_le (fun y => (p.fPair.pair y q₁.1 : EReal) - p.g y) y)
            have hh₂ : -(q₂.2 : EReal) ≤ (p.fPair.pair y q₂.1 : EReal) - p.g y :=
              (EReal.neg_le.mp h₂).trans (iInf_le (fun y => (p.fPair.pair y q₂.1 : EReal) - p.g y) y)
            rw [← hc, ← EReal.coe_sub, ← EReal.coe_neg] at hh₁ hh₂ ⊢
            apply EReal.coe_le_coe_iff.mpr
            have hh₁' := EReal.coe_le_coe_iff.mp hh₁
            have hh₂' := EReal.coe_le_coe_iff.mp hh₂
            change -(a * q₁.2 + b * q₂.2) ≤ (p.fPair.pair y) (a • q₁.1 + b • q₂.1) - c
            simp only [map_add, map_smul, smul_eq_mul]
            have hsum : a * c + b * c = c := by linear_combination c * hab
            have hha := mul_le_mul_of_nonneg_left hh₁' ha
            have hhb := mul_le_mul_of_nonneg_left hh₂' hb
            nlinarith only [hsum, hha, hhb]
          let fD : F' → EReal := fun y' => -p.gstar y'
          let gD : E' → EReal := fun x' => -p.fstar x'
          let dAt : E' → F' → EReal := fun z' y' => fD y' - gD (p.Astar y' - z')
          have hfdn : ∀ y', fD y' ≠ ⊥ := by intro y'; simpa [fD] using hgn y'
          have hgdn : ∀ x', gD x' ≠ ⊤ := by intro x'; simpa [gD] using hfn x'
          have hfdconv : EpiConvex fD := hgstarC
          have hgdconv : EpiConvex (fun x' => -gD x') := by simpa [gD] using hfstarC
          have hdprfinite : ∀ z x, dAt z x ≠ ⊤ ↔
              fD x ≠ ⊤ ∧ gD (p.Astar x - z) ≠ ⊥ := by
            intro z x
            dsimp only [dAt]
            rw [sub_eq_add_neg,
              EReal.add_ne_top_iff_ne_top₂ (hfdn _) (by simpa using hgdn _)]
            simp
          have hdstrict : Convex ℝ {q : E' × ℝ | p.dualH q.1 < (q.2 : EReal)} := by
            clear * - p hdprfinite hfdn hgdn hfdconv hgdconv dAt fD gD
            intro q₁ h₁ q₂ h₂ a b ha hb hab
            change (⨅ x, dAt q₁.1 x) < (q₁.2 : EReal) at h₁
            change (⨅ x, dAt q₂.1 x) < (q₂.2 : EReal) at h₂
            obtain ⟨x₁, hx₁⟩ := iInf_lt_iff.mp h₁
            obtain ⟨x₂, hx₂⟩ := iInf_lt_iff.mp h₂
            obtain ⟨hf₁, hg₁⟩ := (hdprfinite q₁.1 x₁).mp (ne_top_of_lt hx₁)
            obtain ⟨hf₂, hg₂⟩ := (hdprfinite q₂.1 x₂).mp (ne_top_of_lt hx₂)
            let r₁ := (fD x₁).toReal
            let r₂ := (fD x₂).toReal
            let s₁ := (-gD (p.Astar x₁ - q₁.1)).toReal
            let s₂ := (-gD (p.Astar x₂ - q₂.1)).toReal
            have hr₁ : (r₁ : EReal) = fD x₁ := EReal.coe_toReal hf₁ (hfdn _)
            have hr₂ : (r₂ : EReal) = fD x₂ := EReal.coe_toReal hf₂ (hfdn _)
            have hs₁ : (s₁ : EReal) = -gD (p.Astar x₁ - q₁.1) :=
              EReal.coe_toReal (by simpa using hg₁) (by simpa using hgdn _)
            have hs₂ : (s₂ : EReal) = -gD (p.Astar x₂ - q₂.1) :=
              EReal.coe_toReal (by simpa using hg₂) (by simpa using hgdn _)
            have ht₁ : r₁ + s₁ < q₁.2 := by
              have he : dAt q₁.1 x₁ = ((r₁ + s₁ : ℝ) : EReal) := by
                simp only [dAt, sub_eq_add_neg, EReal.coe_add, hr₁, hs₁]
              exact_mod_cast he ▸ hx₁
            have ht₂ : r₂ + s₂ < q₂.2 := by
              have he : dAt q₂.1 x₂ = ((r₂ + s₂ : ℝ) : EReal) := by
                simp only [dAt, sub_eq_add_neg, EReal.coe_add, hr₂, hs₂]
              exact_mod_cast he ▸ hx₂
            have hf := hfdconv (show (x₁, r₁) ∈ {q : F' × ℝ | fD q.1 ≤ (q.2 : EReal)} from hr₁.ge)
              (show (x₂, r₂) ∈ {q : F' × ℝ | fD q.1 ≤ (q.2 : EReal)} from hr₂.ge) ha hb hab
            have hg := hgdconv
              (show (p.Astar x₁ - q₁.1, s₁) ∈ {q : E' × ℝ | -gD q.1 ≤ (q.2 : EReal)} from hs₁.ge)
              (show (p.Astar x₂ - q₂.1, s₂) ∈ {q : E' × ℝ | -gD q.1 ≤ (q.2 : EReal)} from hs₂.ge) ha hb hab
            change fD (a • x₁ + b • x₂) ≤ ((a * r₁ + b * r₂ : ℝ) : EReal) at hf
            change -gD (a • (p.Astar x₁ - q₁.1) + b • (p.Astar x₂ - q₂.1)) ≤
              ((a * s₁ + b * s₂ : ℝ) : EReal) at hg
            have he : p.Astar (a • x₁ + b • x₂) - (a • q₁.1 + b • q₂.1) =
                a • (p.Astar x₁ - q₁.1) + b • (p.Astar x₂ - q₂.1) := by
              simp only [map_add, map_smul, smul_sub]
              abel
            change p.dualH (a • q₁.1 + b • q₂.1) < ((a * q₁.2 + b * q₂.2 : ℝ) : EReal)
            calc
              p.dualH (a • q₁.1 + b • q₂.1) ≤ dAt (a • q₁.1 + b • q₂.1) (a • x₁ + b • x₂) :=
                iInf_le _ _
              _ ≤ ((a * r₁ + b * r₂ + (a * s₁ + b * s₂) : ℝ) : EReal) := by
                dsimp only [dAt]
                rw [he]
                simpa only [sub_eq_add_neg, EReal.coe_add] using add_le_add hf hg
              _ < ((a * q₁.2 + b * q₂.2 : ℝ) : EReal) := by
                apply EReal.coe_lt_coe_iff.mpr
                have hta : 0 < a * (q₁.2 - (r₁ + s₁)) + b * (q₂.2 - (r₂ + s₂)) := by
                  by_cases haz : a = 0
                  · subst a
                    simp only [zero_add] at hab
                    subst b
                    linarith
                  · exact add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne ha (Ne.symm haz)) (by linarith))
                      (mul_nonneg hb (by linarith))
                nlinarith only [hta]
          have hsupportD : ∃ (s : ℝ) (LD : E' →L[ℝ] ℝ), p.dualH 0 = (s : EReal) ∧
              ∀ z' : E', (s : EReal) + (LD z' : EReal) ≤ p.dualH z' := by
            clear * - p hD hfiniteD hdstrict
            obtain ⟨r, hr⟩ := hfiniteD
            have hslope : ∀ (z : E') (a t δ : ℝ), 0 < a → 0 < δ →
                p.dualH (a • z) < ((r + a * t : ℝ) : EReal) →
                rightDerivative p.dualH r z ≤ ((t + δ : ℝ) : EReal) := by
              intro z a t δ ha hδ hend
              unfold rightDerivative
              apply Filter.liminf_le_of_frequently_le'
              have hev : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < ε ∧ ε < a := by
                filter_upwards [self_mem_nhdsWithin,
                  (show ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), ε < a from
                    nhdsWithin_le_nhds (eventually_lt_nhds ha))] with ε hε hεa
                exact ⟨hε, hεa⟩
              apply Filter.Eventually.frequently
              filter_upwards [hev] with ε hε
              have hratio : 0 < ε / a := div_pos hε.1 ha
              have hratio₁ : ε / a < 1 := (div_lt_one ha).mpr hε.2
              have hzero : (0, r + ε * δ) ∈ {q : E' × ℝ | p.dualH q.1 < (q.2 : EReal)} := by
                change p.dualH 0 < ((r + ε * δ : ℝ) : EReal)
                rw [hr]
                exact EReal.coe_lt_coe_iff.mpr (by nlinarith only [hε.1, hδ])
              have hh := hdstrict hzero
                (show (a • z, r + a * t) ∈ {q : E' × ℝ | p.dualH q.1 < (q.2 : EReal)} from hend)
                (sub_nonneg.mpr hratio₁.le) hratio.le (sub_add_cancel 1 (ε / a))
              have hz : (1 - ε / a) • (0 : E') + (ε / a) • (a • z) = ε • z := by
                simp only [smul_zero, zero_add, smul_smul, div_mul_cancel₀ _ ha.ne']
              have ht : (1 - ε / a) * (r + ε * δ) + (ε / a) * (r + a * t) ≤
                  r + ε * (t + δ) := by
                have hm : ε / a * (ε * δ) ≥ 0 := mul_nonneg hratio.le (mul_nonneg hε.1.le hδ.le)
                have hc : ε / a * a = ε := div_mul_cancel₀ _ ha.ne'
                have heq : (1 - ε / a) * (r + ε * δ) + (ε / a) * (r + a * t) =
                    r + ε * (t + δ) - (ε / a) * (ε * δ) := by
                  field_simp [ha.ne']
                  <;> ring
                rw [heq]
                exact sub_le_self _ hm
              change p.dualH ((1 - ε / a) • (0 : E') + (ε / a) • (a • z)) <
                (((1 - ε / a) * (r + ε * δ) + (ε / a) * (r + a * t) : ℝ) : EReal) at hh
              rw [hz] at hh
              have hh' : p.dualH (ε • z) ≤ ((r + ε * (t + δ) : ℝ) : EReal) :=
                hh.le.trans (EReal.coe_le_coe_iff.mpr ht)
              have hs := EReal.sub_le_sub hh' (le_refl (r : EReal))
              have hm := mul_le_mul_of_nonneg_left hs
                (show (0 : EReal) ≤ ((ε⁻¹ : ℝ) : EReal) from EReal.coe_nonneg.mpr (inv_nonneg.mpr hε.1.le))
              change ((ε⁻¹ : ℝ) : EReal) * (p.dualH (ε • z) - (r : EReal)) ≤ ((t + δ : ℝ) : EReal)
              calc
                _ ≤ ((ε⁻¹ : ℝ) : EReal) * (((r + ε * (t + δ) : ℝ) : EReal) - (r : EReal)) := hm
                _ = ((t + δ : ℝ) : EReal) := by
                  rw [← EReal.coe_sub, ← EReal.coe_mul]
                  congr 1
                  field_simp [hε.1.ne']
                  <;> ring
            have hnot : ¬ ∀ U ∈ nhds (0 : E'), ∀ M : ℝ, ∃ z ∈ U,
                rightDerivative p.dualH r z < ((-M : ℝ) : EReal) := by
              intro hh
              exact hD.2 ⟨r, hr, hh⟩
            push_neg at hnot
            obtain ⟨U, hU, M, hM⟩ := hnot
            obtain ⟨V, ⟨hV0, hVo, hVc⟩, hVU⟩ :=
              (LocallyConvexSpace.convex_open_basis_zero (𝕜 := ℝ) (E := E')).mem_iff.mp hU
            let S : Set (E' × ℝ) := {q | p.dualH q.1 < ((r + q.2 : ℝ) : EReal)}
            have hSc : Convex ℝ S := by
              intro x hx y hy a b ha hb hab
              have hh := hdstrict (show (x.1, r + x.2) ∈ {q : E' × ℝ | p.dualH q.1 < (q.2 : EReal)} from hx)
                (show (y.1, r + y.2) ∈ {q : E' × ℝ | p.dualH q.1 < (q.2 : EReal)} from hy) ha hb hab
              change p.dualH (a • x.1 + b • y.1) < ((r + (a * x.2 + b * y.2) : ℝ) : EReal)
              change p.dualH (a • x.1 + b • y.1) < ((a * (r + x.2) + b * (r + y.2) : ℝ) : EReal) at hh
              have heq : a * (r + x.2) + b * (r + y.2) = r + (a * x.2 + b * y.2) := by
                linear_combination r * hab
              rwa [heq] at hh
            let C : ConvexCone ℝ (E' × ℝ) := ConvexCone.hull ℝ S
            have hdis : Disjoint (V ×ˢ Set.Iio (-M)) (C : Set (E' × ℝ)) := by
              apply Set.disjoint_left.mpr
              intro q hq hqC
              obtain ⟨a, ha, v, hv, he⟩ := (ConvexCone.mem_hull_of_convex hSc).mp hqC
              have hqeq : q = a • v := he.symm
              have hza : a⁻¹ • q.1 = v.1 := by simp [hqeq, smul_smul, ha.ne']
              have hta : a⁻¹ * q.2 = v.2 := by simp [hqeq, ha.ne']
              have hend : p.dualH (a⁻¹ • q.1) < ((r + a⁻¹ * q.2 : ℝ) : EReal) := by
                rw [hza, hta]
                exact hv
              have hs := hslope q.1 a⁻¹ q.2 ((-M - q.2) / 2) (inv_pos.mpr ha)
                (by have htq : q.2 < -M := hq.2; linarith) hend
              have hm := hM q.1 (hVU hq.1)
              have ht : ((q.2 + (-M - q.2) / 2 : ℝ) : EReal) < ((-M : ℝ) : EReal) :=
                EReal.coe_lt_coe_iff.mpr (by have htq : q.2 < -M := hq.2; linarith)
              exact (hs.trans_lt ht).not_ge hm
            obtain ⟨l, u, hlV, hlC⟩ := geometric_hahn_banach_open
              (hVc.prod (convex_Iio (-M))) (hVo.prod isOpen_Iio) C.convex hdis
            have hCn : ∀ q ∈ C, 0 ≤ l q := by
              intro q hq
              by_contra hqneg
              have hneg : l q < 0 := lt_of_not_ge hqneg
              have ha : 0 < (|u| + 1) / (-l q) := div_pos (by positivity) (by linarith)
              have hh := hlC (((|u| + 1) / (-l q)) • q) (C.smul_mem ha hq)
              rw [map_smul, smul_eq_mul] at hh
              have hc : (|u| + 1) / (-l q) * l q = -(|u| + 1) := by
                field_simp [ne_of_lt hneg]
                <;> ring
              rw [hc] at hh
              have hu : -|u| ≤ u := neg_abs_le u
              linarith
            have hu : u ≤ 0 := by
              have hv : ((0 : E'), (1 : ℝ)) ∈ C := by
                apply ConvexCone.subset_hull
                change p.dualH 0 < ((r + 1 : ℝ) : EReal)
                rw [hr]
                exact EReal.coe_lt_coe_iff.mpr (by linarith)
              by_contra hpos
              have hu' : 0 < u := lt_of_not_ge hpos
              have hn := hCn (0, 1) hv
              have ha : 0 < u / (2 * (|l (0, 1)| + 1)) := by positivity
              have hh := hlC ((u / (2 * (|l (0, 1)| + 1))) • (0, 1)) (C.smul_mem ha hv)
              rw [map_smul, smul_eq_mul] at hh
              rw [div_mul_eq_mul_div] at hh
              have hh' := (le_div_iff₀ (show 0 < 2 * (|l (0, 1)| + 1) by positivity)).mp hh
              nlinarith [le_abs_self (l (0, 1))]
            have hβ : 0 < l (0, 1) := by
              have hv := hlV (0, -M - 1) (show (0, -M - 1) ∈ V ×ˢ Set.Iio (-M) from ⟨hV0, by change -M - 1 < -M; linarith⟩)
              have hde : l (0, -M - 1) = (-M - 1) * l (0, 1) := by
                have he : ((0 : E'), (-M - 1 : ℝ)) = (-M - 1) • ((0 : E'), (1 : ℝ)) := by simp
                rw [he, map_smul, smul_eq_mul]
              have hn : 0 ≤ l (0, 1) := by
                apply hCn
                apply ConvexCone.subset_hull
                change p.dualH 0 < ((r + 1 : ℝ) : EReal)
                rw [hr]
                exact EReal.coe_lt_coe_iff.mpr (by linarith)
              rw [hde] at hv
              by_contra hh
              have heq : l (0, 1) = 0 := le_antisymm (le_of_not_gt hh) hn
              rw [heq] at hv
              linarith
            let L : E' →L[ℝ] ℝ := (- (l (0, 1))⁻¹) • (l.comp (ContinuousLinearMap.inl ℝ E' ℝ))
            have hsupport : ∀ z : E', (r : EReal) + (L z : EReal) ≤ p.dualH z := by
              intro z
              apply le_of_forall_gt
              intro t ht
              obtain ⟨s, hs₁, hs₂⟩ := EReal.exists_between_coe_real ht
              have hc : (z, s - r) ∈ C := by
                apply ConvexCone.subset_hull
                change p.dualH z < ((r + (s - r) : ℝ) : EReal)
                simpa using hs₁
              have hh := hCn (z, s - r) hc
              have he : l (z, s - r) = l (z, 0) + (s - r) * l (0, 1) := by
                have heq : (z, s - r) = (z, 0) + (s - r) • ((0 : E'), (1 : ℝ)) := by simp
                rw [heq, map_add, map_smul, smul_eq_mul]
              have hLs : L z = -(l (z, 0)) / l (0, 1) := by simp [L, div_eq_mul_inv]; ring
              have hreal : r + L z ≤ s := by
                rw [he] at hh
                rw [hLs]
                have hc : -(l (z, 0)) / l (0, 1) ≤ s - r := by
                  apply (div_le_iff₀ hβ).mpr
                  nlinarith only [hh]
                linarith only [hc]
              have hcoe : (r : EReal) + (L z : EReal) ≤ (s : EReal) := by
                simpa only [← EReal.coe_add] using EReal.coe_le_coe_iff.mpr hreal
              exact hcoe.trans_lt hs₂
            exact ⟨r, L, hr, hsupport⟩
          have biconjE : ∀ (k : E → EReal) (ks : E' → EReal)
              (B : E →ₗ[ℝ] E' →ₗ[ℝ] ℝ), EpiConvex k → LowerSemicontinuous k →
              (∀ z, k z ≠ ⊥) → (∃ z, k z ≠ ⊤) →
              (∀ z', ks z' = ⨆ z, (B z z' : EReal) - k z) →
              (∀ z', Continuous (fun z => B z z')) →
              (∀ m : E →L[ℝ] ℝ, ∃ z', ∀ z, m z = B z z') →
              ∀ (z₀' : E') (c : ℝ), ks z₀' = (c : EReal) →
              ∀ (x : E) (b : ℝ), (∀ z', (B x z' : EReal) - ks z' ≤ (b : EReal)) →
                k x ≤ (b : EReal) := by
            intro k ks B hkc hkclosed hkn hkfinite hks hB hrep z₀' c hc x b hb
            clear * - k ks B hkc hkclosed hkn hkfinite hks hB hrep z₀' c hc x b hb
            by_contra hnot
            let K : Set (E × ℝ) := {q | k q.1 ≤ (q.2 : EReal)}
            have hKclosed : IsClosed K := hkclosed.isClosed_epigraph.preimage
              (continuous_fst.prodMk (continuous_coe_real_ereal.comp continuous_snd))
            have hxK : (x, b) ∉ K := hnot
            obtain ⟨l, u, hlu, hlK⟩ := geometric_hahn_banach_point_closed hkc hKclosed hxK
            let β := l (0, 1)
            have hdecomp : ∀ (z : E) (a : ℝ), l (z, a) = l (z, 0) + a * β := by
              intro z a
              have he : (z, a) = (z, 0) + a • ((0 : E), (1 : ℝ)) := by simp
              rw [he, map_add, map_smul, smul_eq_mul]
            have hβ : 0 ≤ β := by
              by_contra hβneg
              have hβlt : β < 0 := lt_of_not_ge hβneg
              obtain ⟨z, hz⟩ := hkfinite
              let a := (k z).toReal
              have hza : (a : EReal) = k z := EReal.coe_toReal hz (hkn z)
              let T := (|u| + |l (z, a)| + 1) / (-β)
              have hT : 0 < T := div_pos (by positivity) (by linarith)
              have hq : (z, a + T) ∈ K := by
                change k z ≤ ((a + T : ℝ) : EReal)
                rw [← hza]
                exact EReal.coe_le_coe_iff.mpr (by linarith)
              have hq' := hlK (z, a + T) hq
              have he : l (z, a + T) = l (z, a) + T * β := by
                rw [hdecomp z (a + T), hdecomp z a]
                ring
              have hTβ : T * β = -(|u| + |l (z, a)| + 1) := by
                dsimp [T]
                field_simp [ne_of_lt hβlt]
                <;> ring
              rw [he, hTβ] at hq'
              linarith only [hq', neg_abs_le u, le_abs_self (l (z, a))]
            let d := b - B x z₀' + c
            let η := (u - l (x, b)) / (2 * (|d| + 1))
            have hη : 0 < η := div_pos (sub_pos.mpr hlu) (by positivity)
            have hηeq : η * (2 * (|d| + 1)) = u - l (x, b) :=
              div_mul_cancel₀ _ (by positivity)
            have hηd : η * d < u - l (x, b) := by
              have hdlt : |d| < 2 * (|d| + 1) := by linarith only [abs_nonneg d]
              calc
                η * d ≤ η * |d| := mul_le_mul_of_nonneg_left (le_abs_self d) hη.le
                _ < η * (2 * (|d| + 1)) := mul_lt_mul_of_pos_left hdlt hη
                _ = u - l (x, b) := hηeq
            let bL : E →L[ℝ] ℝ := ⟨B.flip z₀', hB z₀'⟩
            let m : E →L[ℝ] ℝ := (-(β + η)⁻¹) •
              (l.comp (ContinuousLinearMap.inl ℝ E ℝ) - η • bL)
            have hβη : 0 < β + η := by linarith only [hβ, hη]
            have hmval : ∀ z, m z * (β + η) = -(l (z, 0) - η * B z z₀') := by
              intro z
              simp only [m, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
                ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, smul_eq_mul]
              change (-(β + η)⁻¹ * (l (z, 0) - η * B z z₀')) * (β + η) = _
              field_simp [hβη.ne']
            obtain ⟨z', hmrep⟩ := hrep m
            let v := (η * c - u) / (β + η)
            have hveq : v * (β + η) = η * c - u := div_mul_cancel₀ _ hβη.ne'
            have hksbound : ks z' ≤ (v : EReal) := by
              rw [hks]
              apply iSup_le
              intro z
              by_cases hz : k z = ⊤
              · simp [hz]
              let a := (k z).toReal
              have hza : (a : EReal) = k z := EReal.coe_toReal hz (hkn z)
              have hq : (z, a) ∈ K := hza.ge
              have hq' := hlK (z, a) hq
              rw [hdecomp] at hq'
              have hminor : B z z₀' - c ≤ a := by
                have hh := le_iSup (fun w => (B w z₀' : EReal) - k w) z
                rw [← hks, hc, ← hza, ← EReal.coe_sub] at hh
                have hh' := EReal.coe_le_coe_iff.mp hh
                linarith only [hh']
              rw [← hza, ← EReal.coe_sub]
              apply EReal.coe_le_coe_iff.mpr
              apply (mul_le_mul_iff_of_pos_right hβη).mp
              have hmv := hmval z
              rw [hmrep z] at hmv
              have hpos := mul_nonneg hη.le (show 0 ≤ a - B z z₀' + c by linarith only [hminor])
              rw [sub_mul, hmv, hveq]
              linear_combination hq'.le + hpos
            have hb' : (B x z' : EReal) - (v : EReal) ≤ (b : EReal) :=
              (EReal.sub_le_sub le_rfl hksbound).trans (hb z')
            rw [← EReal.coe_sub] at hb'
            have hb'' := EReal.coe_le_coe_iff.mp hb'
            have hmul := mul_le_mul_of_nonneg_right hb'' hβη.le
            have hmv := hmval x
            rw [hmrep x] at hmv
            have hpx := hdecomp x b
            dsimp only [d] at hηd
            rw [sub_mul, hmv, hveq] at hmul
            linarith only [hmul, hpx, hηd]
          have biconjF : ∀ (k : F → EReal) (ks : F' → EReal)
              (B : F →ₗ[ℝ] F' →ₗ[ℝ] ℝ), EpiConvex k → LowerSemicontinuous k →
              (∀ z, k z ≠ ⊥) → (∃ z, k z ≠ ⊤) →
              (∀ z', ks z' = ⨆ z, (B z z' : EReal) - k z) →
              (∀ z', Continuous (fun z => B z z')) →
              (∀ m : F →L[ℝ] ℝ, ∃ z', ∀ z, m z = B z z') →
              ∀ (z₀' : F') (c : ℝ), ks z₀' = (c : EReal) →
              ∀ (x : F) (b : ℝ), (∀ z', (B x z' : EReal) - ks z' ≤ (b : EReal)) →
                k x ≤ (b : EReal) := by
            intro k ks B hkc hkclosed hkn hkfinite hks hB hrep z₀' c hc x b hb
            clear * - k ks B hkc hkclosed hkn hkfinite hks hB hrep z₀' c hc x b hb
            by_contra hnot
            let K : Set (F × ℝ) := {q | k q.1 ≤ (q.2 : EReal)}
            have hKclosed : IsClosed K := hkclosed.isClosed_epigraph.preimage
              (continuous_fst.prodMk (continuous_coe_real_ereal.comp continuous_snd))
            have hxK : (x, b) ∉ K := hnot
            obtain ⟨l, u, hlu, hlK⟩ := geometric_hahn_banach_point_closed hkc hKclosed hxK
            let β := l (0, 1)
            have hdecomp : ∀ (z : F) (a : ℝ), l (z, a) = l (z, 0) + a * β := by
              intro z a
              have he : (z, a) = (z, 0) + a • ((0 : F), (1 : ℝ)) := by simp
              rw [he, map_add, map_smul, smul_eq_mul]
            have hβ : 0 ≤ β := by
              by_contra hβneg
              have hβlt : β < 0 := lt_of_not_ge hβneg
              obtain ⟨z, hz⟩ := hkfinite
              let a := (k z).toReal
              have hza : (a : EReal) = k z := EReal.coe_toReal hz (hkn z)
              let T := (|u| + |l (z, a)| + 1) / (-β)
              have hT : 0 < T := div_pos (by positivity) (by linarith)
              have hq : (z, a + T) ∈ K := by
                change k z ≤ ((a + T : ℝ) : EReal)
                rw [← hza]
                exact EReal.coe_le_coe_iff.mpr (by linarith)
              have hq' := hlK (z, a + T) hq
              have he : l (z, a + T) = l (z, a) + T * β := by
                rw [hdecomp z (a + T), hdecomp z a]
                ring
              have hTβ : T * β = -(|u| + |l (z, a)| + 1) := by
                dsimp [T]
                field_simp [ne_of_lt hβlt]
                <;> ring
              rw [he, hTβ] at hq'
              linarith only [hq', neg_abs_le u, le_abs_self (l (z, a))]
            let d := b - B x z₀' + c
            let η := (u - l (x, b)) / (2 * (|d| + 1))
            have hη : 0 < η := div_pos (sub_pos.mpr hlu) (by positivity)
            have hηeq : η * (2 * (|d| + 1)) = u - l (x, b) :=
              div_mul_cancel₀ _ (by positivity)
            have hηd : η * d < u - l (x, b) := by
              have hdlt : |d| < 2 * (|d| + 1) := by linarith only [abs_nonneg d]
              calc
                η * d ≤ η * |d| := mul_le_mul_of_nonneg_left (le_abs_self d) hη.le
                _ < η * (2 * (|d| + 1)) := mul_lt_mul_of_pos_left hdlt hη
                _ = u - l (x, b) := hηeq
            let bL : F →L[ℝ] ℝ := ⟨B.flip z₀', hB z₀'⟩
            let m : F →L[ℝ] ℝ := (-(β + η)⁻¹) •
              (l.comp (ContinuousLinearMap.inl ℝ F ℝ) - η • bL)
            have hβη : 0 < β + η := by linarith only [hβ, hη]
            have hmval : ∀ z, m z * (β + η) = -(l (z, 0) - η * B z z₀') := by
              intro z
              simp only [m, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
                ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, smul_eq_mul]
              change (-(β + η)⁻¹ * (l (z, 0) - η * B z z₀')) * (β + η) = _
              field_simp [hβη.ne']
            obtain ⟨z', hmrep⟩ := hrep m
            let v := (η * c - u) / (β + η)
            have hveq : v * (β + η) = η * c - u := div_mul_cancel₀ _ hβη.ne'
            have hksbound : ks z' ≤ (v : EReal) := by
              rw [hks]
              apply iSup_le
              intro z
              by_cases hz : k z = ⊤
              · simp [hz]
              let a := (k z).toReal
              have hza : (a : EReal) = k z := EReal.coe_toReal hz (hkn z)
              have hq : (z, a) ∈ K := hza.ge
              have hq' := hlK (z, a) hq
              rw [hdecomp] at hq'
              have hminor : B z z₀' - c ≤ a := by
                have hh := le_iSup (fun w => (B w z₀' : EReal) - k w) z
                rw [← hks, hc, ← hza, ← EReal.coe_sub] at hh
                have hh' := EReal.coe_le_coe_iff.mp hh
                linarith only [hh']
              rw [← hza, ← EReal.coe_sub]
              apply EReal.coe_le_coe_iff.mpr
              apply (mul_le_mul_iff_of_pos_right hβη).mp
              have hmv := hmval z
              rw [hmrep z] at hmv
              have hpos := mul_nonneg hη.le (show 0 ≤ a - B z z₀' + c by linarith only [hminor])
              rw [sub_mul, hmv, hveq]
              linear_combination hq'.le + hpos
            have hb' : (B x z' : EReal) - (v : EReal) ≤ (b : EReal) :=
              (EReal.sub_le_sub le_rfl hksbound).trans (hb z')
            rw [← EReal.coe_sub] at hb'
            have hb'' := EReal.coe_le_coe_iff.mp hb'
            have hmul := mul_le_mul_of_nonneg_right hb'' hβη.le
            have hmv := hmval x
            rw [hmrep x] at hmv
            have hpx := hdecomp x b
            dsimp only [d] at hηd
            rw [sub_mul, hmv, hveq] at hmul
            linarith only [hmul, hpx, hηd]
          have hedy : p.dualAt y' ≠ ⊥ := ne_bot_of_le_ne_bot (by simpa [← hr] using hpbot) hrd
          have hboth : p.gstar y' ≠ ⊥ ∧ p.fstar (p.Astar y') ≠ ⊤ := by
            have hh : p.gstar y' ≠ ⊥ ∧ -p.fstar (p.Astar y') ≠ ⊥ :=
              EReal.add_ne_bot_iff.mp hedy
            simpa using hh
          let cf := (p.fstar (p.Astar y')).toReal
          let cg := (p.gstar y').toReal
          let v := p.dualValue.toReal
          have hcf : (cf : EReal) = p.fstar (p.Astar y') := EReal.coe_toReal hboth.2 (hfn _)
          have hcg : (cg : EReal) = p.gstar y' := EReal.coe_toReal (hgn _) hboth.1
          have hv : (v : EReal) = p.dualValue := EReal.coe_toReal hdtop hdv
          have hvval : v = cg - cf := by
            have hdy : p.dualAt y' = p.dualValue := le_antisymm (le_iSup p.dualAt y') (by rw [← heq, hr]; exact hrd)
            rw [Program.dualAt, ← hcf, ← hcg, ← hv, ← EReal.coe_sub] at hdy
            exact (EReal.coe_eq_coe_iff.mp hdy).symm
          obtain ⟨s, LD, hs0, hsD⟩ := hsupportD
          have hsval : s = -v := by
            rw [hd0, ← hv, ← EReal.coe_neg] at hs0
            exact (EReal.coe_eq_coe_iff.mp hs0).symm
          obtain ⟨x, hx, -⟩ := p.ePair.represents_right (-LD)
          have hLD : ∀ z', LD z' = -p.ePair.pair x z' := by
            intro z'
            have hh := hx z'
            change -LD z' = p.ePair.pair x z' at hh
            linarith only [hh]
          have hcrossD : ∀ (x' : E') (w' : F'),
              (p.ePair.pair x x' : EReal) - p.fstar x' ≤
                ((p.fPair.pair (p.A x) w' : EReal) - p.gstar w') + (v : EReal) := by
            intro x' w'
            by_cases hfx : p.fstar x' = ⊤
            · simp [hfx]
            by_cases hgy : p.gstar w' = ⊥
            · simp [hgy]
            let a := (p.fstar x').toReal
            let b := (p.gstar w').toReal
            have hfa : (a : EReal) = p.fstar x' := EReal.coe_toReal hfx (hfn _)
            have hgb : (b : EReal) = p.gstar w' := EReal.coe_toReal (hgn _) hgy
            have hh := (hsD (p.Astar w' - x')).trans
              (iInf_le (fun z => (-p.gstar z) - (-p.fstar (p.Astar z - (p.Astar w' - x')))) w')
            have he : p.Astar w' - (p.Astar w' - x') = x' := by abel
            rw [he, hsval, hLD] at hh
            simp only [map_sub, LinearMap.sub_apply] at hh
            rw [← hfa, ← hgb, ← EReal.coe_neg, ← EReal.coe_neg, ← EReal.coe_sub, ← EReal.coe_add] at hh
            have hhr := EReal.coe_le_coe_iff.mp hh
            rw [← hfa, ← hgb, ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_add]
            apply EReal.coe_le_coe_iff.mpr
            rw [p.adjoint]
            linarith only [hhr]
          have hfbound : p.f x ≤ ((p.fPair.pair (p.A x) y' - cg + v : ℝ) : EReal) := by
            apply biconjE p.f p.fstar p.ePair.pair p.f_convex p.f_lsc p.f_no_neg_inf
              p.f_some_finite (fun _ => rfl) p.ePair.continuous_left
              (fun m => by obtain ⟨z', hz', -⟩ := p.ePair.represents_left m; exact ⟨z', hz'⟩)
              (p.Astar y') cf hcf.symm x
            intro z'
            have hh := hcrossD z' y'
            simpa only [← hcg, ← EReal.coe_sub, ← EReal.coe_add] using hh
          have hnegGstar : ∀ w', -p.gstar w' =
              ⨆ z : F, (((-p.fPair.pair) z w' : ℝ) : EReal) - (-p.g z) := by
            intro w'
            have hh : -p.gstar w' = ⨆ z : F, -((p.fPair.pair z w' : EReal) - p.g z) :=
              EReal.negOrderIso.map_iInf _
            rw [hh]
            apply iSup_congr
            intro z
            simp only [LinearMap.neg_apply]
            simpa only [sub_eq_add_neg, neg_neg, EReal.coe_neg, add_comm] using
              (EReal.neg_sub (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _)))
          have hgBound : -p.g (p.A x) ≤ ((v - (p.ePair.pair x (p.Astar y') - cf) : ℝ) : EReal) := by
            apply biconjF (fun z => -p.g z) (fun w' => -p.gstar w') (-p.fPair.pair)
              p.g_concave p.g_usc (fun z => by simpa using p.g_no_pos_inf z)
              (by obtain ⟨z, hz⟩ := p.g_some_finite; exact ⟨z, by simpa using hz⟩)
              hnegGstar
              (fun w' => by
                have hh := (p.fPair.continuous_left w').neg
                convert hh using 1 <;> ext z <;> simp)
              (fun m => by
                obtain ⟨w', hw', -⟩ := p.fPair.represents_left (-m)
                refine ⟨w', fun z => ?_⟩
                have hh := hw' z
                change -m z = p.fPair.pair z w' at hh
                change m z = -p.fPair.pair z w'
                linarith only [hh])
              y' (-cg) (by simpa only [EReal.coe_neg, hcg]) (p.A x)
            intro w'
            by_cases hw : p.gstar w' = ⊥
            · simp [hw]
            let b := (p.gstar w').toReal
            have hgb : (b : EReal) = p.gstar w' := EReal.coe_toReal (hgn _) hw
            have hh := hcrossD (p.Astar y') w'
            rw [← hcf, ← hgb, ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_add] at hh
            have hhr := EReal.coe_le_coe_iff.mp hh
            simp only [LinearMap.neg_apply, ← hgb, ← EReal.coe_neg, ← EReal.coe_sub]
            apply EReal.coe_le_coe_iff.mpr
            linarith only [hhr]
          have hprbound : p.primalAt 0 x ≤ (v : EReal) := by
            have hh := add_le_add hfbound hgBound
            have hsum : p.fPair.pair (p.A x) y' - cg + v +
                (v - (p.ePair.pair x (p.Astar y') - cf)) = v := by
              rw [p.adjoint]
              rw [hvval]
              ring
            rw [← EReal.coe_add, hsum] at hh
            rw [Program.primalAt, sub_zero, sub_eq_add_neg]
            exact hh
          have hxeq : p.primalAt 0 x = p.h 0 := by
            apply le_antisymm
            · simpa only [hv, ← heq] using hprbound
            · exact iInf_le _ _
          have hxf : p.f x ≠ ⊤ ∧ p.g (p.A x) ≠ ⊥ := by
            simpa only [sub_zero] using (hprfinite 0 x).mp (by rw [hxeq]; exact hptop)
          have hprimal : ∃ x : E, IsPrimalSolution p x := by
            exact ⟨x, (lt_top_iff_ne_top.mpr hxf.1), (bot_lt_iff_ne_bot.mpr hxf.2), hxeq⟩
          exact ⟨hprimal, hdual, heq, hptop, hpbot⟩
