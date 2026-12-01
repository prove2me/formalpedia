-- Prove2me | solution 1 for BenchmarkTracking.Verification.dual_change_of_variables
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T05:44:47.541227+00:00
-- url     : https://prove2.me/submissions/b695a477-b548-4604-bfc3-3542c0bf7b9d

import Mathlib
import Definitions.hex_5c.hex_90.Def_BenchmarkTracking_Verification_Model
import Definitions.hex_5a.hex_52.Def_BenchmarkTracking_Verification_Analysis
import Definitions.hex_0f.hex_f0.Def_BenchmarkTracking_Verification_PDE

open Set

namespace BenchmarkTracking.Verification.C2

theorem uniqueDiffOn_Q : UniqueDiffOn ℝ ((Ici (0:ℝ)) ×ˢ (Ici (0:ℝ))) :=
  (uniqueDiffOn_Ici 0).prod (uniqueDiffOn_Ici 0)

theorem sec1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ × ℝ → E} {F' : ℝ × ℝ →L[ℝ] E} {a b : ℝ} (hb : 0 ≤ b)
    (hF : HasFDerivWithinAt F F' (Ici 0 ×ˢ Ici 0) (a, b)) :
    HasDerivWithinAt (fun a' => F (a', b)) (F' (1, 0)) (Ici 0) a := by
  have h1 : HasDerivWithinAt (fun a' : ℝ => (a', b)) ((1:ℝ), (0:ℝ)) (Ici 0) a :=
    (hasDerivWithinAt_id a _).prodMk (hasDerivWithinAt_const a _ b)
  exact hF.comp_hasDerivWithinAt a h1 (fun a' (ha' : a' ∈ Ici (0:ℝ)) => (⟨ha', hb⟩ : (a', b) ∈ Ici (0:ℝ) ×ˢ Ici (0:ℝ)))

theorem sec2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ × ℝ → E} {F' : ℝ × ℝ →L[ℝ] E} {a b : ℝ} (ha : 0 ≤ a)
    (hF : HasFDerivWithinAt F F' (Ici 0 ×ˢ Ici 0) (a, b)) :
    HasDerivWithinAt (fun b' => F (a, b')) (F' (0, 1)) (Ici 0) b := by
  have h1 : HasDerivWithinAt (fun b' : ℝ => (a, b')) ((0:ℝ), (1:ℝ)) (Ici 0) b :=
    (hasDerivWithinAt_const b _ a).prodMk (hasDerivWithinAt_id b _)
  exact hF.comp_hasDerivWithinAt b h1 (fun b' (hb' : b' ∈ Ici (0:ℝ)) => (⟨ha, hb'⟩ : (a, b') ∈ Ici (0:ℝ) ×ˢ Ici (0:ℝ)))

/-- For a `C¹` function on the closed quadrant, the within-partial derivatives are given by
the Fréchet derivative within the quadrant. -/
theorem pd_eq {l : ℝ → ℝ → ℝ} (hl : DifferentiableOn ℝ (fun q : ℝ × ℝ => l q.1 q.2) (Ici 0 ×ˢ Ici 0))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    HasDerivWithinAt (fun a' => l a' b)
        (fderivWithin ℝ (fun q : ℝ × ℝ => l q.1 q.2) (Ici 0 ×ˢ Ici 0) (a, b) (1, 0)) (Ici 0) a ∧
      HasDerivWithinAt (fun b' => l a b')
        (fderivWithin ℝ (fun q : ℝ × ℝ => l q.1 q.2) (Ici 0 ×ˢ Ici 0) (a, b) (0, 1)) (Ici 0) b ∧
      pd2₁ l (Ici 0) a b =
        fderivWithin ℝ (fun q : ℝ × ℝ => l q.1 q.2) (Ici 0 ×ˢ Ici 0) (a, b) (1, 0) ∧
      pd2₂ l (Ici 0) a b =
        fderivWithin ℝ (fun q : ℝ × ℝ => l q.1 q.2) (Ici 0 ×ˢ Ici 0) (a, b) (0, 1) := by
  have hF := (hl (a, b) ⟨ha, hb⟩).hasFDerivWithinAt
  have h1 := sec1 (F := fun q : ℝ × ℝ => l q.1 q.2) hb hF
  have h2 := sec2 (F := fun q : ℝ × ℝ => l q.1 q.2) ha hF
  exact ⟨h1, h2, h1.derivWithin (uniqueDiffOn_Ici 0 a ha), h2.derivWithin (uniqueDiffOn_Ici 0 b hb)⟩

/-- Package of all first and second within-partial derivative facts for a `C²` function on the
closed quadrant. -/
structure C2Facts (l : ℝ → ℝ → ℝ) : Prop where
  d1 : ∀ a b, 0 ≤ a → 0 ≤ b → HasDerivWithinAt (fun a' => l a' b) (pd2₁ l (Ici 0) a b) (Ici 0) a
  d2 : ∀ a b, 0 ≤ a → 0 ≤ b → HasDerivWithinAt (fun b' => l a b') (pd2₂ l (Ici 0) a b) (Ici 0) b
  d11 : ∀ a b, 0 ≤ a → 0 ≤ b → HasDerivWithinAt (fun a' => pd2₁ l (Ici 0) a' b)
    (pd2₁ (pd2₁ l (Ici 0)) (Ici 0) a b) (Ici 0) a
  d12 : ∀ a b, 0 ≤ a → 0 ≤ b → HasDerivWithinAt (fun b' => pd2₁ l (Ici 0) a b')
    (pd2₂ (pd2₁ l (Ici 0)) (Ici 0) a b) (Ici 0) b
  d22 : ∀ a b, 0 ≤ a → 0 ≤ b → HasDerivWithinAt (fun b' => pd2₂ l (Ici 0) a b')
    (pd2₂ (pd2₂ l (Ici 0)) (Ici 0) a b) (Ici 0) b
  c0 : ContinuousOn (fun q : ℝ × ℝ => l q.1 q.2) (Ici 0 ×ˢ Ici 0)
  c1 : ContinuousOn (fun q : ℝ × ℝ => pd2₁ l (Ici 0) q.1 q.2) (Ici 0 ×ˢ Ici 0)
  c2 : ContinuousOn (fun q : ℝ × ℝ => pd2₂ l (Ici 0) q.1 q.2) (Ici 0 ×ˢ Ici 0)
  c11 : ContinuousOn (fun q : ℝ × ℝ => pd2₁ (pd2₁ l (Ici 0)) (Ici 0) q.1 q.2) (Ici 0 ×ˢ Ici 0)
  c12 : ContinuousOn (fun q : ℝ × ℝ => pd2₂ (pd2₁ l (Ici 0)) (Ici 0) q.1 q.2) (Ici 0 ×ˢ Ici 0)
  c22 : ContinuousOn (fun q : ℝ × ℝ => pd2₂ (pd2₂ l (Ici 0)) (Ici 0) q.1 q.2) (Ici 0 ×ˢ Ici 0)

theorem c2Facts {l : ℝ → ℝ → ℝ}
    (hl : ContDiffOn ℝ 2 (fun q : ℝ × ℝ => l q.1 q.2) (Ici 0 ×ˢ Ici 0)) : C2Facts l := by
  set Q : Set (ℝ × ℝ) := Ici 0 ×ˢ Ici 0 with hQ
  set L : ℝ × ℝ → ℝ := fun q => l q.1 q.2 with hL
  have hU : UniqueDiffOn ℝ Q := uniqueDiffOn_Q
  have hdiff : DifferentiableOn ℝ L Q := hl.differentiableOn (by norm_num)
  set D := fderivWithin ℝ L Q with hDdef
  have hD : ContDiffOn ℝ 1 D Q := hl.fderivWithin hU (by norm_num)
  set G1 : ℝ × ℝ → ℝ := fun q => D q (1, 0) with hG1
  set G2 : ℝ × ℝ → ℝ := fun q => D q (0, 1) with hG2
  have hG1c : ContDiffOn ℝ 1 G1 Q := hD.clm_apply contDiffOn_const
  have hG2c : ContDiffOn ℝ 1 G2 Q := hD.clm_apply contDiffOn_const
  have e1 : ∀ a b, 0 ≤ a → 0 ≤ b → pd2₁ l (Ici 0) a b = G1 (a, b) :=
    fun a b ha hb => (pd_eq hdiff ha hb).2.2.1
  have e2 : ∀ a b, 0 ≤ a → 0 ≤ b → pd2₂ l (Ici 0) a b = G2 (a, b) :=
    fun a b ha hb => (pd_eq hdiff ha hb).2.2.2
  -- transfer: functions l1, l2 agree with G1, G2 on Q
  have hl1 : ∀ q ∈ Q, (fun q : ℝ × ℝ => pd2₁ l (Ici 0) q.1 q.2) q = G1 q :=
    fun q hq => e1 q.1 q.2 hq.1 hq.2
  have hl2 : ∀ q ∈ Q, (fun q : ℝ × ℝ => pd2₂ l (Ici 0) q.1 q.2) q = G2 q :=
    fun q hq => e2 q.1 q.2 hq.1 hq.2
  have hl1c : ContDiffOn ℝ 1 (fun q : ℝ × ℝ => pd2₁ l (Ici 0) q.1 q.2) Q :=
    hG1c.congr hl1
  have hl2c : ContDiffOn ℝ 1 (fun q : ℝ × ℝ => pd2₂ l (Ici 0) q.1 q.2) Q :=
    hG2c.congr hl2
  have hl1d := hl1c.differentiableOn (by norm_num)
  have hl2d := hl2c.differentiableOn (by norm_num)
  have hD1 : ContinuousOn (fderivWithin ℝ (fun q : ℝ × ℝ => pd2₁ l (Ici 0) q.1 q.2) Q) Q :=
    hl1c.continuousOn_fderivWithin hU le_rfl
  have hD2 : ContinuousOn (fderivWithin ℝ (fun q : ℝ × ℝ => pd2₂ l (Ici 0) q.1 q.2) Q) Q :=
    hl2c.continuousOn_fderivWithin hU le_rfl
  have p11 := fun a b (ha : 0 ≤ a) (hb : 0 ≤ b) => pd_eq (l := pd2₁ l (Ici 0)) hl1d ha hb
  have p22 := fun a b (ha : 0 ≤ a) (hb : 0 ≤ b) => pd_eq (l := pd2₂ l (Ici 0)) hl2d ha hb
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b ha hb
    have := (pd_eq hdiff ha hb)
    rw [this.2.2.1]; exact this.1
  · intro a b ha hb
    have := (pd_eq hdiff ha hb)
    rw [this.2.2.2]; exact this.2.1
  · intro a b ha hb
    rw [(p11 a b ha hb).2.2.1]; exact (p11 a b ha hb).1
  · intro a b ha hb
    rw [(p11 a b ha hb).2.2.2]; exact (p11 a b ha hb).2.1
  · intro a b ha hb
    rw [(p22 a b ha hb).2.2.2]; exact (p22 a b ha hb).2.1
  · exact hl.continuousOn
  · exact hl1c.continuousOn
  · exact hl2c.continuousOn
  · refine ContinuousOn.congr (f := fun q => fderivWithin ℝ
      (fun q : ℝ × ℝ => pd2₁ l (Ici 0) q.1 q.2) Q q (1, 0)) ?_ ?_
    · exact hD1.clm_apply continuousOn_const
    · intro q hq; exact (p11 q.1 q.2 hq.1 hq.2).2.2.1
  · refine ContinuousOn.congr (f := fun q => fderivWithin ℝ
      (fun q : ℝ × ℝ => pd2₁ l (Ici 0) q.1 q.2) Q q (0, 1)) ?_ ?_
    · exact hD1.clm_apply continuousOn_const
    · intro q hq; exact (p11 q.1 q.2 hq.1 hq.2).2.2.2
  · refine ContinuousOn.congr (f := fun q => fderivWithin ℝ
      (fun q : ℝ × ℝ => pd2₂ l (Ici 0) q.1 q.2) Q q (0, 1)) ?_ ?_
    · exact hD2.clm_apply continuousOn_const
    · intro q hq; exact (p22 q.1 q.2 hq.1 hq.2).2.2.2

end BenchmarkTracking.Verification.C2

namespace BenchmarkTracking.Verification.C2

theorem dw_of {f g : ℝ → ℝ} {s : Set ℝ} {x g' : ℝ} (hs : UniqueDiffWithinAt ℝ s x) (hx : x ∈ s)
    (heq : ∀ t ∈ s, f t = g t) (hg : HasDerivWithinAt g g' s x) : derivWithin f s x = g' := by
  rw [derivWithin_congr heq (heq x hx)]; exact hg.derivWithin hs

theorem zero_of_pos {f : ℝ → ℝ} (hc : ContinuousWithinAt f (Ici 0) 0)
    (h : ∀ r, 0 < r → f r = 0) : f 0 = 0 := by
  have h1 : Filter.Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds (f 0)) :=
    hc.tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
  have h2 : Filter.Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (h r hr).symm
  exact tendsto_nhds_unique h1 h2

/-- continuity of a section `r ↦ F (r, z)` within `[0,∞)` from continuity on the quadrant -/
theorem sec_cont {F : ℝ × ℝ → ℝ} (hF : ContinuousOn F (Ici 0 ×ˢ Ici 0)) {z : ℝ} (hz : 0 ≤ z) :
    ContinuousWithinAt (fun r => F (r, z)) (Ici 0) 0 := by
  have : ContinuousOn (fun r : ℝ => F (r, z)) (Ici 0) :=
    hF.comp (Continuous.continuousOn (by fun_prop)) (fun r hr => ⟨hr, hz⟩)
  exact this 0 (Set.mem_Ici.mpr le_rfl)

end BenchmarkTracking.Verification.C2

namespace BenchmarkTracking.Verification

open C2

theorem sol38_at_zero {d : ℕ} (M : Params d) (ρ : ℝ) (l : ℝ → ℝ → ℝ)
    (hl : IsClassicalSol38 M ρ l) (z : ℝ) (hz : 0 < z) :
    M.alpha ^ 2 / 2 * pd2₁ (pd2₁ l (Ici 0)) (Ici 0) 0 z + (M.alpha ^ 2 / 2 - ρ) * pd2₁ l (Ici 0) 0 z +
      1 / 2 * M.sigmaZ ^ 2 * z ^ 2 * pd2₂ (pd2₂ l (Ici 0)) (Ici 0) 0 z + M.muZ * z * pd2₂ l (Ici 0) 0 z +
      M.kappa2 * z * pd2₂ (pd2₁ l (Ici 0)) (Ici 0) 0 z +
      (M.kappa2 - M.muZ) * M.beta * z * Real.exp (-0) +
      (1 - M.p) / M.p * M.beta ^ (-M.p / (1 - M.p)) * Real.exp (M.p / (1 - M.p) * 0) =
      ρ * l 0 z := by
  have F := c2Facts hl.1
  set f : ℝ → ℝ := fun r => M.alpha ^ 2 / 2 * pd2₁ (pd2₁ l (Ici 0)) (Ici 0) r z +
      (M.alpha ^ 2 / 2 - ρ) * pd2₁ l (Ici 0) r z +
      1 / 2 * M.sigmaZ ^ 2 * z ^ 2 * pd2₂ (pd2₂ l (Ici 0)) (Ici 0) r z +
      M.muZ * z * pd2₂ l (Ici 0) r z +
      M.kappa2 * z * pd2₂ (pd2₁ l (Ici 0)) (Ici 0) r z +
      (M.kappa2 - M.muZ) * M.beta * z * Real.exp (-r) +
      (1 - M.p) / M.p * M.beta ^ (-M.p / (1 - M.p)) * Real.exp (M.p / (1 - M.p) * r) -
      ρ * l r z with hf
  have hc : ContinuousWithinAt f (Ici 0) 0 := by
    have a1 := sec_cont F.c11 hz.le
    have a2 := sec_cont F.c1 hz.le
    have a3 := sec_cont F.c22 hz.le
    have a4 := sec_cont F.c2 hz.le
    have a5 := sec_cont F.c12 hz.le
    have a6 := sec_cont F.c0 hz.le
    simp only at a1 a2 a3 a4 a5 a6
    have e1 : ContinuousWithinAt (fun r : ℝ => Real.exp (-r)) (Ici 0) 0 :=
      (Real.continuous_exp.comp continuous_neg).continuousWithinAt
    have e2 : ContinuousWithinAt (fun r : ℝ => Real.exp (M.p / (1 - M.p) * r)) (Ici 0) 0 :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousWithinAt
    exact ((((((((continuousWithinAt_const.mul a1).add (continuousWithinAt_const.mul a2)).add
      (continuousWithinAt_const.mul a3)).add (continuousWithinAt_const.mul a4)).add
      (continuousWithinAt_const.mul a5)).add (continuousWithinAt_const.mul e1)).add
      (continuousWithinAt_const.mul e2)).sub (continuousWithinAt_const.mul a6))
  have := zero_of_pos hc (fun r hr => by rw [hf]; simp only; rw [hl.2.1 r z hr hz]; ring)
  rw [hf] at this
  simp only at this
  linarith

theorem sol338_at_zero {d : ℕ} (M : Params d) (ρ : ℝ) (ψ : ℝ → ℝ → ℝ)
    (hψ : IsClassicalSol338 M ρ ψ) (h : ℝ) (hh : 0 < h) :
    M.alpha ^ 2 / 2 * pd2₁ (pd2₁ ψ (Ici 0)) (Ici 0) 0 h + (M.alpha ^ 2 / 2 - ρ) * pd2₁ ψ (Ici 0) 0 h +
      M.sigmaB ^ 2 / 2 * pd2₂ (pd2₂ ψ (Ici 0)) (Ici 0) 0 h - M.muB * pd2₂ ψ (Ici 0) 0 h -
      M.kappa1 * pd2₂ (pd2₁ ψ (Ici 0)) (Ici 0) 0 h = ρ * ψ 0 h := by
  have F := c2Facts hψ.1
  set f : ℝ → ℝ := fun r => M.alpha ^ 2 / 2 * pd2₁ (pd2₁ ψ (Ici 0)) (Ici 0) r h +
      (M.alpha ^ 2 / 2 - ρ) * pd2₁ ψ (Ici 0) r h +
      M.sigmaB ^ 2 / 2 * pd2₂ (pd2₂ ψ (Ici 0)) (Ici 0) r h - M.muB * pd2₂ ψ (Ici 0) r h -
      M.kappa1 * pd2₂ (pd2₁ ψ (Ici 0)) (Ici 0) r h - ρ * ψ r h with hf
  have hc : ContinuousWithinAt f (Ici 0) 0 := by
    have a1 := sec_cont F.c11 hh.le
    have a2 := sec_cont F.c1 hh.le
    have a3 := sec_cont F.c22 hh.le
    have a4 := sec_cont F.c2 hh.le
    have a5 := sec_cont F.c12 hh.le
    have a6 := sec_cont F.c0 hh.le
    simp only at a1 a2 a3 a4 a5 a6
    exact (((((continuousWithinAt_const.mul a1).add (continuousWithinAt_const.mul a2)).add
      (continuousWithinAt_const.mul a3)).sub (continuousWithinAt_const.mul a4)).sub
      (continuousWithinAt_const.mul a5)).sub (continuousWithinAt_const.mul a6)
  have := zero_of_pos hc (fun r hr => by rw [hf]; simp only; rw [hψ.2.1 r h hr hh]; ring)
  rw [hf] at this
  simp only at this
  linarith

theorem rr_facts {β y : ℝ} (hβ : 0 < β) (hy : y ∈ Ioc 0 β) :
    0 ≤ -Real.log (y / β) ∧ HasDerivAt (fun y' => -Real.log (y' / β)) (-(1 / y)) y ∧
      Real.exp (-(-Real.log (y / β))) = y / β := by
  obtain ⟨hy0, hyβ⟩ := hy
  refine ⟨?_, ?_, ?_⟩
  · have : y / β ≤ 1 := (div_le_one hβ).mpr hyβ
    have : Real.log (y / β) ≤ 0 := Real.log_nonpos (by positivity) this
    linarith
  · have h1 : HasDerivAt (fun y' => y' / β) (1 / β) y := (hasDerivAt_id y).div_const β
    have h2 := (Real.hasDerivAt_log (by positivity : y / β ≠ 0)).comp y h1
    have h3 := h2.neg
    have hβ0 : β ≠ 0 := hβ.ne'
    have hy0' : y ≠ 0 := hy0.ne'
    refine HasDerivAt.congr_deriv h3 ?_
    field_simp
  · rw [neg_neg, Real.exp_log (by positivity)]

end BenchmarkTracking.Verification

open BenchmarkTracking.Verification BenchmarkTracking.Verification.C2

theorem solution {d : ℕ} (M : Params d) (hβ : 0 < M.beta) (ρ : ℝ)
    (l ψ : ℝ → ℝ → ℝ) (hl : IsClassicalSol38 M ρ l) (hψ : IsClassicalSol338 M ρ ψ)
    (hpos : ∀ r h z : ℝ, 0 < r → 0 ≤ h → 0 ≤ z →
      0 < pd2₁ l (Ici 0) r z + pd2₁ (pd2₁ l (Ici 0)) (Ici 0) r z +
        pd2₁ ψ (Ici 0) r h + pd2₁ (pd2₁ ψ (Ici 0)) (Ici 0) r h) :
    IsClassicalSolDual M ρ
        (fun y h z => l (-Real.log (y / M.beta)) z + ψ (-Real.log (y / M.beta)) h) ∧
      ∀ h z : ℝ, 0 ≤ h → 0 ≤ z →
        StrictConvexOn ℝ (Ioc 0 M.beta)
          (fun y => l (-Real.log (y / M.beta)) z + ψ (-Real.log (y / M.beta)) h) := by
  set Y : Set ℝ := Ioc 0 M.beta with hY
  set S : Set ℝ := Ici 0 with hS
  set rr : ℝ → ℝ := fun y => -Real.log (y / M.beta) with hrr
  set u : ℝ → ℝ → ℝ → ℝ := fun y h z => l (rr y) z + ψ (rr y) h with hu
  have Fl := c2Facts hl.1
  have Fψ := c2Facts hψ.1
  have hUY : UniqueDiffOn ℝ Y := uniqueDiffOn_Ioc 0 M.beta
  have hUS : UniqueDiffOn ℝ S := uniqueDiffOn_Ici 0
  have hmaps : MapsTo rr Y S := fun y hy => (rr_facts hβ hy).1
  -- first derivative in y
  set Uy : ℝ → ℝ → ℝ → ℝ := fun y h z =>
    -(1 / y) * (pd2₁ l S (rr y) z + pd2₁ ψ S (rr y) h) with hUy
  have D1 : ∀ y h z, y ∈ Y → 0 ≤ h → 0 ≤ z →
      HasDerivWithinAt (fun y' => u y' h z) (Uy y h z) Y y := by
    intro y h z hy hh hz
    obtain ⟨hr0, hrd, -⟩ := rr_facts hβ hy
    have a := (Fl.d1 (rr y) z hr0 hz).comp y hrd.hasDerivWithinAt hmaps
    have b := (Fψ.d1 (rr y) h hr0 hh).comp y hrd.hasDerivWithinAt hmaps
    exact (a.add b).congr_deriv (by simp only [hUy]; ring)
  have P1 : ∀ y h z, y ∈ Y → 0 ≤ h → 0 ≤ z → pd3₁ u Y y h z = Uy y h z :=
    fun y h z hy hh hz => (D1 y h z hy hh hz).derivWithin (hUY y hy)
  -- second derivative in y
  set Uyy : ℝ → ℝ → ℝ → ℝ := fun y h z =>
    (pd2₁ l S (rr y) z + pd2₁ ψ S (rr y) h + pd2₁ (pd2₁ l S) S (rr y) z +
      pd2₁ (pd2₁ ψ S) S (rr y) h) / y ^ 2 with hUyy
  have D2 : ∀ y h z, y ∈ Y → 0 ≤ h → 0 ≤ z →
      HasDerivWithinAt (fun y' => Uy y' h z) (Uyy y h z) Y y := by
    intro y h z hy hh hz
    obtain ⟨hr0, hrd, -⟩ := rr_facts hβ hy
    have hy0 : y ≠ 0 := hy.1.ne'
    have a := (Fl.d11 (rr y) z hr0 hz).comp y hrd.hasDerivWithinAt hmaps
    have b := (Fψ.d11 (rr y) h hr0 hh).comp y hrd.hasDerivWithinAt hmaps
    have c : HasDerivWithinAt (fun y' : ℝ => -(1 / y')) (1 / y ^ 2) Y y := by
      have := ((hasDerivAt_inv hy0).neg).hasDerivWithinAt (s := Y)
      simp only [neg_neg] at this
      simp only [one_div]
      exact this
    have := c.mul (a.add b)
    refine this.congr_deriv ?_
    simp only [hUyy, Pi.add_apply, Function.comp_apply]
    field_simp
    ring
  have P11 : ∀ y h z, y ∈ Y → 0 ≤ h → 0 ≤ z → pd3₁ (pd3₁ u Y) Y y h z = Uyy y h z :=
    fun y h z hy hh hz => dw_of (hUY y hy) hy (fun t ht => P1 t h z ht hh hz) (D2 y h z hy hh hz)
  -- mixed derivatives of u_y
  have P12 : ∀ y h z, y ∈ Y → 0 ≤ h → 0 ≤ z →
      pd3₂ (pd3₁ u Y) S y h z = -(1 / y) * pd2₂ (pd2₁ ψ S) S (rr y) h := by
    intro y h z hy hh hz
    obtain ⟨hr0, -, -⟩ := rr_facts hβ hy
    apply dw_of (hUS h hh) hh (g := fun h' => Uy y h' z) (fun t ht => P1 y t z hy ht hz)
    have := ((Fψ.d12 (rr y) h hr0 hh).const_add (pd2₁ l S (rr y) z)).const_mul (-(1 / y))
    exact this
  have P13 : ∀ y h z, y ∈ Y → 0 ≤ h → 0 ≤ z →
      pd3₃ (pd3₁ u Y) S y h z = -(1 / y) * pd2₂ (pd2₁ l S) S (rr y) z := by
    intro y h z hy hh hz
    obtain ⟨hr0, -, -⟩ := rr_facts hβ hy
    apply dw_of (hUS z hz) hz (g := fun z' => Uy y h z') (fun t ht => P1 y h t hy hh ht)
    have := ((Fl.d12 (rr y) z hr0 hz).add_const (pd2₁ ψ S (rr y) h)).const_mul (-(1 / y))
    exact this
  -- derivatives in h and z
  have D2h : ∀ y h z, y ∈ Y → 0 ≤ h → 0 ≤ z →
      HasDerivWithinAt (fun h' => u y h' z) (pd2₂ ψ S (rr y) h) S h := by
    intro y h z hy hh hz
    obtain ⟨hr0, -, -⟩ := rr_facts hβ hy
    exact (Fψ.d2 (rr y) h hr0 hh).const_add _
  have P2 : ∀ y h z, y ∈ Y → 0 ≤ h → 0 ≤ z → pd3₂ u S y h z = pd2₂ ψ S (rr y) h :=
    fun y h z hy hh hz => (D2h y h z hy hh hz).derivWithin (hUS h hh)
  have P22 : ∀ y h z, y ∈ Y → 0 ≤ h → 0 ≤ z →
      pd3₂ (pd3₂ u S) S y h z = pd2₂ (pd2₂ ψ S) S (rr y) h := by
    intro y h z hy hh hz
    obtain ⟨hr0, -, -⟩ := rr_facts hβ hy
    exact dw_of (hUS h hh) hh (fun t ht => P2 y t z hy ht hz) (Fψ.d22 (rr y) h hr0 hh)
  have D3z : ∀ y h z, y ∈ Y → 0 ≤ h → 0 ≤ z →
      HasDerivWithinAt (fun z' => u y h z') (pd2₂ l S (rr y) z) S z := by
    intro y h z hy hh hz
    obtain ⟨hr0, -, -⟩ := rr_facts hβ hy
    exact (Fl.d2 (rr y) z hr0 hz).add_const _
  have P3 : ∀ y h z, y ∈ Y → 0 ≤ h → 0 ≤ z → pd3₃ u S y h z = pd2₂ l S (rr y) z :=
    fun y h z hy hh hz => (D3z y h z hy hh hz).derivWithin (hUS z hz)
  have P33 : ∀ y h z, y ∈ Y → 0 ≤ h → 0 ≤ z →
      pd3₃ (pd3₃ u S) S y h z = pd2₂ (pd2₂ l S) S (rr y) z := by
    intro y h z hy hh hz
    obtain ⟨hr0, -, -⟩ := rr_facts hβ hy
    exact dw_of (hUS z hz) hz (fun t ht => P3 y h t hy hh ht) (Fl.d22 (rr y) z hr0 hz)
  have P32 : ∀ y h z, y ∈ Y → 0 ≤ h → 0 ≤ z → pd3₂ (pd3₃ u S) S y h z = 0 := by
    intro y h z hy hh hz
    exact dw_of (hUS h hh) hh (g := fun _ => pd2₂ l S (rr y) z)
      (fun t ht => P3 y t z hy ht hz) (hasDerivWithinAt_const _ _ _)
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · -- C² regularity
    have hrrC : ContDiffOn ℝ 2 (fun q : ℝ × ℝ × ℝ => rr q.1) (Y ×ˢ S ×ˢ S) := by
      apply ContDiffOn.neg
      apply ContDiffOn.log
      · exact (contDiff_fst.contDiffOn).div_const _
      · intro q hq; exact (div_pos hq.1.1 hβ).ne'
    have g1 : ContDiffOn ℝ 2 (fun q : ℝ × ℝ × ℝ => (rr q.1, q.2.2)) (Y ×ˢ S ×ˢ S) :=
      hrrC.prodMk (contDiff_snd.comp contDiff_snd).contDiffOn
    have g2 : ContDiffOn ℝ 2 (fun q : ℝ × ℝ × ℝ => (rr q.1, q.2.1)) (Y ×ˢ S ×ˢ S) :=
      hrrC.prodMk (contDiff_fst.comp contDiff_snd).contDiffOn
    have m1 : MapsTo (fun q : ℝ × ℝ × ℝ => (rr q.1, q.2.2)) (Y ×ˢ S ×ˢ S) (S ×ˢ S) :=
      fun q hq => ⟨hmaps hq.1, hq.2.2⟩
    have m2 : MapsTo (fun q : ℝ × ℝ × ℝ => (rr q.1, q.2.1)) (Y ×ˢ S ×ˢ S) (S ×ˢ S) :=
      fun q hq => ⟨hmaps hq.1, hq.2.1⟩
    exact (hl.1.comp g1 m1).add (hψ.1.comp g2 m2)
  · -- the PDE
    intro y h z hy hh hz
    obtain ⟨hr0, -, hexp⟩ := rr_facts hβ hy
    have hy0 : y ≠ 0 := hy.1.ne'
    rw [P11 y h z hy hh.le hz.le, P1 y h z hy hh.le hz.le, P22 y h z hy hh.le hz.le,
      P2 y h z hy hh.le hz.le, P33 y h z hy hh.le hz.le, P3 y h z hy hh.le hz.le,
      P12 y h z hy hh.le hz.le, P13 y h z hy hh.le hz.le, P32 y h z hy hh.le hz.le]
    set r := rr y with hr
    have E38 : M.alpha ^ 2 / 2 * pd2₁ (pd2₁ l S) S r z + (M.alpha ^ 2 / 2 - ρ) * pd2₁ l S r z +
        1 / 2 * M.sigmaZ ^ 2 * z ^ 2 * pd2₂ (pd2₂ l S) S r z + M.muZ * z * pd2₂ l S r z +
        M.kappa2 * z * pd2₂ (pd2₁ l S) S r z +
        (M.kappa2 - M.muZ) * M.beta * z * Real.exp (-r) +
        (1 - M.p) / M.p * M.beta ^ (-M.p / (1 - M.p)) * Real.exp (M.p / (1 - M.p) * r) =
        ρ * l r z := by
      rcases hr0.eq_or_lt with h0 | h0
      · rw [show r = 0 from h0.symm]; exact sol38_at_zero M ρ l hl z hz
      · exact hl.2.1 r z h0 hz
    have E338 : M.alpha ^ 2 / 2 * pd2₁ (pd2₁ ψ S) S r h + (M.alpha ^ 2 / 2 - ρ) * pd2₁ ψ S r h +
        M.sigmaB ^ 2 / 2 * pd2₂ (pd2₂ ψ S) S r h - M.muB * pd2₂ ψ S r h -
        M.kappa1 * pd2₂ (pd2₁ ψ S) S r h = ρ * ψ r h := by
      rcases hr0.eq_or_lt with h0 | h0
      · rw [show r = 0 from h0.symm]; exact sol338_at_zero M ρ ψ hψ h hh
      · exact hψ.2.1 r h h0 hh
    have key1 : M.beta * Real.exp (-r) = y := by
      rw [hexp]; field_simp
    have key2 : M.beta ^ (-M.p / (1 - M.p)) * Real.exp (M.p / (1 - M.p) * r) =
        y ^ (-M.p / (1 - M.p)) := by
      rw [Real.rpow_def_of_pos hβ, Real.rpow_def_of_pos hy.1, ← Real.exp_add, hr]
      congr 1
      simp only [hrr]
      rw [Real.log_div hy0 hβ.ne']
      ring
    simp only [hUy, hUyy, hu]
    have h1 : ∀ X : ℝ, M.alpha ^ 2 / 2 * y ^ 2 * (X / y ^ 2) = M.alpha ^ 2 / 2 * X :=
      fun X => by field_simp
    have h2 : ∀ X : ℝ, ρ * y * (-(1 / y) * X) = -(ρ * X) := fun X => by field_simp
    have h3 : ∀ X : ℝ, M.kappa1 * y * (-(1 / y) * X) = -(M.kappa1 * X) := fun X => by field_simp
    have h4 : ∀ X : ℝ, M.kappa2 * z * y * (-(1 / y) * X) = -(M.kappa2 * z * X) :=
      fun X => by field_simp
    rw [h1, h2, h3, h4, ← key2]
    linear_combination E38 + E338 - ((M.kappa2 - M.muZ) * z) * key1
  · -- Neumann at y = β
    intro h z hh hz
    have hb : M.beta ∈ Y := ⟨hβ, le_rfl⟩
    rw [P1 M.beta h z hb hh hz]
    have : rr M.beta = 0 := by simp [hrr, div_self hβ.ne']
    have e1 : pd2₁ l S 0 z = 0 := hl.2.2 z hz
    have e2 : pd2₁ ψ S 0 h = 0 := hψ.2.2.1 h hh
    simp only [hUy, this, e1, e2]
    ring
  · intro y z hy hz
    rw [P2 y 0 z hy le_rfl hz, hψ.2.2.2 (rr y) (rr_facts hβ hy).1, (rr_facts hβ hy).2.2]
    field_simp
  · intro h z hh hz
    apply strictConvexOn_of_deriv2_pos (convex_Ioc 0 M.beta)
    · intro y hy; exact (D1 y h z hy hh hz).continuousWithinAt
    · intro x hx
      rw [interior_Ioc] at hx
      have hxY : x ∈ Y := Ioo_subset_Ioc_self hx
      have hnhds : ∀ t ∈ Ioo 0 M.beta, Y ∈ nhds t := fun t ht =>
        Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2) Ioo_subset_Ioc_self
      have hev : deriv (fun y => u y h z) =ᶠ[nhds x] (fun y => Uy y h z) := by
        filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
        exact ((D1 t h z (Ioo_subset_Ioc_self ht) hh hz).hasDerivAt (hnhds t ht)).deriv
      simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply,
        Function.id_def]
      rw [hev.deriv_eq, ((D2 x h z hxY hh hz).hasDerivAt (hnhds x hx)).deriv]
      simp only [hUyy]
      have hrpos : 0 < rr x := by
        simp only [hrr]
        have : x / M.beta < 1 := (div_lt_one hβ).mpr hx.2
        have := Real.log_neg (div_pos hx.1 hβ) this
        linarith
      have := hpos (rr x) h z hrpos hh hz
      apply div_pos _ (by have := hx.1; positivity)
      linarith
