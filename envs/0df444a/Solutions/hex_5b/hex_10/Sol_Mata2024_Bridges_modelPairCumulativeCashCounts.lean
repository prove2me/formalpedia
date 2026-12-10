-- Prove2me | solution 1 for Mata2024.Bridges.modelPairCumulativeCashCounts
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T17:47:06.961171+00:00
-- url     : https://prove2.me/submissions/04c3bdc8-6dea-4653-85ec-573e608e6818

import Theorems.hex_04.hex_54.Thm_Mata2024_Bridges_canonicalPairedWidthCumulativeCounts
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_a3.hex_aa.Thm_Noba2021_Bridges_modelAlternatingCountMoments
import Theorems.hex_82.hex_68.Thm_Noba2021_Bridges_modelCanonicalEpisodeSpecification
import Theorems.hex_d2.hex_51.Thm_Noba2021_Bridges_barrierTimeZeroClip
import Theorems.hex_df.hex_de.Thm_Noba2021_barrier_perturbation
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Noba2021
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Noba2021.Model P F)
    (q x a b : ℝ) (hq : 0<q) (ha : 0<a) (hab : a<b)
    (A B C D : ℕ→Ω→WithTop ℝ≥0)
    (hA0 : A 0 = firstAbove (lower M x) a)
    (hC0 : C 0 = firstAbove (lower M x) b)
    (hCycle : ∀ (u : ℝ) (U V : ℕ→Ω→WithTop ℝ≥0), (u=a ∧ U=A ∧ V=B) ∨ (u=b ∧ U=C ∧ V=D) →
      let E (p : ℝ≥0→ℝ) := firstAbove (fun t (_ : Unit) => LevyExtrema.SBA.runSup p t-p t) u ()
      ∀ n, (∀ ω, U n ω=⊤ → V n ω=⊤) ∧ (∀ ω, V n ω=⊤ → U (n+1) ω=⊤) ∧
        (∀ᵐ ω ∂P, ∀ s : ℝ≥0, U n ω=(s:WithTop ℝ≥0) →
          let L : ℝ≥0∞ := E (fun v => M.X (s+v) ω-M.X s ω)
          (V n ω:ℝ≥0∞)=(s:ℝ≥0∞)+L) ∧
        (∀ᵐ ω ∂P, ∀ s : ℝ≥0, V n ω=(s:WithTop ℝ≥0) →
          let L : ℝ≥0∞ := E (fun v => -(M.X (s+v) ω-M.X s ω))
          (U (n+1) ω:ℝ≥0∞)=(s:ℝ≥0∞)+L))
    (hAF : ∀ᵐ ω ∂P, (∀ n, A n ω ≤ B n ω ∧ B n ω ≤ A (n+1) ω) ∧
      ∀ t : ℝ≥0, ∃ N : ℕ, ∀ n ≥ N, (t:WithTop ℝ≥0) < A n ω ∧ (t:WithTop ℝ≥0) < B n ω)
    (hCF : ∀ᵐ ω ∂P, (∀ n, C n ω ≤ D n ω ∧ D n ω ≤ C (n+1) ω) ∧
      ∀ t : ℝ≥0, ∃ N : ℕ, ∀ n ≥ N, (t:WithTop ℝ≥0) < C n ω ∧ (t:WithTop ℝ≥0) < D n ω) :
    let π := barrier M a x
    let ρ := barrier M b x
    let ε := b-a
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      ((∑' n, if C n ω ≤ (t:WithTop ℝ≥0) then (1:ℝ≥0∞) else 0) ≤ ENNReal.ofReal ((π.L t ω-ρ.L t ω)/ε) ∧
        ENNReal.ofReal ((π.L t ω-ρ.L t ω)/ε) ≤ ∑' n, if A n ω ≤ (t:WithTop ℝ≥0) then (1:ℝ≥0∞) else 0) ∧
      ((∑' n, if D n ω ≤ (t:WithTop ℝ≥0) then (1:ℝ≥0∞) else 0) ≤ ENNReal.ofReal ((π.R t ω-ρ.R t ω)/ε) ∧
        ENNReal.ofReal ((π.R t ω-ρ.R t ω)/ε) ≤ ∑' n, if B n ω ≤ (t:WithTop ℝ≥0) then (1:ℝ≥0∞) else 0) := by
  dsimp only
  let π := barrier M a x
  let ρ := barrier M b x
  let ε := b-a
  have he : 0<ε := sub_pos.mpr hab
  have hb : 0<b := ha.trans hab
  have hπ := (Noba2021.reflection_exists P F M a x (Or.inl ha)).1
  have hρ := (Noba2021.reflection_exists P F M b x (Or.inl hb)).1
  have hπ0 := Noba2021.Bridges.barrierTimeZeroClip M a x π hπ
  have hρ0 := Noba2021.Bridges.barrierTimeZeroClip M b x ρ hρ
  have hABp := hCycle a A B (Or.inl ⟨rfl,rfl,rfl⟩)
  have hCDp := hCycle b C D (Or.inr ⟨rfl,rfl,rfl⟩)
  have hn := Noba2021.Bridges.modelCanonicalEpisodeSpecification M a x ha A B hA0 hABp
  have hw := Noba2021.Bridges.modelCanonicalEpisodeSpecification M b x hb C D hC0 hCDp
  have hpert := Noba2021.barrier_perturbation P F M a b x (Or.inl ha) hab
  filter_upwards [hn,hw,hpert,hπ0,hρ0,hAF,hCF] with ω ho hp ht hπz hρz hAFo hCFo
  let Y (t : ℝ) := if t<0 then 0 else x+M.X t.toNNReal ω
  obtain ⟨L,R,hL0,hR0,hLR,hS,hInit,hU,hD⟩ := ho
  obtain ⟨U,V,hU0,hV0,hUV,hT,hInit',hU',hD'⟩ := hp
  have hL₀ : 0 ≤ L 0-U 0 := by
    change 0 ≤ L ((0:ℝ≥0):ℝ)-U ((0:ℝ≥0):ℝ)
    rw [(hLR 0).1,(hUV 0).1,hπz.1,hρz.1]
    exact sub_nonneg.mpr (max_le_max le_rfl (by linarith))
  have hR₀ : 0 ≤ R 0-V 0 := by
    change 0 ≤ R ((0:ℝ≥0):ℝ)-V ((0:ℝ≥0):ℝ)
    rw [(hLR 0).2,(hUV 0).2,hπz.2,hρz.2,sub_self]
  have hLm : Monotone (fun u : ℝ≥0 => L u-U u) := by
    intro s t hst
    change L s-U s≤L t-U t
    rw [(hLR s).1,(hLR t).1,(hUV s).1,(hUV t).1]
    exact ht.1 hst
  have hRm : Monotone (fun u : ℝ≥0 => R u-V u) := by
    intro s t hst
    change R s-V s≤R t-V t
    rw [(hLR s).2,(hLR t).2,(hUV s).2,(hUV t).2]
    exact ht.2.1 hst
  have hg (t : ℝ≥0) : Y t-U t+V t-(Y t-L t+R t)∈Icc 0 ε := by
    rw [(hLR t).1,(hLR t).2,(hUV t).1,(hUV t).2]
    have he : Y t=x+M.X t ω := by unfold Y; rw [if_neg t.coe_nonneg.not_gt,Real.toNNReal_coe]
    rw [he]
    change reserve M x ρ t ω-reserve M x π t ω∈Icc 0 ε
    exact ht.2.2 t
  have hac : A 0 ω ≤ C 0 ω := by
    rw [hA0,hC0]
    unfold firstAbove
    apply sInf_le_sInf
    rintro s ⟨t,htt,hct,rfl⟩
    exact ⟨t,htt,hab.trans hct,rfl⟩
  have hpre (t : ℝ≥0) (hBefore : (t:WithTop ℝ≥0)<A 0 ω) :
      L t=U t ∧ R t=V t := by
    obtain ⟨hL,hR⟩ := hInit t hBefore
    obtain ⟨hU,hV⟩ := hInit' t (hBefore.trans_le hac)
    exact ⟨hL.trans hU.symm,hR.trans hV.symm⟩
  have H := Mata2024.Bridges.canonicalPairedWidthCumulativeCounts Y a b q ha hab hq L R U V
    hL0 hR0 hU0 hV0 hL₀ hR₀ hLm hRm
    (fun n => A n ω) (fun n => B n ω) (fun n => C n ω) (fun n => D n ω)
    hAFo.1 hCFo.1 (fun t => by obtain ⟨n,hn⟩ := hAFo.2 t; exact ⟨n,(hn n le_rfl).1⟩)
      (fun t => by obtain ⟨n,hn⟩ := hCFo.2 t; exact ⟨n,(hn n le_rfl).1⟩)
    (fun t => ⟨hS t,hT t,hg t⟩) hpre hU hD (fun n t h => (hU' n t h).1)
      (fun n t h => (hD' n t h).1)
  intro t
  have H' := H t
  simpa only [ε,(hLR t).1,(hLR t).2,(hUV t).1,(hUV t).2] using H'
