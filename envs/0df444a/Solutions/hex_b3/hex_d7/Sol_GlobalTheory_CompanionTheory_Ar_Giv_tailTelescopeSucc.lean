-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.tailTelescopeSucc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:26:01.451601+00:00
-- url     : https://prove2.me/submissions/9b7fbb1e-79de-49e8-b322-cfd565d30855

import Mathlib
import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_10.hex_2d.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailBound
import Definitions.hex_a8.hex_90.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CompChartEventuallyEq
import Definitions.hex_a7.hex_04.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TailBoundStatementHolds
import Theorems.hex_d9.hex_0f.Thm_GlobalTheory_CompanionTheory_Ar_Giv_tailEnergyStep
import Theorems.hex_1f.hex_9b.Thm_GlobalTheory_CompanionTheory_Ar_Giv_pullPsh
import Theorems.hex_95.hex_f2.Thm_P2M_ReciprocityTheory_AnForm_M_add___822b92b3e7e3
import Theorems.hex_0b.hex_36.Thm_P2M_ReciprocityTheory_AnForm_P_TailBoundAlt_add___ed3c98929f11
import Theorems.hex_8a.hex_a6.Thm_ReciprocityTheory_AnForm_M_SimpleNormalCrossingSliceCharts_isClosed_divisorComponent
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_ff.hex_38.Thm_ReciprocityTheory_AnForm_M_isPotentialAdd
import Theorems.hex_05.hex_63.Thm_ReciprocityTheory_AnForm_M_isPotentialPullback
import Theorems.hex_e5.hex_2a.Thm_ReciprocityTheory_AnForm_M_isPotential_ofFun
import Theorems.hex_02.hex_61.Thm_ReciprocityTheory_AnForm_M_mIntSymm
import Theorems.hex_1c.hex_32.Thm_ReciprocityTheory_AnForm_M_massIndep
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_63.hex_90.Thm_ReciprocityTheory_AnForm_M_sncInducedAtlas
import Theorems.hex_35.hex_3d.Thm_ReciprocityTheory_AnForm_P_TailBoundAlt_exists_psh_chern_bound
import Theorems.hex_f3.hex_9d.Thm_ReciprocityTheory_AnForm_P_TailBoundAlt_isPsh_of_isPosPot
import Theorems.hex_17.hex_c2.Thm_ReciprocityTheory_AnForm_P_TailBoundAlt_mInt_congr_phi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open MeasureTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.M.FinHolAtlas
open ReciprocityTheory.AnForm.P.TailBoundAlt
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Giv
theorem _root_.solution {e : ℕ} {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (A : FinHolAtlas (e + 1) X) (Θ : Fin (e + 1) → LocPot X) (L : LocPot X) (s : X → X → ℂ) {n : ℕ}
    (m : Fin n → ℕ) (W : Fin n → Set X) (hΘ : ∀ i, IsPotential A (Θ i))
    (hΘp : ∀ i, IsPosPot A (Θ i)) (hL : IsPotential A L) (hs : IsSection A L s)
    (hsnc : IsSNC A L s m W) :
    ∃ K : ℝ, ∀ (M : ℝ) (v : Fin (e + 1) → X → ℝ), 0 ≤ M → (∀ i, A.Smooth (v i)) →
      (∀ i, IsPsh A (Θ i + LocPot.ofFun (v i))) → (∀ i y, -M - 1 ≤ v i y ∧ v i y ≤ 0) →
        mInt A Θ (logNormSec L s) - (M + 1) * K ≤
          mInt A (fun i => Θ i + LocPot.ofFun (v i)) (logNormSec L s) := by
  classical
  have hB0 := fun k => sncInducedAtlas A L s m W hL hs hsnc k
  choose B hB using hB0
  have hC0 := fun j => exists_psh_chern_bound A (Θ j) L (hΘ j) (hΘp j) hL
  choose C hC hCL hCL' using hC0
  let K : Fin (e + 1) → ℝ := fun j => ∑ k, (m k : ℝ) * mInt (B k)
      (fun i => (Θ (Equiv.swap 0 j i.succ)).pullback Subtype.val continuous_subtype_val) (fun _ => 1) +
      C j * mInt A Θ (fun _ => 1)
  let Kn : ℕ → ℝ := fun t => if h : t < e + 1 then K ⟨t, h⟩ else 0
  refine ⟨∑ t ∈ Finset.range (e + 1), Kn t, fun M v hM hv hvp hvb => ?_⟩
  let G : ℕ → Fin (e + 1) → LocPot X := fun t i =>
    if (i : ℕ) < t then Θ i + LocPot.ofFun (v i) else Θ i
  let w : ℕ → Fin (e + 1) → X → ℝ := fun t i => if (i : ℕ) < t then v i else fun _ => 0
  have hGφ : ∀ t i, (G t i).φ = (Θ i + LocPot.ofFun (w t i)).φ := by
    intro t i
    simp only [G, w]
    split_ifs
    · rfl
    · funext x y
      simp [TailBoundAlt.add_φ, LocPot.ofFun]
  have hw : ∀ t i, A.Smooth (w t i) := by
    intro t i
    simp only [w]
    split_ifs
    · exact hv i
    · intro j
      exact contDiffOn_const
  have hGpot : ∀ t i, IsPotential A (G t i) := by
    intro t i
    simp only [G]
    split_ifs
    · exact isPotentialAdd A _ _ (hΘ i) (isPotential_ofFun A _ (hv i))
    · exact hΘ i
  have hGpsh : ∀ t i, IsPsh A (G t i) := by
    intro t i
    simp only [G]
    split_ifs
    · exact hvp i
    · exact isPsh_of_isPosPot A _ (hΘp i)
  have hmass : ∀ t, mInt A (G t) (fun _ => 1) = mInt A Θ (fun _ => 1) := by
    intro t
    rw [mInt_congr_phi A (G t) (fun i => Θ i + LocPot.ofFun (w t i)) (hGφ t),
      massIndep A Θ (w t) hΘ (hw t)]
  have hstep : ∀ t (ht : t < e + 1), mInt A (G t) (logNormSec L s) - (M + 1) * Kn t ≤
      mInt A (G (t + 1)) (logNormSec L s) := by
    intro t ht
    obtain ⟨j, hj⟩ : ∃ j : Fin (e + 1), (j : ℕ) = t := ⟨⟨t, ht⟩, rfl⟩
    let Φ : Fin e → LocPot X := fun i => G t (Equiv.swap 0 j i.succ)
    have hne : ∀ i : Fin e, ((Equiv.swap 0 j i.succ : Fin (e + 1)) : ℕ) ≠ t := by
      intro i h
      have h1 : Equiv.swap 0 j i.succ = j := Fin.ext (h.trans hj.symm)
      rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_right] at h1
      exact Fin.succ_ne_zero i h1
    have hG1 : G (t + 1) ∘ Equiv.swap 0 j = Fin.cons (Θ j + LocPot.ofFun (v j)) Φ := by
      funext i
      induction i using Fin.cases with
      | zero =>
        simp only [Function.comp, Equiv.swap_apply_left, Fin.cons_zero, G]
        rw [if_pos (by omega)]
      | succ i =>
        simp only [Function.comp, Fin.cons_succ, Φ, G]
        have := hne i
        split_ifs <;> first | rfl | omega
    have hG0 : G t ∘ Equiv.swap 0 j = Fin.cons (Θ j) Φ := by
      funext i
      induction i using Fin.cases with
      | zero =>
        simp only [Function.comp, Equiv.swap_apply_left, Fin.cons_zero, G]
        rw [if_neg (by omega)]
      | succ i => simp only [Function.comp, Fin.cons_succ, Φ]
    have e0 : ∀ g, mInt A (G t) g = mInt A (Fin.cons (Θ j) Φ) g := fun g => by
      rw [← hG0, mIntSymm]
    have e1 : mInt A (G (t + 1)) (logNormSec L s) =
        mInt A (Fin.cons (Θ j + LocPot.ofFun (v j)) Φ) (logNormSec L s) := by
      rw [← hG1, mIntSymm]
    have e3 : ∀ k, mInt (B k) (fun i => (Φ i).pullback Subtype.val continuous_subtype_val)
        (fun _ => 1) = mInt (B k) (fun i => (Θ (Equiv.swap 0 j i.succ)).pullback Subtype.val
          continuous_subtype_val) (fun _ => 1) := by
      intro k
      haveI : CompactSpace (W k) :=
        isCompact_iff_compactSpace.mp (SimpleNormalCrossingSliceCharts.isClosed_divisorComponent A L s m W hsnc k).isCompact
      rw [mInt_congr_phi (B k) _ (fun i => (Θ (Equiv.swap 0 j i.succ)).pullback Subtype.val
        continuous_subtype_val + LocPot.ofFun (w t (Equiv.swap 0 j i.succ) ∘ Subtype.val)) ?_]
      · exact massIndep (B k) _ _
          (fun i => isPotentialPullback A (B k) Subtype.val (hB k) _ (hΘ _))
          (fun i => (pullPsh A (B k) Subtype.val (hB k) L Set.univ _ isOpen_univ hL).1 (hw t _))
      · intro i
        funext x y
        show (G t (Equiv.swap 0 j i.succ)).φ x.1 y.1 = _
        rw [hGφ]
        rfl
    have e4 : mInt A (Fin.cons (Θ j) Φ) (fun _ => 1) = mInt A Θ (fun _ => 1) := by
      rw [← e0, hmass]
    have hKn : Kn t = K j := by
      simp only [Kn, dif_pos ht]
      congr 1
      exact Fin.ext hj.symm
    have hP := tailEnergyStep A L s m W B hB hL hs hsnc (Θ j) (hΘ j) (isPsh_of_isPosPot A _ (hΘp j))
      (C j) (hC j) (hCL j) Φ (fun i => hGpot t _) (fun i => hGpsh t _) (v j) (hv j) M (hvb j)
    rw [Finset.sum_congr rfl (fun k _ => by rw [e3 k]), e4] at hP
    rw [e0, e1, hKn]
    exact hP
  have hall : ∀ t, t ≤ e + 1 → mInt A Θ (logNormSec L s) -
      (M + 1) * ∑ u ∈ Finset.range t, Kn u ≤ mInt A (G t) (logNormSec L s) := by
    intro t
    induction t with
    | zero =>
      intro _
      have h0 : G 0 = Θ := by
        funext i
        simp [G]
      simp [h0]
    | succ t ih =>
      intro ht
      have h1 := hstep t (by omega)
      have h2 := ih (by omega)
      rw [Finset.sum_range_succ]
      linarith
  have hGe : G (e + 1) = fun i => Θ i + LocPot.ofFun (v i) := by
    funext i
    simp [G, i.isLt]
  have := hall (e + 1) le_rfl
  rwa [hGe] at this
end GlobalTheory.CompanionTheory.Ar.Giv
