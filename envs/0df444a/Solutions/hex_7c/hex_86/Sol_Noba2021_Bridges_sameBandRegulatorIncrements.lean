-- Prove2me | solution 1 for Noba2021.Bridges.sameBandRegulatorIncrements
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T14:28:31.523193+00:00
-- url     : https://prove2.me/submissions/be2e9251-a3f7-481b-a69d-e217a21d5dee

import Theorems.hex_eb.hex_e3.Thm_Noba2021_Bridges_firstCoalescenceOn
import Theorems.hex_fc.hex_1e.Thm_Noba2021_Bridges_stieltjesNullContact
import Theorems.hex_f0.hex_83.Thm_Noba2021_Bridges_equalReserveRestart
import Mathlib
open MeasureTheory Set Filter Function
open scoped Topology
set_option autoImplicit false

theorem solution (Y Z : ℝ → ℝ) (a e : ℝ) (ha : 0 < a)
    (hY : ∀ t, ContinuousWithinAt Y (Ici t) t)
    (hYl : ∀ t, ∃ l, Tendsto Y (𝓝[<] t) (𝓝 l))
    (hZ : ∀ t ≥ 0, Z t = Y t+e)
    (L₁ R₁ L₂ R₂ : StieltjesFunction ℝ)
    (h1 : ∀ t, Y t-L₁ t+R₁ t ∈ Icc 0 a)
    (h2 : ∀ t, Z t-L₂ t+R₂ t ∈ Icc 0 a)
    (hU₁ : L₁.measure {t | Y t-L₁ t+R₁ t < a} = 0)
    (hU₂ : L₂.measure {t | Z t-L₂ t+R₂ t < a} = 0)
    (hD₁ : R₁.measure {t | 0 < Y t-L₁ t+R₁ t} = 0)
    (hD₂ : R₂.measure {t | 0 < Z t-L₂ t+R₂ t} = 0)
    (ho : ∀ u ≥ 0, Y u-L₁ u+R₁ u ≤ Z u-L₂ u+R₂ u)
    (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
    L₁ t-L₁ s ≤ L₂ t-L₂ s ∧ R₂ t-R₂ s ≤ R₁ t-R₁ s := by
  let d (u : ℝ) := e-L₂ u+L₁ u+R₂ u-R₁ u
  have he (u : ℝ) (hu : 0 ≤ u) : d u = Z u-L₂ u+R₂ u-(Y u-L₁ u+R₁ u) := by
    dsimp [d]
    rw [hZ u hu]
    ring
  have hnn (u : ℝ) (hu : 0 ≤ u) : 0 ≤ d u := by rw [he u hu]; exact sub_nonneg.mpr (ho u hu)
  have hc (u : ℝ) : ContinuousWithinAt d (Ici u) u :=
    ((((continuousWithinAt_const.sub (L₂.right_continuous u)).add (L₁.right_continuous u)).add
      (R₂.right_continuous u)).sub (R₁.right_continuous u))
  have hne (u : ℝ) (hu : 0 ≤ u) (hp : 0 < d u) :
      Y u-L₁ u+R₁ u < a ∧ 0 < Z u-L₂ u+R₂ u := by
    rw [he u hu] at hp
    exact ⟨by linarith [(h2 u).2],by linarith [(h1 u).1]⟩
  have hLu := Noba2021.Bridges.stieltjesNullContact L₁ _ hU₁
  have hRu := Noba2021.Bridges.stieltjesNullContact R₂ _ hD₂
  rcases Noba2021.Bridges.firstCoalescenceOn d s t hst
    (fun u hu => hnn u (hs.trans hu.1)) hc with h | ⟨r,hst',hr,hp⟩
  · have hl := hLu.1 s t hst (fun u hu => (hne u (hs.trans hu.1.le) (h u ⟨hu.1.le,hu.2⟩)).1)
    have hrr := hRu.1 s t hst (fun u hu => (hne u (hs.trans hu.1.le) (h u ⟨hu.1.le,hu.2⟩)).2)
    exact ⟨by rw [hl,sub_self]; exact sub_nonneg.mpr (L₂.mono hst),
      by rw [hrr,sub_self]; exact sub_nonneg.mpr (R₁.mono hst)⟩
  · have hr0 := hs.trans hst'.1
    have hz : Y r-L₁ r+R₁ r = Z r-L₂ r+R₂ r := by
      rw [he r hr0] at hr; linarith
    have heq := Noba2021.Bridges.equalReserveRestart Y Z a e r ha hr0 hY hYl hZ
      L₁ R₁ L₂ R₂ h1 h2 hU₁ hU₂ hD₁ hD₂ hz t hst'.2
    have hb : L₁ r-L₁ s ≤ L₂ r-L₂ s ∧ R₂ r-R₂ s ≤ R₁ r-R₁ s := by
      rcases lt_or_eq_of_le hst'.1 with hh | hh
      · have hnL := hLu.2.1 s r hh (fun u hu => (hne u (hs.trans hu.1.le) (hp u ⟨hu.1.le,hu.2⟩)).1)
        have hnR := hRu.2.1 s r hh (fun u hu => (hne u (hs.trans hu.1.le) (hp u ⟨hu.1.le,hu.2⟩)).2)
        have hpre : 0 ≤ e-leftLim L₂ r+leftLim L₁ r+leftLim R₂ r-leftLim R₁ r := by
          have ht : Tendsto d (𝓝[<] r) (𝓝 (e-leftLim L₂ r+leftLim L₁ r+leftLim R₂ r-leftLim R₁ r)) :=
            ((((tendsto_const_nhds.sub (L₂.mono.tendsto_leftLim r)).add
              (L₁.mono.tendsto_leftLim r)).add (R₂.mono.tendsto_leftLim r)).sub
              (R₁.mono.tendsto_leftLim r))
          refine isClosed_Ici.mem_of_tendsto ht ?_
          have hPos : ∀ᶠ u in 𝓝[<] r, 0 < u :=
            mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (hs.trans_lt hh))
          exact hPos.mono (fun u hu => hnn u hu.le)
        have hL₂pre : L₂ s ≤ leftLim L₂ r := L₂.mono.le_leftLim hh
        have hR₁pre : R₁ s ≤ leftLim R₁ r := R₁.mono.le_leftLim hh
        have hL₂post : leftLim L₂ r ≤ L₂ r := L₂.mono.leftLim_le le_rfl
        have hR₁post : leftLim R₁ r ≤ R₁ r := R₁.mono.leftLim_le le_rfl
        change e-L₂ r+L₁ r+R₂ r-R₁ r = 0 at hr
        constructor
        · rcases lt_or_eq_of_le (h1 r).2 with hLT | hEq
          · have hLL := hLu.2.2 r hLT
            linarith
          · have hD₁' : 0 < Y r-L₁ r+R₁ r := hEq ▸ ha
            have hD₂' : 0 < Z r-L₂ r+R₂ r := hz ▸ hD₁'
            have hR₁' := (Noba2021.Bridges.stieltjesNullContact R₁ _ hD₁).2.2 r hD₁'
            have hR₂' := hRu.2.2 r hD₂'
            linarith
        · rcases lt_or_eq_of_le (h2 r).1 with hLT | hEq
          · have hRR := hRu.2.2 r hLT
            linarith
          · have hU₂' : Z r-L₂ r+R₂ r < a := hEq.symm ▸ ha
            have hU₁' : Y r-L₁ r+R₁ r < a := hz.symm ▸ hU₂'
            have hL₂' := (Noba2021.Bridges.stieltjesNullContact L₂ _ hU₂).2.2 r hU₂'
            have hL₁' := hLu.2.2 r hU₁'
            linarith
      · subst r
        simp
    exact ⟨by linarith [hb.1,heq.1],by linarith [hb.2,heq.2]⟩
