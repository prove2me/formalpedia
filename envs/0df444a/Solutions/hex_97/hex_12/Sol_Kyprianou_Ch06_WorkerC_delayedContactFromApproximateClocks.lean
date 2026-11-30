-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.delayedContactFromApproximateClocks
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T17:11:24.451483+00:00
-- url     : https://prove2.me/submissions/29db1823-cefb-4426-a524-10893c92d8f2

import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Mathlib.Analysis.SpecificLimits.Basic
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

/-- A finite increasing limit of shrinking drawdown entrance clocks
is an actual contact, if the stopped path values converge. -/
theorem solution {Omega : Type} (X : NNReal → Omega → Real) (w : Omega)
    (a : NNReal) (T : Nat → WithTop NNReal)
    (hT : ∀ n, T n = sInf ((fun t : NNReal => (t : WithTop NNReal)) ''
      {t | a ≤ t ∧ -(1 / ((n : Real)+1)) < X t w-runningMaximum X t w}))
    (hBound : ∀ t : NNReal, BddAbove ((fun u => X u w) '' Icc 0 t))
    (hValue : ∀ n, T n ≠ ⊤ → -(1 / ((n : Real)+1)) ≤
      X ((T n).untopD 0) w-runningMaximum X ((T n).untopD 0) w)
    (hLim : (⨆ n, T n) ≠ ⊤ → Tendsto (fun n => X ((T n).untopD 0) w)
      atTop (𝓝 (X ((⨆ n,T n).untopD 0) w))) :
    let S := ⨆ n,T n
    S = sInf ((fun t : NNReal => (t : WithTop NNReal)) ''
      {t | a ≤ t ∧ X t w = runningMaximum X t w}) ∧
      (S ≠ ⊤ → a ≤ S.untopD 0 ∧ X (S.untopD 0) w = runningMaximum X (S.untopD 0) w) := by
  classical
  dsimp only
  let S := ⨆ n,T n
  let C := sInf ((fun t : NNReal => (t : WithTop NNReal)) ''
    {t | a ≤ t ∧ X t w = runningMaximum X t w})
  have hm : Monotone T := by
    intro n m hnm
    rw [hT n,hT m]
    apply le_sInf
    rintro _ ⟨t,⟨ht,hx⟩,rfl⟩
    refine sInf_le ⟨t,⟨ht,?_⟩,rfl⟩
    have h := one_div_le_one_div_of_le (show 0 < (n : Real)+1 by positivity)
      (show (n : Real)+1 ≤ (m : Real)+1 by exact_mod_cast Nat.succ_le_succ hnm)
    linarith
  have hSC : S ≤ C := by
    apply iSup_le
    intro n
    rw [hT]
    apply le_sInf
    rintro _ ⟨t,⟨ht,hx⟩,rfl⟩
    refine sInf_le ⟨t,⟨ht,?_⟩,rfl⟩
    rw [hx,sub_self]
    exact neg_lt_zero.mpr (by positivity)
  by_cases hs : S = ⊤
  · have hc : C = ⊤ := top_unique (hs ▸ hSC)
    exact ⟨hs.trans hc.symm,fun h => (h hs).elim⟩
  have hfin (n : Nat) : T n ≠ ⊤ :=
    ne_top_of_le_ne_top hs (le_iSup T n)
  have hcoe (u : WithTop NNReal) (hu : u ≠ ⊤) :
      ((u.untopD 0 : NNReal) : WithTop NNReal) = u := by
    cases u using WithTop.recTopCoe with
    | top => exact (hu rfl).elim
    | coe u => rfl
  let v := S.untopD 0
  have hv : (v : WithTop NNReal) = S := hcoe S hs
  have ha : a ≤ v := by
    apply WithTop.coe_le_coe.mp
    rw [hv]
    apply le_trans _ (le_iSup T 0)
    rw [hT]
    apply le_sInf
    rintro _ ⟨t,ht,rfl⟩
    exact WithTop.coe_le_coe.mpr ht.1
  have hXmax : X v w = runningMaximum X v w := by
    apply le_antisymm (le_csSup (hBound v) ⟨v,⟨zero_le,le_rfl⟩,rfl⟩)
    change sSup ((fun u => X u w) '' Icc 0 v) ≤ X v w
    apply csSup_le (show ((fun u => X u w) '' Icc 0 v).Nonempty from
      ⟨X v w,v,⟨zero_le,le_rfl⟩,rfl⟩)
    rintro _ ⟨u,hu,rfl⟩
    rcases lt_or_eq_of_le hu.2 with huv | rfl
    · have huS : (u : WithTop NNReal) < S := by rw [← hv]; exact_mod_cast huv
      obtain ⟨n,hn⟩ := lt_iSup_iff.mp huS
      have hE : ∀ᶠ m : Nat in atTop,
          X u w ≤ X ((T m).untopD 0) w+1/((m : Real)+1) := by
        filter_upwards [eventually_ge_atTop n] with m hnm
        have hum : u ≤ (T m).untopD 0 := by
          apply WithTop.coe_le_coe.mp
          rw [hcoe _ (hfin m)]
          exact hn.le.trans (hm hnm)
        have hsup := le_csSup (hBound ((T m).untopD 0))
          (show X u w ∈ (fun r => X r w) '' Icc 0 ((T m).untopD 0) from
            ⟨u,⟨zero_le,hum⟩,rfl⟩)
        have hx := hValue m (hfin m)
        change X u w ≤ runningMaximum X ((T m).untopD 0) w at hsup
        linarith
      have hlim := (hLim hs).add
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := Real))
      simp only [add_zero] at hlim
      exact ge_of_tendsto hlim hE
    · exact le_rfl
  refine ⟨le_antisymm hSC ?_,fun _ => ⟨ha,hXmax⟩⟩
  change C ≤ S
  rw [← hv]
  exact sInf_le ⟨v,⟨ha,hXmax⟩,rfl⟩
