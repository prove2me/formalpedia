-- Prove2me | solution 1 for Mata2024.Bridges.switchNegativeReservePolicyBound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T21:41:01.095645+00:00
-- url     : https://prove2.me/submissions/4fe99b6d-48a9-450f-9936-5ec501998a6a

import Theorems.hex_ab.hex_3b.Thm_Mata2024_Bridges_switchEpochBracket
import Theorems.hex_80.hex_b9.Thm_Mata2024_Bridges_switchInitialCashShift
import Theorems.hex_00.hex_06.Thm_Mata2024_Bridges_switchOptimalValueFinite
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : SwitchStanding S) (β : ℝ) (hβ : 1 < β)
    (i : E) (x : ℝ) (π : Policy Ω) (hπ : switchAdmissible S i x π) :
    switchNPV S i π.L < ⊤ ∧ switchValue S β i π ≤ (affineExtend β (V S β) x i : EReal) := by
  letI : IsProbabilityMeasure (S.Pmap i) := (hS.1.2.2.1 i).2.1
  obtain ⟨_,hFin⟩ := Mata2024.Bridges.switchOptimalValueFinite S hS β hβ i
  have H (z : ℝ) (hz : 0 ≤ z) (p : Policy Ω) (hp : switchAdmissible S i z p) :
      switchValue S β i p ≤ (V S β z i:EReal) := by
    rw [← (hFin z hz).1]
    exact le_iSup (fun ρ : {π : Policy Ω // switchAdmissible S i z π} => switchValue S β i ρ.1) ⟨p,hp⟩
  by_cases hx : x ≤ 0
  · let δ := -x
    have hδ : 0 ≤ δ := neg_nonneg.mpr hx
    let ρ : Policy Ω := ⟨π.L,fun t ω => π.R t ω-δ⟩
    have hR0 : ∀ᵐ ω ∂S.Pmap i, δ ≤ π.R 0 ω := by
      filter_upwards [hπ.1.2.2,hπ.2.1,Mata2024.Bridges.switchEpochBracket S hS.1 i] with ω ho hU hE
      have hh := hU 0
      unfold switchReserve at hh
      rw [hE.2.2.2.1] at hh
      dsimp [δ]
      linarith [ho.2.2.1]
    have hR : ∀ᵐ ω ∂S.Pmap i, Monotone (fun t => ρ.R t ω) ∧ 0 ≤ ρ.R 0 ω ∧
        ∀ t, ContinuousWithinAt (fun s => ρ.R s ω) (Ici t) t := by
      filter_upwards [hR0,hπ.1.2.2] with ω hR ho
      exact ⟨(by change Monotone (fun t => π.R t ω-δ); exact fun a b hab => sub_le_sub_right (ho.2.1 hab) _),sub_nonneg.mpr hR,
        fun t => (ho.2.2.2.2.2 t).sub continuousWithinAt_const⟩
    have hEq : switchNPV S i π.R = switchNPV S i ρ.R+ENNReal.ofReal δ := by
      have H := Mata2024.Bridges.switchInitialCashShift S i ρ.R hR δ hδ
      have e : (fun t ω => ρ.R t ω + δ) = π.R := by
        funext t ω
        change π.R t ω-δ+δ = _
        ring
      rwa [e] at H
    have hFinR : switchNPV S i ρ.R < ⊤ := by
      have h := hπ.2.2
      rw [hEq] at h
      exact (ENNReal.add_lt_top.mp h).1
    have hρ : switchAdmissible S i 0 ρ := by
      refine ⟨⟨hπ.1.1,fun t => (hπ.1.2.1 t).sub measurable_const,?_⟩,?_,hFinR⟩
      · filter_upwards [hR,hπ.1.2.2] with ω hr ho
        exact ⟨ho.1,hr.1,ho.2.2.1,hr.2.1,ho.2.2.2.2.1,hr.2.2⟩
      · filter_upwards [hπ.2.1] with ω ho
        intro t
        have e : switchReserve S 0 ρ t ω = switchReserve S x π t ω := by
          unfold switchReserve ρ δ
          ring
        exact e ▸ ho t
    have hL : switchNPV S i π.L < ⊤ := (hFin 0 le_rfl).2.2 ρ hρ
    refine ⟨hL,?_⟩
    have hu := H 0 le_rfl ρ hρ
    have he (A R : ℝ≥0∞) (ha : A < ⊤) (hr : R < ⊤) :
        (A:EReal)-(β:EReal)*(R:EReal) = ((A.toReal-β*R.toReal:ℝ):EReal) := by
      rw [← EReal.coe_ennreal_toReal ha.ne,← EReal.coe_ennreal_toReal hr.ne,
        ← EReal.coe_mul,← EReal.coe_sub]
    change (switchNPV S i π.L:EReal)-(β:EReal)*(switchNPV S i ρ.R:EReal) ≤ _ at hu
    rw [he _ _ hL hFinR,EReal.coe_le_coe_iff] at hu
    unfold switchValue
    rw [he _ _ hL hπ.2.2,hEq,ENNReal.toReal_add hFinR.ne ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hδ,affineExtend,if_pos hx,EReal.coe_le_coe_iff]
    dsimp [δ]
    linarith
  · have Hx : 0 ≤ x := (lt_of_not_ge hx).le
    exact ⟨(hFin x Hx).2.2 π hπ,by simpa only [affineExtend,if_neg hx] using H x Hx π hπ⟩
