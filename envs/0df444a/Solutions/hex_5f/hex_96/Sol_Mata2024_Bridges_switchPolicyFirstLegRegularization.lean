-- Prove2me | solution 1 for Mata2024.Bridges.switchPolicyFirstLegRegularization
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T21:01:17.911722+00:00
-- url     : https://prove2.me/submissions/26a95eb9-5035-4fcb-a82a-d97d2c9dc712

import Theorems.hex_3c.hex_f7.Thm_Mata2024_Bridges_switchPolicyFirstLegCountableLaw
import Theorems.hex_26.hex_7f.Thm_Mata2024_Bridges_rightContinuousDenseMonotoneExtension
import Theorems.hex_15.hex_29.Thm_Mata2024_Bridges_strictDyadicApproximants
import Theorems.hex_f8.hex_3c.Thm_Mata2024_Bridges_rawStrictDyadicEvaluation
import Theorems.hex_8a.hex_6c.Thm_Mata2024_Bridges_adaptedTimingLimit
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem solution {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : IsMAP S)
    (i : E) (x : ℝ) (π : Policy Ω) (hp : switchAdmissible S i x π) :
    ∃ L R : ℝ≥0×(ℝ≥0→ℝ)→ℝ, Measurable L ∧ Measurable R ∧
      let X (ω : Ω) (s : ℝ≥0) := (S.single i).X s ω
      let ρ : Policy Ω := ⟨fun t ω => L (t,X ω),fun t ω => R (t,X ω)⟩
      IsPolicy (P:=S.Psingle i) (F:=S.Fsingle i) ρ ∧
      (∀ᵐ ω ∂S.Psingle i, ∀ t, 0 ≤ reserve (S.single i) x ρ t ω) ∧
      (∀ᵐ ω ∂S.Pmap i, ∀ t < S.hold 0 ω,
        π.L t ω = L (t,S.driver (0,i) ω) ∧ π.R t ω = R (t,S.driver (0,i) ω)) := by
  let d (n k : ℕ) := (k:ℝ≥0)/(2:ℝ≥0)^n
  let C (n : ℕ) (t : ℝ≥0) := Nat.ceil ((t:ℝ)*(2:ℝ)^n)+1
  let u (n : ℕ) (t : ℝ≥0) := d n (C n t)
  let e (z : ℕ×ℕ) := d z.1 z.2
  obtain ⟨L,R,hmL,hmR,hLa,hRa,hMatch,hLaw⟩ :=
    Mata2024.Bridges.switchPolicyFirstLegCountableLaw S hS i x π hp e
  let G (t : ℝ≥0×(ℝ≥0→ℝ)) := limUnder atTop (fun n => L (u n t.1) t.2)
  let H (t : ℝ≥0×(ℝ≥0→ℝ)) := limUnder atTop (fun n => R (u n t.1) t.2)
  let X (ω : Ω) (s : ℝ≥0) := (S.single i).X s ω
  let ρ : Policy Ω := ⟨fun t ω => G (t,X ω),fun t ω => H (t,X ω)⟩
  letI : (S.Fsingle i).IsRightContinuous := (S.single i).rightContinuous
  have hud (t : ℝ≥0) : (∀ n, t < u n t) ∧ Tendsto (fun n => u n t) atTop (𝓝 t) :=
    (Mata2024.Bridges.strictDyadicApproximants).2 t
  have hg : Measurable G := Mata2024.Bridges.rawStrictDyadicEvaluation L hmL
  have hh : Measurable H := Mata2024.Bridges.rawStrictDyadicEvaluation R hmR
  have hL₁ : Adapted (S.Fsingle i) ρ.L :=
    Mata2024.Bridges.adaptedTimingLimit (S.Fsingle i) (fun t ω => L t (X ω)) hLa u (fun t => (hud t).2)
  have hR₁ : Adapted (S.Fsingle i) ρ.R :=
    Mata2024.Bridges.adaptedTimingLimit (S.Fsingle i) (fun t ω => R t (X ω)) hRa u (fun t => (hud t).2)
  let D : Set ℝ≥0 := range e
  have hD (s t : ℝ≥0) (hst : s < t) : ∃ v ∈ D,s < v ∧ v < t := by
    obtain ⟨n,hn⟩ := ((hud s).2.eventually_lt_const hst).exists
    exact ⟨u n s,⟨(n,C n s),rfl⟩,(hud s).1 n,hn⟩
  have hGood : ∀ᵐ ω ∂S.Psingle i,
      (Monotone (fun t => ρ.L t ω) ∧ Monotone (fun t => ρ.R t ω) ∧
        0 ≤ ρ.L 0 ω ∧ 0 ≤ ρ.R 0 ω ∧
        (∀ t, ContinuousWithinAt (fun s => ρ.L s ω) (Ici t) t) ∧
        ∀ t, ContinuousWithinAt (fun s => ρ.R s ω) (Ici t) t) ∧
      ∀ t, 0 ≤ reserve (S.single i) x ρ t ω := by
    filter_upwards [hLaw,(S.single i).levy.cadlag_ae] with ω ho hC
    have hl : MonotoneOn (fun t => L t (X ω)) D := by
      rintro s ⟨k,rfl⟩ t ⟨j,rfl⟩ h
      exact (ho.1 k j h).1
    have hr : MonotoneOn (fun t => R t (X ω)) D := by
      rintro s ⟨k,rfl⟩ t ⟨j,rfl⟩ h
      exact (ho.1 k j h).2
    have hL0 (s : ℝ≥0) (hs : s ∈ D) : 0 ≤ L s (X ω) := by
      obtain ⟨k,rfl⟩ := hs
      exact (ho.2 k).1
    have hR0 (s : ℝ≥0) (hs : s ∈ D) : 0 ≤ R s (X ω) := by
      obtain ⟨k,rfl⟩ := hs
      exact (ho.2 k).2.1
    have HL := Mata2024.Bridges.rightContinuousDenseMonotoneExtension D (fun t => L t (X ω)) hD hl hL0
    have HR := Mata2024.Bridges.rightContinuousDenseMonotoneExtension D (fun t => R t (X ω)) hD hr hR0
    have hIn (t : ℝ≥0) (n : ℕ) : u n t ∈ D ∧ t < u n t :=
      ⟨⟨(n,C n t),rfl⟩,(hud t).1 n⟩
    have hLG (t : ℝ≥0) : ρ.L t ω = sInf ((fun s => L s (X ω)) '' (D ∩ Ioi t)) :=
      (HL.2.2.2 t (fun n => u n t) (hIn t) (hud t).2).limUnder_eq
    have hRG (t : ℝ≥0) : ρ.R t ω = sInf ((fun s => R s (X ω)) '' (D ∩ Ioi t)) :=
      (HR.2.2.2 t (fun n => u n t) (hIn t) (hud t).2).limUnder_eq
    refine ⟨⟨?_,?_,by rw [hLG]; exact HL.2.1,by rw [hRG]; exact HR.2.1,?_,?_⟩,?_⟩
    · simp_rw [hLG]; exact HL.1
    · simp_rw [hRG]; exact HR.1
    · simp_rw [hLG]; exact HL.2.2.1
    · simp_rw [hRG]; exact HR.2.2.1
    intro t
    have hXlim : Tendsto (fun n => X ω (u n t)) atTop (𝓝 (X ω t)) :=
      ((hC t).1).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨(hud t).2,
        Eventually.of_forall (fun n => ((hud t).1 n).le)⟩)
    have hLlim := HL.2.2.2 t (fun n => u n t) (hIn t) (hud t).2
    have hRlim := HR.2.2.2 t (fun n => u n t) (hIn t) (hud t).2
    change Tendsto (fun n => L (u n t) (X ω)) atTop
      (𝓝 (sInf ((fun s => L s (X ω)) '' (D ∩ Ioi t)))) at hLlim
    change Tendsto (fun n => R (u n t) (X ω)) atTop
      (𝓝 (sInf ((fun s => R s (X ω)) '' (D ∩ Ioi t)))) at hRlim
    rw [← hLG t] at hLlim
    rw [← hRG t] at hRlim
    exact le_of_tendsto_of_tendsto tendsto_const_nhds
      (((tendsto_const_nhds.add hXlim).sub hLlim).add hRlim)
      (Eventually.of_forall (fun n => (ho.2 (n,C n t)).2.2))
  refine ⟨G,H,hg,hh,⟨hL₁,hR₁,hGood.mono (fun _ hw => hw.1)⟩,hGood.mono (fun _ hw => hw.2),?_⟩
  filter_upwards [hMatch,hp.1.2.2] with ω hM hP
  intro t ht
  have hup : Tendsto (fun n => u n t) atTop (𝓝[Ici t] t) :=
    tendsto_nhdsWithin_iff.mpr ⟨(hud t).2,Eventually.of_forall (fun n => ((hud t).1 n).le)⟩
  have hl := ((hP.2.2.2.2.1 t).tendsto.comp hup).congr' (((hud t).2.eventually_lt_const ht).mono
    (fun n hn => (hM (n,C n t) hn).1))
  have hr := ((hP.2.2.2.2.2 t).tendsto.comp hup).congr' (((hud t).2.eventually_lt_const ht).mono
    (fun n hn => (hM (n,C n t) hn).2))
  exact ⟨hl.limUnder_eq.symm,hr.limUnder_eq.symm⟩
