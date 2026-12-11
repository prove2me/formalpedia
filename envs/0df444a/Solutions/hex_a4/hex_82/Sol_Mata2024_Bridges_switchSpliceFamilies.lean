-- Prove2me | solution 1 for Mata2024.Bridges.switchSpliceFamilies
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:59:00.129463+00:00
-- url     : https://prove2.me/submissions/ca99dae3-b408-43ac-9c9e-d88d63455cf6

import Theorems.hex_f3.hex_ac.Thm_Mata2024_Bridges_switchSpliceAdapted
import Theorems.hex_14.hex_48.Thm_Mata2024_Bridges_policySpliceGeometry
import Theorems.hex_4b.hex_e4.Thm_Mata2024_Bridges_switchFirstLegObservation
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem solution {Ω E U : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    [MeasurableSpace U] (S : SwitchingModel E Ω) (hS : IsMAP S)
    (i : E) (x : ℝ) (V : E→ℝ≥0×U→ℝ×E) (hmV : ∀ j, Measurable (V j)) (Ξ : Ω→U) (hmΞ : Measurable Ξ)
    (hShift : ∀ j, ∀ᵐ ω ∂S.Pmap i, S.state 1 ω = j → ∀ t,
      V j (t,Ξ ω) = (S.X (S.hold 0 ω+t) ω-S.X (S.hold 0 ω) ω,S.H (S.hold 0 ω+t) ω))
    (L R : ℝ≥0×(ℝ≥0→ℝ)→ℝ) (O P : ℝ≥0→Ω→ℝ)
    (hmO : Adapted (S.Fmap i) O) (hmP : Adapted (S.Fmap i) P)
    (hOP : ∀ᵐ ω ∂S.Pmap i, ∀ t < S.hold 0 ω,
      O t ω = L (t,S.driver (0,i) ω) ∧ P t ω = R (t,S.driver (0,i) ω))
    (hFirst : ∀ᵐ ω ∂S.Pmap i,
      let L' (t : ℝ≥0) := L (t,S.driver (0,i) ω)
      let R' (t : ℝ≥0) := R (t,S.driver (0,i) ω)
      Monotone L' ∧ Monotone R' ∧ 0 ≤ L' 0 ∧ 0 ≤ R' 0 ∧
        (∀ t, ContinuousWithinAt L' (Ici t) t) ∧ (∀ t, ContinuousWithinAt R' (Ici t) t) ∧
        ∀ t, 0 ≤ x+S.driver (0,i) ω t-L' t+R' t)
    (G H : E→ℕ→(t : ℝ≥0)→(Iic t→ℝ×E)→ℝ)
    (hmG : ∀ j n t, Measurable (G j n t)) (hmH : ∀ j n t, Measurable (H j n t))
    (A B : E→ℕ→ℝ≥0×U→ℝ)
    (K : E→ℝ→ℕ) (hmK : ∀ j, Measurable (K j))
    (z : E→ℕ→ℝ) (hmZ : ∀ j, Measurable (z j))
    (hZ : ∀ j w, w ≤ z j (K j w))
    (hTail : ∀ᵐ ω ∂S.Pmap i, ∀ n : ℕ,
      let j := S.state 1 ω
      let f (t : ℝ≥0) := A j n (t,Ξ ω)
      let g (t : ℝ≥0) := B j n (t,Ξ ω)
      Monotone f ∧ Monotone g ∧ 0 ≤ f 0 ∧ 0 ≤ g 0 ∧
        (∀ t, ContinuousWithinAt f (Ici t) t) ∧ (∀ t, ContinuousWithinAt g (Ici t) t) ∧
        ∀ t, 0 ≤ z j n+(V j (t,Ξ ω)).1-f t+g t) :
    let d (n k : ℕ) := (k:ℝ≥0)/(2:ℝ≥0)^n
    let C₀ (n : ℕ) (t : ℝ≥0) := Nat.ceil ((t:ℝ)*(2:ℝ)^n)+1
    let l (ω : Ω) := leftLim (fun a : ℝ => L (a.toNNReal,S.driver (0,i) ω)) (S.hold 0 ω:ℝ)
    let r (ω : Ω) := leftLim (fun a : ℝ => R (a.toNNReal,S.driver (0,i) ω)) (S.hold 0 ω:ℝ)
    let y (ω : Ω) := x+S.X (S.hold 0 ω) ω-l ω+r ω
    (∀ j n t u, A j n (t,u) = limUnder atTop (fun m => G j n (d m (C₀ m t)) (fun s => V j (s.val,u)))) →
    (∀ j n t u, B j n (t,u) = limUnder atTop (fun m => H j n (d m (C₀ m t)) (fun s => V j (s.val,u)))) →
    Adapted (S.Fmap i) (fun t ω => if S.hold 0 ω ≤ t then (l ω,r ω,y ω,S.state 1 ω) else (0,0,0,i)) →
    ∃ π : Policy Ω, IsPolicy (P:=S.Pmap i) (F:=S.Fmap i) π ∧
      (∀ᵐ ω ∂S.Pmap i, ∀ t, 0 ≤ switchReserve S x π t ω) ∧
      (∀ᵐ ω ∂S.Pmap i, ∀ t < S.hold 0 ω,
        π.L t ω = L (t,S.driver (0,i) ω) ∧ π.R t ω = R (t,S.driver (0,i) ω)) ∧
      ∀ᵐ ω ∂S.Pmap i, ∀ t,
        let j := S.state 1 ω
        let n := K j (y ω)
        A j n (t,Ξ ω) = π.L (S.hold 0 ω+t) ω-leftLim (fun a : ℝ => π.L a.toNNReal ω) (S.hold 0 ω:ℝ) ∧
        B j n (t,Ξ ω)+ (z j n-y ω) =
          π.R (S.hold 0 ω+t) ω-leftLim (fun a : ℝ => π.R a.toNNReal ω) (S.hold 0 ω:ℝ) := by
  dsimp only
  intro hA hB hHead
  let T := S.hold 0
  let J (ω : Ω) := S.state 1 ω
  let l (ω : Ω) := leftLim (fun a : ℝ => L (a.toNNReal,S.driver (0,i) ω)) (T ω:ℝ)
  let r (ω : Ω) := leftLim (fun a : ℝ => R (a.toNNReal,S.driver (0,i) ω)) (T ω:ℝ)
  let y (ω : Ω) := x+S.X (T ω) ω-l ω+r ω
  let k (ω : Ω) := K (J ω) (y ω)
  let c (j : E) (w : ℝ) := z j (K j w)-w
  let π : Policy Ω := ⟨
    fun t ω => if t<T ω then O t ω else l ω+A (J ω) (k ω) (t-T ω,Ξ ω)+0,
    fun t ω => if t<T ω then P t ω else r ω+B (J ω) (k ω) (t-T ω,Ξ ω)+c (J ω) (y ω)⟩
  have Hℓ (t : ℝ≥0) : Measurable[S.Fmap i t]
      (fun ω => if T ω ≤ t then (l ω,y ω,J ω) else (0,0,i)) := by
    have H := (measurable_fst.prodMk (measurable_snd.comp measurable_snd)).comp (hHead t)
    convert H using 1
    funext ω
    by_cases h : T ω ≤ t <;> simp [T,J,l,r,y,h] at *
  have Hr (t : ℝ≥0) : Measurable[S.Fmap i t]
      (fun ω => if T ω ≤ t then (r ω,y ω,J ω) else (0,0,i)) := by
    have H := measurable_snd.comp (hHead t)
    convert H using 1
    funext ω
    by_cases h : T ω ≤ t <;> simp [T,J,l,r,y,h] at *
  have haL : Adapted (S.Fmap i) π.L :=
    Mata2024.Bridges.switchSpliceAdapted S hS i V hmV Ξ hmΞ hShift O hmO l y Hℓ K hmK
      (fun _ _ => 0) (fun _ => measurable_const) G hmG A hA
  have haR : Adapted (S.Fmap i) π.R :=
    Mata2024.Bridges.switchSpliceAdapted S hS i V hmV Ξ hmΞ hShift P hmP r y Hr K hmK
      c (fun j => ((hmZ j).comp (hmK j)).sub measurable_id) H hmH B hB
  have hAll := ae_all_iff.mpr hShift
  have hPath : ∀ᵐ ω ∂S.Pmap i,
      (Monotone (fun t => π.L t ω) ∧ 0 ≤ π.L 0 ω ∧ ∀ t, ContinuousWithinAt (fun s => π.L s ω) (Ici t) t) ∧
      (Monotone (fun t => π.R t ω) ∧ 0 ≤ π.R 0 ω ∧ ∀ t, ContinuousWithinAt (fun s => π.R s ω) (Ici t) t) ∧
      (∀ t, 0 ≤ switchReserve S x π t ω) ∧
      ∀ t, A (J ω) (k ω) (t,Ξ ω) = π.L (T ω+t) ω-leftLim (fun a : ℝ => π.L a.toNNReal ω) (T ω:ℝ) ∧
        B (J ω) (k ω) (t,Ξ ω)+c (J ω) (y ω) =
          π.R (T ω+t) ω-leftLim (fun a : ℝ => π.R a.toNNReal ω) (T ω:ℝ) := by
    filter_upwards [hAll,hOP,hFirst,hTail,Mata2024.Bridges.switchFirstLegObservation S hS i,
      hS.2.2.2.2.2.2.1 i] with ω hs ho hf ht hF hp
    let a (t : ℝ≥0) := A (J ω) (k ω) (t,Ξ ω)
    let b (t : ℝ≥0) := B (J ω) (k ω) (t,Ξ ω)+c (J ω) (y ω)
    have h := ht (k ω)
    have hc : 0 ≤ c (J ω) (y ω) := sub_nonneg.mpr (hZ _ _)
    have hΨ := Mata2024.Bridges.policySpliceGeometry (T ω) (hp.2.1 0).1 x
      (fun t => S.X t ω) (S.driver (0,i) ω) (fun t => (V (J ω) (t,Ξ ω)).1)
      (fun t => L (t,S.driver (0,i) ω)) (fun t => R (t,S.driver (0,i) ω)) a b
      (fun t hw => congrArg Prod.fst (hF t hw))
      (fun t => by rw [hs (J ω) rfl t]; ring)
      ⟨hf.1,hf.2.2.1,hf.2.2.2.2.1⟩ ⟨hf.2.1,hf.2.2.2.1,hf.2.2.2.2.2.1⟩
      ⟨h.1,h.2.2.1,h.2.2.2.2.1⟩
      ⟨fun _ _ ht => add_le_add (h.2.1 ht) le_rfl,add_nonneg h.2.2.2.1 hc,
        fun t => (h.2.2.2.2.2.1 t).add_const _⟩ hf.2.2.2.2.2.2
      (fun t => by
        have h₀ := h.2.2.2.2.2.2 t
        change 0 ≤ y ω + (V (J ω) (t,Ξ ω)).1 - a t + b t
        exact (by have he : y ω+(V (J ω) (t,Ξ ω)).1-a t+b t =
                      z (J ω) (k ω)+(V (J ω) (t,Ξ ω)).1-a t+B (J ω) (k ω) (t,Ξ ω) := by
                    dsimp only [b,c,k]; ring
                  rw [he]; exact h₀))
    let L' (t : ℝ≥0) := if t<T ω then L (t,S.driver (0,i) ω) else l ω+a (t-T ω)
    let R' (t : ℝ≥0) := if t<T ω then R (t,S.driver (0,i) ω) else r ω+b (t-T ω)
    have el : (fun t => π.L t ω) = L' := by
      funext t
      by_cases h : t<T ω
      · simpa only [π,if_pos h,L',R'] using (ho t h).1
      · simp only [π,if_neg h,a,add_zero,L']
    have er : (fun t => π.R t ω) = R' := by
      funext t
      by_cases h : t<T ω
      · simpa only [π,if_pos h,L',R'] using (ho t h).2
      · simp only [π,if_neg h,b,add_assoc,R']
    have hQ : (Monotone L' ∧ 0 ≤ L' 0 ∧ ∀ t, ContinuousWithinAt L' (Ici t) t) ∧
        (Monotone R' ∧ 0 ≤ R' 0 ∧ ∀ t, ContinuousWithinAt R' (Ici t) t) ∧
        (∀ t, 0 ≤ x+S.X t ω-L' t+R' t) ∧
        (∀ t, L' (T ω+t)-leftLim (fun a : ℝ => L' a.toNNReal) (T ω:ℝ) = a t ∧
          R' (T ω+t)-leftLim (fun a : ℝ => R' a.toNNReal) (T ω:ℝ) = b t) := hΨ
    rw [← el,← er] at hQ
    exact ⟨hQ.1,hQ.2.1,hQ.2.2.1,fun t => ⟨(hQ.2.2.2 t).1.symm,(hQ.2.2.2 t).2.symm⟩⟩
  refine ⟨π,⟨haL,haR,hPath.mono (fun _ ho =>
    ⟨ho.1.1,ho.2.1.1,ho.1.2.1,ho.2.1.2.1,ho.1.2.2,ho.2.1.2.2⟩)⟩,
    hPath.mono (fun _ ho => ho.2.2.1), hOP.mono (fun _ ho t ht => by simpa [π,T,ht] using ho t ht),
    hPath.mono (fun _ ho => ho.2.2.2)⟩
