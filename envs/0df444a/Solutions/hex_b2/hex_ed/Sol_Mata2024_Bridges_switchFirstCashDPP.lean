-- Prove2me | solution 1 for Mata2024.Bridges.switchFirstCashDPP
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:57:20.094167+00:00
-- url     : https://prove2.me/submissions/cc2bd270-2d10-4591-89cc-3bf10dfba0c1

import Theorems.hex_25.hex_a9.Thm_Mata2024_Bridges_rawSwitchCashRestart
import Theorems.hex_a4.hex_f8.Thm_Mata2024_Bridges_rawSwitchCashFunctional
import Theorems.hex_af.hex_7f.Thm_Mata2024_Bridges_switchRestartFullProductLaw
import Theorems.hex_df.hex_44.Thm_Mata2024_Bridges_switchFirstHoldMappedLaw
import Theorems.hex_26.hex_91.Thm_Mata2024_Bridges_finiteStateIntegralPartition
import Theorems.hex_e4.hex_01.Thm_Mata2024_Bridges_presentValueHeadTailProduct
import Theorems.hex_02.hex_70.Thm_Mata2024_Bridges_lintegralMappedSections
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3250000

theorem solution {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : IsMAP S)
    (B : E → ℝ≥0×(ℝ×(ℝ≥0→ℝ)) → ℝ) (F : E → ℝ≥0×(ℝ×(ℝ≥0→ℝ)) → ℝ≥0∞)
    (hB : ∀ j, Measurable (B j)) (hF : ∀ j, Measurable (F j))
    (i : E) (x : ℝ) :
    let A := {a : ℕ×E×E // a.2.1 ≠ a.2.2}
    let U := (ℕ→E×ℝ≥0)×(((ℕ×E)→(ℝ≥0→ℝ))×(A→ℝ))
    let state (i : E) (p : U) (n : ℕ) := if n = 0 then i else (p.1 (n-1)).1
    let hold (p : U) (n : ℕ) := (p.1 n).2
    let drv (i : E) (p : U) (n : ℕ) := p.2.1 (n,state i p n)
    let mark (i : E) (p : U) (n : ℕ) :=
      if h : state i p n ≠ state i p (n+1) then p.2.2 ⟨(n,state i p n,state i p (n+1)),h⟩ else 0
    let z (i : E) (x : ℝ) (p : U) : ℕ → ℝ := Nat.rec x (fun n y => B (state i p n) (hold p n,y,drv i p n)+mark i p n)
    let d (i : E) (p : U) (n : ℕ) := ENNReal.ofReal (Real.exp (-(∑ k ∈ Finset.range n,S.q (state i p k)*(hold p k:ℝ))))
    let cash (i : E) (x : ℝ) (p : U) := ∑' n,d i p n * F (state i p n) (hold p n,z i x p n,drv i p n)
    let Ξ (ω : Ω) : U :=
      (fun n => (S.state (n+1) ω,S.hold n ω),fun a => S.driver a ω,fun a => S.mark a.val ω)
    let Tlaw := (expMeasure (exitRate S i)).map Real.toNNReal
    let Dlaw := (S.Psingle i).map (fun ω t => (S.single i).X t ω)
    let μ (j : E) := ((ENNReal.ofReal (S.rate i j / exitRate S i)) • Tlaw).prod (Dlaw.prod (S.jumpLaw i j))
    let g (j : E) (u : ℝ) := ∫⁻ ω,cash j u (Ξ ω) ∂S.Pmap j
    let f (a : ℝ≥0×(ℝ≥0→ℝ)×ℝ) := F i (a.1,x,a.2.1)
    let w (a : ℝ≥0×(ℝ≥0→ℝ)×ℝ) := ENNReal.ofReal (Real.exp (-S.q i*(a.1:ℝ)))
    let y (a : ℝ≥0×(ℝ≥0→ℝ)×ℝ) := B i (a.1,x,a.2.1)+a.2.2
    (∫⁻ ω,cash i x (Ξ ω) ∂S.Pmap i) =
      ∑ j ∈ Finset.univ.filter (fun j => j ≠ i),
        ((∫⁻ a,f a ∂μ j) + (∫⁻ a,w a*g j (y a) ∂μ j)) := by
  dsimp only
  let A := {a : ℕ×E×E // a.2.1 ≠ a.2.2}
  let U := (ℕ→E×ℝ≥0)×(((ℕ×E)→(ℝ≥0→ℝ))×(A→ℝ))
  let state (i : E) (p : U) (n : ℕ) := if n = 0 then i else (p.1 (n-1)).1
  let hold (p : U) (n : ℕ) := (p.1 n).2
  let drv (i : E) (p : U) (n : ℕ) := p.2.1 (n,state i p n)
  let mark (i : E) (p : U) (n : ℕ) :=
    if h : state i p n ≠ state i p (n+1) then p.2.2 ⟨(n,state i p n,state i p (n+1)),h⟩ else 0
  let z (i : E) (x : ℝ) (p : U) : ℕ → ℝ := Nat.rec x (fun n y => B (state i p n) (hold p n,y,drv i p n)+mark i p n)
  let d (i : E) (p : U) (n : ℕ) := ENNReal.ofReal (Real.exp (-(∑ k ∈ Finset.range n,S.q (state i p k)*(hold p k:ℝ))))
  let cash (i : E) (x : ℝ) (p : U) := ∑' n,d i p n * F (state i p n) (hold p n,z i x p n,drv i p n)
  let Ξ (ω : Ω) : U :=
    (fun n => (S.state (n+1) ω,S.hold n ω),fun a => S.driver a ω,fun a => S.mark a.val ω)
  let Tlaw := (expMeasure (exitRate S i)).map Real.toNNReal
  let Dlaw := (S.Psingle i).map (fun ω t => (S.single i).X t ω)
  let μ (j : E) := ((ENNReal.ofReal (S.rate i j / exitRate S i)) • Tlaw).prod (Dlaw.prod (S.jumpLaw i j))
  let g (j : E) (u : ℝ) := ∫⁻ ω,cash j u (Ξ ω) ∂S.Pmap j
  let f (a : ℝ≥0×(ℝ≥0→ℝ)×ℝ) := F i (a.1,x,a.2.1)
  let w (a : ℝ≥0×(ℝ≥0→ℝ)×ℝ) := ENNReal.ofReal (Real.exp (-S.q i*(a.1:ℝ)))
  let y (a : ℝ≥0×(ℝ≥0→ℝ)×ℝ) := B i (a.1,x,a.2.1)+a.2.2
  let P := S.Pmap i
  have H := hS
  obtain ⟨_,hE,_,hZ,hD,hM,hPath,_,_,_,_,_,_⟩ := H
  have hmΞ : Measurable Ξ := (measurable_pi_lambda _ (fun n => ((hZ (n+1)).1).prodMk (hZ n).2)).prodMk
    ((measurable_pi_lambda _ (fun a : ℕ×E => hD a.1 a.2)).prodMk
      (measurable_pi_lambda _ (fun a : A => hM a.val.1 a.val.2.1 a.val.2.2)))
  have hmCash (j : E) : Measurable (fun p : ℝ×U => cash j p.1 p.2) :=
    (Mata2024.Bridges.rawSwitchCashFunctional hE S.q j B F F hB hF hF).1
  let C := ℝ≥0×(ℝ≥0→ℝ)×ℝ
  have hmF : Measurable f := (hF i).comp
    (measurable_fst.prodMk (measurable_const.prodMk (measurable_fst.comp measurable_snd)))
  have hmW : Measurable w := ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
    (measurable_const.mul (measurable_coe_nnreal_real.comp measurable_fst)))
  have hmY : Measurable y := ((hB i).comp
    (measurable_fst.prodMk (measurable_const.prodMk (measurable_fst.comp measurable_snd)))).add
      (measurable_snd.comp measurable_snd)
  let K (j : E) : Set Ω := {ω | S.state 1 ω = j}
  have hmK (j : E) : MeasurableSet (K j) := (hE {j}).preimage (hZ 1).1
  have hPart := Mata2024.Bridges.finiteStateIntegralPartition P (S.state 1) hmK (fun ω => cash i x (Ξ ω))
  have hZero : P (K i) = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hPath i] with ω ho hω
    exact (ho.2.1 0).2 (hω.trans ho.1.symm)
  have he (j : E) (hij : i ≠ j) :
      ∫⁻ ω in K j,cash i x (Ξ ω) ∂P =
        (∫⁻ a,f a ∂μ j)+∫⁻ a,w a*g j (y a) ∂μ j := by
    let Ξ₁ (ω : Ω) : U :=
      (fun n => (S.state (1+n+1) ω,S.hold (1+n) ω),
        fun a => S.driver (a.1+1,a.2) ω,fun a => S.mark (a.val.1+1,a.val.2.1,a.val.2.2) ω)
    let X (ω : Ω) : C×U :=
      ((S.hold 0 ω,S.driver (0,i) ω,S.mark (0,i,j) ω),Ξ₁ ω)
    let ν := (S.Pmap j).map Ξ
    letI : IsProbabilityMeasure (S.Pmap j) := (hS.2.2.1 j).2.1
    letI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hmΞ.aemeasurable
    have hmΞ₁ : Measurable Ξ₁ :=
      (measurable_pi_lambda _ (fun n => ((hZ (1+n+1)).1).prodMk (hZ (1+n)).2)).prodMk
        ((measurable_pi_lambda _ (fun a : ℕ×E => hD (a.1+1) a.2)).prodMk
          (measurable_pi_lambda _ (fun a : A => hM (a.val.1+1) a.val.2.1 a.val.2.2)))
    have hmX : Measurable X := (((hZ 0).2).prodMk ((hD 0 i).prodMk (hM 0 i j))).prodMk hmΞ₁
    have hLaw₀ := Mata2024.Bridges.switchRestartFullProductLaw S hS i j hij
    have hLaw₁ : (P.restrict (K j)).map X =
        (((P.restrict (K j)).map (S.hold 0)).prod (Dlaw.prod (S.jumpLaw i j))).prod ν := by
      simpa only [X,Ξ₁,ν,Ξ,P,K,Dlaw,Nat.zero_add,Nat.add_zero,Prod.mk.eta] using hLaw₀
    rw [Mata2024.Bridges.switchFirstHoldMappedLaw S hS i j hij] at hLaw₁
    have hLaw : (P.restrict (K j)).map X = (μ j).prod ν := hLaw₁
    have hRaw (ω : Ω) (ho : ω ∈ K j) :
        cash i x (Ξ ω) = f (X ω).1 + w (X ω).1 * cash j (y (X ω).1) (X ω).2 := by
      have hh := Mata2024.Bridges.rawSwitchCashRestart S.q i x B F (Ξ ω)
      have hs : state i (Ξ ω) 1 = j := ho
      have hd : d i (Ξ ω) 1 = w (X ω).1 := by simp [d,w,state,hold,X,Ξ,neg_mul]
      have hY : z i x (Ξ ω) 1 = y (X ω).1 := by
        change B (state i (Ξ ω) 0) (hold (Ξ ω) 0,x,drv i (Ξ ω) 0)+mark i (Ξ ω) 0 = _
        simp [mark,state,hold,drv,y,X,Ξ,hij,show S.state 1 ω=j from ho]
      have hz : (fun n => (Ξ ω).1 (n+1),fun a => (Ξ ω).2.1 (a.1+1,a.2),
        fun a : A => (Ξ ω).2.2 ⟨(a.val.1+1,a.val.2),a.property⟩) = Ξ₁ ω := by
        simp only [Ξ,Ξ₁]
        congr 1
        funext n
        simp only [Nat.add_comm 1 n]
      change cash i x (Ξ ω) = F i (hold (Ξ ω) 0,x,drv i (Ξ ω) 0) + d i (Ξ ω) 1 *
        cash (state i (Ξ ω) 1) (z i x (Ξ ω) 1)
          (fun n => (Ξ ω).1 (n+1),fun a => (Ξ ω).2.1 (a.1+1,a.2),
            fun a : A => (Ξ ω).2.2 ⟨(a.val.1+1,a.val.2),a.property⟩) at hh
      rw [hs,hd,hY,hz] at hh
      exact hh
    have D := Mata2024.Bridges.presentValueHeadTailProduct P (K j) (μ j) ν X hmX hLaw f w y
      (fun p => cash j p.1 p.2) hmF hmW hmY (hmCash j)
    calc
      _ = ∫⁻ ω in K j,f (X ω).1+w (X ω).1*cash j (y (X ω).1) (X ω).2 ∂P :=
        setLIntegral_congr_fun (hmK j) hRaw
      _ = _ := by
        have hE (a : C) : (∫⁻ u,cash j (y a) u ∂ν) = g j (y a) := by
          exact Mata2024.Bridges.lintegralMappedSections (S.Pmap j) Ξ hmΞ
            (fun v : ℝ×U => cash j v.1 v.2) (hmCash j) (y a)
        simp_rw [measure_univ,mul_one,hE] at D
        exact D
  change (∫⁻ ω,cash i x (Ξ ω) ∂P) = _
  let C₀ (j : E) := ∫⁻ ω in K j,cash i x (Ξ ω) ∂P
  have H : ∑ j ∈ Finset.univ.filter (fun j => j ≠ i),C₀ j = ∑ j : E,C₀ j := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro j _ hn
    have hj : j = i := by
      by_contra h
      exact hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    subst j
    unfold C₀
    rw [Measure.restrict_eq_zero.mpr hZero,lintegral_zero_measure]
  calc
    _ = ∑ j : E,C₀ j := hPart
    _ = ∑ j ∈ Finset.univ.filter (fun j => j ≠ i),C₀ j := H.symm
    _ = _ := Finset.sum_congr rfl (fun j hj => he j ((Finset.mem_filter.mp hj).2.symm))
