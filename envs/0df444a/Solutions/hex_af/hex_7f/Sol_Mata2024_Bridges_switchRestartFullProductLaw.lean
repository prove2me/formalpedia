-- Prove2me | solution 1 for Mata2024.Bridges.switchRestartFullProductLaw
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:48:45.812772+00:00
-- url     : https://prove2.me/submissions/f83babab-a0b0-4a19-afcd-8ff928760138

import Theorems.hex_34.hex_aa.Thm_Mata2024_Bridges_switchRestartChainProductLaw
import Theorems.hex_d8.hex_9b.Thm_Mata2024_Bridges_switchRestartDriverLaws
import Theorems.hex_2e.hex_cf.Thm_Mata2024_Bridges_switchRestartMarkLaws
import Theorems.hex_cd.hex_2b.Thm_Mata2024_Bridges_independentGroupedHeadTail
import Theorems.hex_42.hex_69.Thm_Mata2024_Bridges_independentRestrictedProductLaw
import Theorems.hex_c0.hex_5b.Thm_Mata2024_Bridges_productMiddleSwap
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000

theorem solution {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : IsMAP S) (i j : E) (hij : i ≠ j) :
    let A := {a : ℕ×E×E // a.2.1 ≠ a.2.2}
    let G (m : ℕ) (ω : Ω) (k : ℕ) := (S.state (m+k+1) ω,S.hold (m+k) ω)
    let D (m : ℕ) (ω : Ω) (a : ℕ×E) := S.driver (a.1+m,a.2) ω
    let M (m : ℕ) (ω : Ω) (a : A) := S.mark (a.val.1+m,a.val.2.1,a.val.2.2) ω
    let R := (S.Pmap i).restrict {ω | S.state 1 ω = j}
    R.map (fun ω => ((S.hold 0 ω,S.driver (0,i) ω,S.mark (0,i,j) ω),
      (G 1 ω,D 1 ω,M 1 ω))) =
      ((R.map (S.hold 0)).prod (((S.Psingle i).map (fun ω t => (S.single i).X t ω)).prod (S.jumpLaw i j))).prod
        ((S.Pmap j).map (fun ω => (G 0 ω,D 0 ω,M 0 ω))) := by
  dsimp only
  let A := {a : ℕ×E×E // a.2.1 ≠ a.2.2}
  let U := (ℕ×E) → (ℝ≥0→ℝ)
  let V := (ℕ×E×E) → ℝ
  let C := (ℕ→E)×(ℕ→ℝ≥0)
  let X (ω : Ω) : U := fun a => S.driver a ω
  let Y (ω : Ω) : V := fun a => S.mark a ω
  let Z (ω : Ω) : C := (fun n => S.state n ω,fun n => S.hold n ω)
  let f (z : U) := z (0,i)
  let u (z : V) := z (0,i,j)
  let g (m : ℕ) (z : U) (a : ℕ×E) := z (a.1+m,a.2)
  let v (m : ℕ) (z : V) (a : A) := z (a.val.1+m,a.val.2.1,a.val.2.2)
  let c (m : ℕ) (z : C) (k : ℕ) := (z.1 (m+k+1),z.2 (m+k))
  let p (z : C) := (z.2 0,c 1 z)
  let B : Set C := {z | z.1 1 = j}
  let P := S.Pmap i
  let Q := S.Pmap j
  let R := P.restrict (Z ⁻¹' B)
  letI : IsProbabilityMeasure P := (hS.2.2.1 i).2.1
  letI : IsProbabilityMeasure Q := (hS.2.2.1 j).2.1
  have H := hS
  obtain ⟨_,hE,_,hZ,hD,hM,_,_,_,_,_,hInd,_⟩ := H
  have hmX : Measurable X := measurable_pi_lambda _ (fun a : ℕ×E => hD a.1 a.2)
  have hmY : Measurable Y := measurable_pi_lambda _ (fun a : ℕ×E×E => hM a.1 a.2.1 a.2.2)
  have hmZ : Measurable Z := (measurable_pi_lambda _ (fun k => (hZ k).1)).prodMk
    (measurable_pi_lambda _ (fun k => (hZ k).2))
  have hmB : MeasurableSet B := (hE {j}).preimage ((measurable_pi_apply 1).comp measurable_fst)
  have hmf : Measurable f := measurable_pi_apply _
  have hmu : Measurable u := measurable_pi_apply _
  have hmg (m : ℕ) : Measurable (g m) := measurable_pi_lambda _ (fun _ => measurable_pi_apply _)
  have hmv (m : ℕ) : Measurable (v m) := measurable_pi_lambda _ (fun _ => measurable_pi_apply _)
  have hmc (m : ℕ) : Measurable (c m) := measurable_pi_lambda _ (fun k =>
    ((measurable_pi_apply (m+k+1)).comp measurable_fst).prodMk ((measurable_pi_apply (m+k)).comp measurable_snd))
  have hmp : Measurable p := ((measurable_pi_apply 0).comp measurable_snd).prodMk (hmc 1)
  have hD₁ := Mata2024.Bridges.switchRestartDriverLaws S hS i j
  have hM₁ := Mata2024.Bridges.switchRestartMarkLaws S hS i j hij
  have hDrv : IndepFun (f ∘ X) (g 1 ∘ X) P := hD₁.1
  have hMark : IndepFun (u ∘ Y) (v 1 ∘ Y) P := hM₁.1
  have hXY (l : E) : IndepFun X Y (S.Pmap l) := (hInd l).2.2.1
  have hd := Mata2024.Bridges.independentGroupedHeadTail P X Y hmX hmY (hXY i) f (g 1) u (v 1)
    hmf (hmg 1) hmu (hmv 1) hDrv hMark
  let W (ω : Ω) := ((f (X ω),u (Y ω)),(g 1 (X ω),v 1 (Y ω)))
  let mm := (P.map (f ∘ X)).prod (P.map (u ∘ Y))
  let dd := (P.map (g 1 ∘ X)).prod (P.map (v 1 ∘ Y))
  have hMW : Measurable W :=
    ((hmf.comp hmX).prodMk (hmu.comp hmY)).prodMk ((hmg 1).comp hmX |>.prodMk ((hmv 1).comp hmY))
  have hZW : IndepFun Z W P := by
    have H : IndepFun (fun ω => (X ω,Y ω)) Z P := (hInd i).2.2.2
    exact H.symm.comp measurable_id
      (((hmf.comp measurable_fst).prodMk (hmu.comp measurable_snd)).prodMk
        (((hmg 1).comp measurable_fst).prodMk ((hmv 1).comp measurable_snd)))
  have hch := Mata2024.Bridges.switchRestartChainProductLaw S hS i j
  let hh := R.map (S.hold 0)
  let cc := Q.map (c 0 ∘ Z)
  have hch' : R.map (p ∘ Z) = hh.prod cc := hch
  have hJ := Mata2024.Bridges.independentRestrictedProductLaw P Z W hmZ hMW hZW B hmB p hmp
  change R.map (fun ω => ((p ∘ Z) ω,W ω)) = (R.map (p ∘ Z)).prod (P.map W) at hJ
  rw [hch',show P.map W = mm.prod dd from hd] at hJ
  let J := fun z : (ℝ≥0×(ℕ→E×ℝ≥0))×((ℝ≥0→ℝ)×ℝ)×(U×(A→ℝ)) =>
    ((z.1.1,z.2.1),(z.1.2,z.2.2))
  have hmJ : Measurable J :=
    ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
      ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
  have hprior : R.map (J ∘ fun ω => ((p ∘ Z) ω,W ω)) = (hh.prod mm).prod (cc.prod dd) := by
    rw [← Measure.map_map hmJ ((hmp.comp hmZ).prodMk hMW),hJ,
      Mata2024.Bridges.productMiddleSwap hh cc mm dd]
  have hFirst : mm = ((S.Psingle i).map (fun ω t => (S.single i).X t ω)).prod (S.jumpLaw i j) :=
    congrArg₂ Measure.prod hD₁.2.1 hM₁.2.1
  have hRemainder : dd = Q.map (fun ω => (g 0 (X ω),v 0 (Y ω))) := by
    have hD' : P.map (g 1 ∘ X) = Q.map (g 0 ∘ X) := by simpa [g,X,Function.comp_def] using hD₁.2.2
    have hM' : P.map (v 1 ∘ Y) = Q.map (v 0 ∘ Y) := by simpa [v,Y,Function.comp_def] using hM₁.2.2
    unfold dd
    rw [hD',hM']
    exact (((hXY j).comp (hmg 0) (hmv 0)).map_prod_eq_prod_map_map
      ((hmg 0).comp hmX).aemeasurable ((hmv 0).comp hmY).aemeasurable).symm
  have hTail : cc.prod dd = Q.map (fun ω => (c 0 (Z ω),g 0 (X ω),v 0 (Y ω))) := by
    rw [hRemainder]
    have H : IndepFun (fun ω => (X ω,Y ω)) Z Q := (hInd j).2.2.2
    exact ((H.symm.comp (hmc 0) (((hmg 0).comp measurable_fst).prodMk
      ((hmv 0).comp measurable_snd))).map_prod_eq_prod_map_map ((hmc 0).comp hmZ).aemeasurable
      (((hmg 0).comp hmX).prodMk ((hmv 0).comp hmY)).aemeasurable).symm
  rw [hFirst,hTail] at hprior
  exact hprior
