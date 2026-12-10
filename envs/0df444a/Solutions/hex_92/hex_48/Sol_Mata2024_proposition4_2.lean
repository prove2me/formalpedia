-- Prove2me | solution 1 for Mata2024.proposition4_2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T19:40:19.8003+00:00
-- url     : https://prove2.me/submissions/aeeb5cdc-e190-4094-a171-f64ad318343b
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_33.hex_fb.Thm_Mata2024_Bridges_rawCanonicalLegSettlement
import Theorems.hex_c5.hex_e6.Thm_Mata2024_Bridges_switchCashDPPParts
import Theorems.hex_9b.hex_77.Thm_Mata2024_Bridges_switchTransitionWeightsSum
import Theorems.hex_47.hex_b7.Thm_Mata2024_Bridges_lintegralProductForgetMark
import Theorems.hex_1d.hex_01.Thm_Mata2024_Bridges_singleBarrierStoppedCashMean
import Theorems.hex_65.hex_ac.Thm_Mata2024_Bridges_switchContinuationTermMean
import Theorems.hex_b8.hex_f6.Thm_Mata2024_Bridges_finiteWeightedOccupation
import Theorems.hex_d7.hex_39.Thm_Mata2024_map_reflection
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_8f.hex_ef.Def_Kyprianou_Ch08_StorageSkorokhodCore
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4500000

theorem solution {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : SwitchStanding S) (β : ℝ) (hβ : 1 < β) (b : E → ℝ) (hb : Barriers S b) :
    ∀ x ≥ 0, ∀ i, Vb S β b x i = Tb S β b (Vb S β b) x i := by
  intro x hx i
  have H (j : E) := Mata2024.Bridges.rawCanonicalLegSettlement (b j) (S.q j)
    ((hS.1.2.2.1 j).2.2.1)
  choose B L R hmB hmL hmR hBR using H
  let Tlaw := (expMeasure (exitRate S i)).map Real.toNNReal
  let X (ω : Ω) (t : ℝ≥0) := (S.single i).X t ω
  let Dlaw := (S.Psingle i).map X
  let p (j : E) := S.rate i j / exitRate S i
  let μ (j : E) := (ENNReal.ofReal (p j) • Tlaw).prod (Dlaw.prod (S.jumpLaw i j))
  let C := ℝ≥0×(ℝ≥0→ℝ)×ℝ
  let w (a : C) := ENNReal.ofReal (Real.exp (-S.q i*(a.1:ℝ)))
  let y (a : C) := B i (a.1,x,a.2.1)+a.2.2
  let V (j : E) (u : ℝ) := switchBarrier S j b u
  let sl (j : E) := ∫⁻ a,L i (a.1,x,a.2.1) ∂μ j
  let sr (j : E) := ∫⁻ a,R i (a.1,x,a.2.1) ∂μ j
  let gl (j : E) := ∫⁻ a,w a*switchNPV S j (V j (y a)).L ∂μ j
  let gr (j : E) := ∫⁻ a,w a*switchNPV S j (V j (y a)).R ∂μ j
  let J := Finset.univ.filter (fun j => j ≠ i)
  let α := S.q i + exitRate S i
  let M := S.single i
  let Hi (j : E) (u : ℝ) := ∫ z,affineExtend β (Vb S β b) (u+z) j ∂S.jumpLaw i j
  let U (j : E) (t : ℝ) (ω : Ω) := Real.exp (-α*t) *
    Hi j (reserve M x (barrier M (b i) x) t.toNNReal ω)
  let r := exitRate S i
  have hr : 0 < r := (hS.1.2.2.1 i).2.2.2.1
  letI : IsProbabilityMeasure (S.Psingle i) := (hS.1.2.2.1 i).1
  haveI : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  letI : IsProbabilityMeasure Tlaw := Measure.isProbabilityMeasure_map measurable_real_toNNReal.aemeasurable
  have hmX : Measurable X := measurable_pi_lambda _ (fun t => (M.adapted t).mono ((S.Fsingle i).le t) le_rfl)
  letI : IsProbabilityMeasure Dlaw := Measure.isProbabilityMeasure_map hmX.aemeasurable
  have he := Mata2024.Bridges.switchCashDPPParts S hS β hβ i x b hb B L R hmB hmL hmR hBR
  have eL : switchNPV S i (V i x).L = ∑ j ∈ J,(sl j+gl j) := he.1
  have eR : switchNPV S i (V i x).R = ∑ j ∈ J,(sr j+gr j) := he.2.1
  have hFin := Mata2024.map_reflection S hS β hβ b hb x i
  have finl : switchNPV S i (V i x).L < ⊤ := hFin.2.2.1
  have finr : switchNPV S i (V i x).R < ⊤ := hFin.2.1.2.2
  have Hfin (a c : E → ℝ≥0∞) (hf : (∑ j ∈ J,(a j+c j)) < ⊤) (j : E) (hj : j ∈ J) :
      a j < ⊤ ∧ c j < ⊤ := ENNReal.add_lt_top.mp
    ((Finset.single_le_sum (f:=fun k => a k+c k) (fun k _ => bot_le) hj).trans_lt hf)
  have fL (j : E) (hj : j ∈ J) := Hfin sl gl (eL ▸ finl) j hj
  have fR (j : E) (hj : j ∈ J) := Hfin sr gr (eR ▸ finr) j hj
  have hMeans := Mata2024.Bridges.singleBarrierStoppedCashMean (S.Psingle i) (S.Fsingle i) M
    (b i) x (S.q i) r (hb i) hr (L i) (R i) (hmL i) (hmR i)
    (fun u Y h0 hCd hb' t ht => (hBR i u Y h0 hCd hb' t ht).2)
  have hSL (j : E) (hj : j ∈ J) :
      sl j = ENNReal.ofReal (p j) * dividendNPV (S.Psingle i) α (barrier M (b i) x) := by
    letI : IsProbabilityMeasure (S.jumpLaw i j) :=
      ((hS.1.2.2.1 i).2.2.2.2 j (Finset.mem_filter.mp hj).2.symm).2
    have hm : Measurable (fun z : ℝ≥0×(ℝ≥0→ℝ) => L i (z.1,x,z.2)) :=
      (hmL i).comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
    exact (Mata2024.Bridges.lintegralProductForgetMark Tlaw Dlaw (S.jumpLaw i j)
      (ENNReal.ofReal (p j)) (fun z => L i (z.1,x,z.2)) hm).trans (congrArg _ hMeans.1)
  have hSR (j : E) (hj : j ∈ J) :
      sr j = ENNReal.ofReal (p j) * injectionNPV (S.Psingle i) α (barrier M (b i) x) := by
    letI : IsProbabilityMeasure (S.jumpLaw i j) :=
      ((hS.1.2.2.1 i).2.2.2.2 j (Finset.mem_filter.mp hj).2.symm).2
    have hm : Measurable (fun z : ℝ≥0×(ℝ≥0→ℝ) => R i (z.1,x,z.2)) :=
      (hmR i).comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
    exact (Mata2024.Bridges.lintegralProductForgetMark Tlaw Dlaw (S.jumpLaw i j)
      (ENNReal.ofReal (p j)) (fun z => R i (z.1,x,z.2)) hm).trans (congrArg _ hMeans.2)
  have hp : (∑ j ∈ J,ENNReal.ofReal (p j)) = 1 :=
    Mata2024.Bridges.switchTransitionWeightsSum S hS.1 i
  have hSumL : (∑ j ∈ J,sl j) = dividendNPV (S.Psingle i) α (barrier M (b i) x) := by
    rw [Finset.sum_congr rfl hSL,← Finset.sum_mul,hp,one_mul]
  have hSumR : (∑ j ∈ J,sr j) = injectionNPV (S.Psingle i) α (barrier M (b i) x) := by
    rw [Finset.sum_congr rfl hSR,← Finset.sum_mul,hp,one_mul]
  have hV : Vb S β b x i = (switchNPV S i (V i x).L).toReal-β*(switchNPV S i (V i x).R).toReal := by
    unfold Vb switchValue
    rw [← EReal.coe_ennreal_toReal finl.ne,← EReal.coe_ennreal_toReal finr.ne,
      ← EReal.coe_mul,← EReal.coe_sub,EReal.toReal_coe]
  have hRsum (f g : E → ℝ≥0∞) (hf : ∀ j ∈ J,f j < ⊤) (hg : ∀ j ∈ J,g j < ⊤) :
      (∑ j ∈ J,(f j+g j)).toReal = (∑ j ∈ J,f j).toReal + ∑ j ∈ J,(g j).toReal := by
    rw [Finset.sum_add_distrib,ENNReal.toReal_add
      (ENNReal.sum_ne_top.mpr (fun j hj => (hf j hj).ne))
      (ENNReal.sum_ne_top.mpr (fun j hj => (hg j hj).ne)),ENNReal.toReal_sum (fun j hj => (hg j hj).ne)]
  have hc (j : E) (hj : j ∈ J) :=
    Mata2024.Bridges.switchContinuationTermMean S hS β hβ b hb i j (Finset.mem_filter.mp hj).2.symm x
      (B i) (hmB i) (fun u Y h0 hCd hb' T hT => (hBR i u Y h0 hCd hb' T hT).1)
      (he.2.2 j).1 (he.2.2 j).2 (fL j hj).2 (fR j hj).2
  have hOcc := Mata2024.Bridges.finiteWeightedOccupation (S.Psingle i) (volume.restrict (Ici (0:ℝ))) J p U
    (fun j hj hp => (hc j hj).2 hp |>.1) (fun j hj hp => (hc j hj).2 hp |>.2)
  have hCont : (∑ j ∈ J,((gl j).toReal - β*(gr j).toReal)) =
      r*fullOccupation M α x (barrier M (b i) x) (fun u => hat S β (Vb S β b) u i) := by
    calc
      _ = ∑ j ∈ J,r*(p j*fullOccupation M α x (barrier M (b i) x) (Hi j)) := by
        apply Finset.sum_congr rfl
        intro j hj
        have H : (gl j).toReal-β*(gr j).toReal =
            p j*r*fullOccupation M α x (barrier M (b i) x) (Hi j) := (hc j hj).1
        rw [H]
        ring
      _ = _ := by
        rw [← Finset.mul_sum]
        congr 1
        simp only [fullOccupation,occupation,WithTop.coe_lt_top,if_true]
        rw [← hOcc]
        apply integral_congr_ae
        exact Eventually.of_forall (fun ω => integral_congr_ae (Eventually.of_forall (fun t => by
          simp only [U,hat,J,p,Hi]
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          ring)))
  rw [hV,eL,eR,hRsum sl gl (fun j hj => (fL j hj).1) (fun j hj => (fL j hj).2),
    hRsum sr gr (fun j hj => (fR j hj).1) (fun j hj => (fR j hj).2),hSumL,hSumR]
  have eC : (∑ j ∈ J,(gl j).toReal) - β*(∑ j ∈ J,(gr j).toReal) =
      r*fullOccupation M α x (barrier M (b i) x) (fun u => hat S β (Vb S β b) u i) := by
    rwa [Finset.sum_sub_distrib,← Finset.mul_sum] at hCont
  unfold Tb barrierValue v VL VR
  change _ = _ - β*(injectionNPV (S.Psingle i) α (barrier M (b i) x)).toReal +
    r*fullOccupation M α x (barrier M (b i) x) (fun u => hat S β (Vb S β b) u i)
  linarith
