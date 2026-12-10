-- Prove2me | solution 1 for Mata2024.Bridges.barrierCashWidthSqueezeFromUnitMoment
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T18:45:56.057518+00:00
-- url     : https://prove2.me/submissions/04629f1b-c504-4fca-b339-5133bd35feb7

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_a3.hex_aa.Thm_Noba2021_Bridges_modelAlternatingCountMoments
import Theorems.hex_82.hex_68.Thm_Noba2021_Bridges_modelCanonicalEpisodeSpecification
import Theorems.hex_fa.hex_3c.Thm_Noba2021_Bridges_canonicalPairedWidthCountSqueeze
import Theorems.hex_d2.hex_51.Thm_Noba2021_Bridges_barrierTimeZeroClip
import Theorems.hex_97.hex_9f.Thm_Noba2021_Bridges_expectedDiscountFromEpisodeBounds
import Theorems.hex_a5.hex_88.Thm_Noba2021_Bridges_expectedDiscountedCashDifference
import Theorems.hex_df.hex_de.Thm_Noba2021_barrier_perturbation
import Theorems.hex_38.hex_5e.Thm_Mata2024_Bridges_positiveBarrierCashFromUnitMoment
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Noba2021
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (hM : Integrable (M.X 1) P) (q x a b : ℝ) (hq : 0<q) (ha : 0<a) (hab : a<b) :
    let den (u : ℝ) := 1-nu M q u*nuX M q 0 u
    let l (u : ℝ) := nuX M q x u/den u
    let r (u : ℝ) := nuX M q x u*nu M q u/den u
    l b ≤ (VL M q x a-VL M q x b)/(b-a) ∧ (VL M q x a-VL M q x b)/(b-a) ≤ l a ∧
    r b ≤ (VR M q x a-VR M q x b)/(b-a) ∧ (VR M q x a-VR M q x b)/(b-a) ≤ r a := by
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
  obtain ⟨A,B,hABs,hA0,hABp,hAL,hBL,hAV,hBV,hAF⟩ :=
    Noba2021.Bridges.modelAlternatingCountMoments M q a x hq ha
  obtain ⟨C,D,hCDs,hC0,hCDp,hCL,hDL,hCV,hDV,hCF⟩ :=
    Noba2021.Bridges.modelAlternatingCountMoments M q b x hq hb
  have hn := Noba2021.Bridges.modelCanonicalEpisodeSpecification M a x ha A B hA0 hABp
  have hw := Noba2021.Bridges.modelCanonicalEpisodeSpecification M b x hb C D hC0 hCDp
  have hpert := Noba2021.barrier_perturbation P F M a b x (Or.inl ha) hab
  let DL (ω : Ω) := discountedIntegral q (fun t => (π.L t ω-ρ.L t ω)/ε)
  let DR (ω : Ω) := discountedIntegral q (fun t => (π.R t ω-ρ.R t ω)/ε)
  have hp : ∀ᵐ ω ∂P,
      ((∑' n, ENNReal.ofReal (disc q (C n ω))) ≤ DL ω ∧ DL ω ≤ (∑' n, ENNReal.ofReal (disc q (A n ω)))) ∧
      ((∑' n, ENNReal.ofReal (disc q (D n ω))) ≤ DR ω ∧ DR ω ≤ (∑' n, ENNReal.ofReal (disc q (B n ω)))) := by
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
    have H := Noba2021.Bridges.canonicalPairedWidthCountSqueeze Y a b q ha hab hq L R U V
      hL0 hR0 hU0 hV0 hL₀ hR₀ hLm hRm
      (fun n => A n ω) (fun n => B n ω) (fun n => C n ω) (fun n => D n ω)
      hAFo.1 hCFo.1 (fun t => by obtain ⟨n,hn⟩ := hAFo.2 t; exact ⟨n,(hn n le_rfl).1⟩)
        (fun t => by obtain ⟨n,hn⟩ := hCFo.2 t; exact ⟨n,(hn n le_rfl).1⟩)
      (fun t => ⟨hS t,hT t,hg t⟩) hpre hU hD (fun n t h => (hU' n t h).1)
        (fun n t h => (hD' n t h).1)
    have hLpath : (fun t : ℝ≥0 => (L t-U t)/ε) =
        fun t : ℝ≥0 => (π.L t ω-ρ.L t ω)/ε := by
      funext t; rw [(hLR t).1,(hUV t).1]
    have hRpath : (fun t : ℝ≥0 => (R t-V t)/ε) =
        fun t : ℝ≥0 => (π.R t ω-ρ.R t ω)/ε := by
      funext t; rw [(hLR t).2,(hUV t).2]
    dsimp only at H
    rw [hLpath,hRpath] at H
    exact ⟨⟨H.1,H.2.1⟩,H.2.2⟩
  have hm (T : Ω → WithTop ℝ≥0) (hT : IsStoppingTime F T) : Measurable T :=
    hT.measurable.mono hT.measurableSpace_le le_rfl
  have hVL := Noba2021.Bridges.expectedDiscountFromEpisodeBounds P q hq A C
    (fun n => hm _ (hABs n).1) (fun n => hm _ (hCDs n).1) hAL hCL DL
    (hp.mono fun _ h => h.1)
  have hVR := Noba2021.Bridges.expectedDiscountFromEpisodeBounds P q hq B D
    (fun n => hm _ (hABs n).2) (fun n => hm _ (hCDs n).2) hBL hDL DR
    (hp.mono fun _ h => h.2)
  have hfin := Mata2024.Bridges.positiveBarrierCashFromUnitMoment P F M hM q hq a x ha
  have hLp : ∀ᵐ ω ∂P, Monotone (fun t => π.L t ω-ρ.L t ω) ∧
      0 ≤ π.L 0 ω-ρ.L 0 ω ∧ ∀ t, ContinuousWithinAt (fun s => π.L s ω-ρ.L s ω) (Ici t) t := by
    filter_upwards [hpert,hπ0,hρ0,hπ.1.2.2,hρ.1.2.2] with ω hh hπz hρz hz hz'
    exact ⟨hh.1,by rw [hπz.1,hρz.1]; exact sub_nonneg.mpr (max_le_max le_rfl (by linarith)),
      fun t => (hz.2.2.2.2.1 t).sub (hz'.2.2.2.2.1 t)⟩
  have hRp : ∀ᵐ ω ∂P, Monotone (fun t => π.R t ω-ρ.R t ω) ∧
      0 ≤ π.R 0 ω-ρ.R 0 ω ∧ ∀ t, ContinuousWithinAt (fun s => π.R s ω-ρ.R s ω) (Ici t) t := by
    filter_upwards [hpert,hπ0,hρ0,hπ.1.2.2,hρ.1.2.2] with ω hh hπz hρz hz hz'
    exact ⟨hh.2.1,by rw [hπz.2,hρz.2,sub_self],
      fun t => (hz.2.2.2.2.2 t).sub (hz'.2.2.2.2.2 t)⟩
  have hl := Noba2021.Bridges.expectedDiscountedCashDifference P π.L ρ.L
    (fun t => (hρ.1.1 t).mono (F.le t) le_rfl)
    (hρ.1.2.2.mono fun _ h => ⟨h.1,h.2.2.1,h.2.2.2.2.1⟩) hLp q ε hq he hfin.2.1
  have hr := Noba2021.Bridges.expectedDiscountedCashDifference P π.R ρ.R
    (fun t => (hρ.1.2.1 t).mono (F.le t) le_rfl)
    (hρ.1.2.2.mono fun _ h => ⟨h.2.1,h.2.2.2.1,h.2.2.2.2.2⟩) hRp q ε hq he hfin.2.2
  change (VL M q x a-VL M q x b)/ε=(∫⁻ ω, DL ω ∂P).toReal at hl
  change (VR M q x a-VR M q x b)/ε=(∫⁻ ω, DR ω ∂P).toReal at hr
  rw [hCV,hAV,← hl] at hVL
  rw [hDV,hBV,← hr] at hVR
  exact ⟨hVL.1,hVL.2,hVR.1,hVR.2⟩
