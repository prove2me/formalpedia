-- Prove2me | solution 1 for Mata2024.Bridges.switchArbitraryPolicyLowerApprox
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:58:36.919891+00:00
-- url     : https://prove2.me/submissions/23086477-925f-4c04-865f-a5c604333412

import Theorems.hex_0e.hex_bd.Thm_Mata2024_Bridges_switchSplicedCashWitness
import Theorems.hex_0c.hex_62.Thm_Mata2024_Bridges_switchCountableEpsilonPoliciesUniform
import Theorems.hex_67.hex_04.Thm_Mata2024_Bridges_roundedGridShiftBound
import Theorems.hex_44.hex_1e.Thm_Mata2024_Bridges_switchFirstHeadFiniteMass
import Theorems.hex_db.hex_93.Thm_Mata2024_Bridges_measurableCountablePolicyCash
import Theorems.hex_ff.hex_07.Thm_Mata2024_Bridges_switchSingleTransitionRewardMean
import Theorems.hex_db.hex_88.Thm_Mata2024_Bridges_switchArbitraryContinuationMean
import Theorems.hex_e6.hex_12.Thm_Mata2024_Bridges_weightedSplicedInjectionFinite
import Theorems.hex_8c.hex_c1.Thm_Mata2024_Bridges_weightedTailCashLower
import Theorems.hex_da.hex_10.Thm_Mata2024_Bridges_terminalRewardFromIntegrableVersion
import Theorems.hex_b8.hex_f6.Thm_Mata2024_Bridges_finiteWeightedOccupation
import Theorems.hex_00.hex_06.Thm_Mata2024_Bridges_switchOptimalValueFinite
import Theorems.hex_9b.hex_77.Thm_Mata2024_Bridges_switchTransitionWeightsSum
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4500000

theorem solution {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : SwitchStanding S) (β : ℝ) (hβ : 1 < β)
    (i : E) (x : ℝ) (hx : 0 ≤ x) (ρ : Policy Ω)
    (hρ : Admissible (S.single i) (S.q i+exitRate S i) x ρ)
    (ε : ℝ) (hε : 0 < ε) :
    terminalValue (S.single i) (S.q i) (exitRate S i) β x
      (fun u => hat S β (V S β) u i) ρ ≤ switchOpt S β x i + (ε:EReal) := by
  let r := exitRate S i
  let q := S.q i
  let α := q+r
  let M := S.single i
  let P := S.Psingle i
  letI : IsProbabilityMeasure P := (hS.1.2.2.1 i).1
  let C := ℝ≥0×(ℝ≥0→ℝ)×ℝ
  let J := Finset.univ.filter (fun j => j ≠ i)
  let p (j : E) := S.rate i j/r
  let D := P.map (fun ω t => M.X t ω)
  let Tlaw := (expMeasure r).map Real.toNNReal
  let μ (j : E) := (ENNReal.ofReal (p j) • Tlaw).prod (D.prod (S.jumpLaw i j))
  let w (a : C) := Real.exp (-q*(a.1:ℝ))
  have hmW : Measurable w := Real.continuous_exp.measurable.comp
    (measurable_const.mul (measurable_coe_nnreal_real.comp measurable_fst))
  have hw (a : C) : w a ≤ 1 := Real.exp_le_one_iff.mpr (by
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hS.1.2.2.1 i).2.2.1.le) a.1.coe_nonneg)
  let δ := ε/(2*β)
  have hδ : 0 < δ := div_pos hε (by linarith)
  let z (n : ℕ) := (n:ℝ)*δ
  let k (u : ℝ) := Nat.ceil (max u 0/δ)
  have hz (n : ℕ) : 0 ≤ z n := mul_nonneg (Nat.cast_nonneg _) hδ.le
  have hk : Measurable k := Nat.measurable_ceil.comp ((measurable_id.max measurable_const).div_const δ)
  have hGrid (u : ℝ) : u ≤ z (k u) ∧ z (k u)-u ≤ δ+|u| :=
    Mata2024.Bridges.roundedGridShiftBound δ hδ u
  have hh (j : E) := (Mata2024.Bridges.switchCountableEpsilonPoliciesUniform S hS β hβ j ε hε).2
  choose η hη hUni hηOpt using hh
  choose C₀ hC₀ hUR using hUni
  obtain ⟨π,B,R,hmB,hmR,hπ,hRes,hR,hB,hCashL,hCashR⟩ :=
    Mata2024.Bridges.switchSplicedCashWitness S hS.1 i x ρ hρ
      (fun _ => z) η hη (fun _ => k) (fun _ => hk) (fun _ u => (hGrid u).1)
  let y (a : C) := B (a.1,a.2.1)+a.2.2
  let F (j : E) (a : C) : Policy Ω :=
    ⟨(η j (k (y a))).L,fun t ω => (η j (k (y a))).R t ω+(z (k (y a))-y a)⟩
  have hmY : Measurable y := (hmB.comp (measurable_fst.prodMk
    (measurable_fst.comp measurable_snd))).add (measurable_snd.comp measurable_snd)
  let cL (j : E) := ∫⁻ a,ENNReal.ofReal (w a)*switchNPV S j (F j a).L ∂μ j
  let cR (j : E) := ∫⁻ a,ENNReal.ofReal (w a)*switchNPV S j (F j a).R ∂μ j
  let R₀ := injectionNPV P α ρ
  let L₀ := dividendNPV P α ρ
  have hFm (j : E) := Mata2024.Bridges.measurableCountablePolicyCash S hS.1 j z (η j) (hη j)
    y hmY (k ∘ y) (hk.comp hmY) (fun a => (hGrid (y a)).1)
  have hMass (j : E) (hj : j ∈ J) :=
    Mata2024.Bridges.switchFirstHeadFiniteMass S hS.1 i j (Finset.mem_filter.mp hj).2.symm
  have fR (j : E) (hj : j ∈ J) : cR j < ⊤ := by
    letI : IsFiniteMeasure (μ j) := (hMass j hj).1
    have HI := (Mata2024.Bridges.switchSingleTransitionRewardMean S hS abs continuous_abs.measurable
      0 1 le_rfl zero_le_one (fun u => by rw [abs_of_nonneg (abs_nonneg u)]; simp)
      i j (Finset.mem_filter.mp hj).2.symm x B R hmB hmR ρ hρ hR hB).1
    exact Mata2024.Bridges.weightedSplicedInjectionFinite (μ j) w y hmW hmY (fun _ => Real.exp_nonneg _) hw HI
      (fun a => switchNPV S j (F j a).R) (C₀ j+δ) (fun a => by
        change switchNPV S j (F j a).R ≤ _
        have hδr : switchNPV S j (F j a).R = switchNPV S j (η j (k (y a))).R+
            ENNReal.ofReal (z (k (y a))-y a) := (hFm j).2.1 a
        rw [hδr]
        calc
          _ ≤ ENNReal.ofReal (C₀ j)+ENNReal.ofReal (z (k (y a))-y a) := add_le_add (hUR j _) le_rfl
          _ = ENNReal.ofReal (C₀ j+(z (k (y a))-y a)) :=
            (ENNReal.ofReal_add (hC₀ j) (sub_nonneg.mpr (hGrid (y a)).1)).symm
          _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith [(hGrid (y a)).2]))
  have hAd : switchAdmissible S i x π := by
    refine ⟨hπ,hRes,?_⟩
    change switchNPV S i π.R = R₀+∑ j ∈ J,cR j at hCashR
    rw [hCashR]
    exact ENNReal.add_lt_top.mpr ⟨hρ.2.2,ENNReal.sum_lt_top.mpr fR⟩
  obtain ⟨_,hFin⟩ := Mata2024.Bridges.switchOptimalValueFinite S hS β hβ i
  have finL := (hFin x hx).2.2 π hAd
  have finR := hAd.2.2
  change switchNPV S i π.L = L₀+∑ j ∈ J,cL j at hCashL
  change switchNPV S i π.R = R₀+∑ j ∈ J,cR j at hCashR
  have hF := ENNReal.add_lt_top.mp (hCashL ▸ finL)
  have fL (j : E) (hj : j ∈ J) : cL j < ⊤ :=
    (Finset.single_le_sum (f:=cL) (fun j _ => bot_le) hj).trans_lt hF.2
  have finDL : L₀ < ⊤ := hF.1
  have finDR : R₀ < ⊤ := hρ.2.2
  let H (j : E) (u : ℝ) := ∫ z,affineExtend β (V S β) (u+z) j ∂S.jumpLaw i j
  let U (j : E) (t : ℝ) (ω : Ω) := Real.exp (-α*t)*H j (reserve M x ρ t.toNNReal ω)
  have hC (j : E) (hj : j ∈ J) := Mata2024.Bridges.switchArbitraryContinuationMean S hS β hβ i j
    (Finset.mem_filter.mp hj).2.symm x B R hmB hmR ρ hρ hR hB
  have hSums (j : E) (hj : j ∈ J) :
      p j*r*fullOccupation M α x ρ (H j)-ε*p j ≤ (cL j).toReal-β*(cR j).toReal := by
    letI : IsFiniteMeasure (μ j) := (hMass j hj).1
    obtain ⟨_,fFin⟩ := Mata2024.Bridges.switchOptimalValueFinite S hS β hβ j
    have hClose (a : C) :
        affineExtend β (V S β) (y a) j-ε ≤ (switchNPV S j (F j a).L).toReal-β*(switchNPV S j (F j a).R).toReal := by
      have Hl := (fFin _ (hz (k (y a)))).2.2 _ (hη j (k (y a)))
      have Hr : switchNPV S j (F j a).R < ⊤ := ((hFm j).1 a).2.2
      have H := (hηOpt j (y a)).2
      change ((affineExtend β (V S β) (y a) j-ε:ℝ):EReal) ≤ switchValue S β j (F j a) at H
      unfold switchValue at H
      rw [← EReal.coe_ennreal_toReal Hl.ne,← EReal.coe_ennreal_toReal Hr.ne,
        ← EReal.coe_mul,← EReal.coe_sub,EReal.coe_le_coe_iff] at H
      exact H
    have H := Mata2024.Bridges.weightedTailCashLower (μ j) w hmW (fun _ => Real.exp_nonneg _) hw
      (fun a => switchNPV S j (F j a).L) (fun a => switchNPV S j (F j a).R)
      (hFm j).2.2.1 (hFm j).2.2.2 (fL j hj) (fR j hj) β
      (fun a => affineExtend β (V S β) (y a) j) (hC j hj).1 ε hε.le (ae_of_all _ hClose)
    rw [(hC j hj).2.1,(hMass j hj).2] at H
    exact H
  have hOcc := Mata2024.Bridges.finiteWeightedOccupation P (volume.restrict (Ici (0:ℝ))) J p U
    (fun j hj _ => (hC j hj).2.2.1) (fun j hj _ => (hC j hj).2.2.2.1)
  have hOccEq : fullOccupation M α x ρ (fun u => hat S β (V S β) u i) =
      ∑ j ∈ J,p j*fullOccupation M α x ρ (H j) := by
    unfold fullOccupation occupation hat
    simp only [WithTop.coe_lt_top,if_true]
    rw [← hOcc]
    apply integral_congr_ae
    exact Eventually.of_forall (fun ω => integral_congr_ae (Eventually.of_forall (fun t => by
      simp only [U,J,p,H]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring)))
  have hG (j : E) (hj : j ∈ J) := (hC j hj).2.2.2.2
  let D0 := volume.restrict (Ici (0:ℝ))
  have hg (j : E) : ∃ G : Ω×ℝ→ℝ, Measurable G ∧ Integrable G (P.prod D0) ∧
      ∀ᵐ ω ∂P, ∀ᵐ t ∂D0, G (ω,t) = if j ∈ J then U j t ω else 0 := by
    by_cases hj : j ∈ J
    · simpa only [if_pos hj] using hG j hj
    · exact ⟨fun _ => 0,measurable_const,integrable_zero _ _ _,by simp [hj]⟩
  choose G hmG hiG heG using hg
  have hAll : ∀ᵐ ω ∂P, ∀ᵐ t ∂D0, ∀ j ∈ J, G j (ω,t) = U j t ω := by
    have h : ∀ᵐ ω ∂P, ∀ j : E, ∀ᵐ t ∂D0, G j (ω,t) = if j ∈ J then U j t ω else 0 :=
      ae_all_iff.mpr heG
    filter_upwards [h] with ω ho
    exact (ae_all_iff.mpr ho).mono (fun t ht j hj => (ht j).trans (if_pos hj))
  let GS (a : Ω×ℝ) := ∑ j ∈ J,p j*G j a
  have hmGS : Measurable GS := Finset.measurable_sum _ (fun j _ => measurable_const.mul (hmG j))
  have hiGS : Integrable GS (P.prod D0) := integrable_finset_sum _ (fun j _ => (hiG j).const_mul (p j))
  have heGS : ∀ᵐ ω ∂P, ∀ᵐ t ∂D0,
      GS (ω,t) = Real.exp (-α*t)*hat S β (V S β) (reserve M x ρ t.toNNReal ω) i := by
    filter_upwards [hAll] with ω ho
    filter_upwards [ho] with t ht
    simp only [GS,hat,J,Finset.mul_sum,U,H,← mul_assoc]
    exact Finset.sum_congr rfl (fun j hj => by rw [ht j hj]; ring)
  have hSigned := Mata2024.Bridges.terminalRewardFromIntegrableVersion P (S.Fsingle i) M α x
    ρ (fun u => hat S β (V S β) u i) GS hmGS heGS hiGS
  have hOpt : switchValue S β i π ≤ switchOpt S β x i :=
    le_iSup (fun η : {π : Policy Ω // switchAdmissible S i x π} => switchValue S β i η.1) ⟨π,hAd⟩
  refine le_trans ?_ (add_le_add hOpt le_rfl)
  have ht (f : E→ℝ≥0∞) (hf : ∀ j ∈ J,f j < ⊤) :
      (∑ j ∈ J,f j).toReal = ∑ j ∈ J,(f j).toReal :=
    ENNReal.toReal_sum (fun j hj => (hf j hj).ne)
  have hsumP : ∑ j ∈ J,p j = 1 := by
    have H := Mata2024.Bridges.switchTransitionWeightsSum S hS.1 i
    have hj₀ (j : E) (hj : j ∈ J) : 0 ≤ p j :=
      div_nonneg (((hS.1.2.2.1 i).2.2.2.2 j (Finset.mem_filter.mp hj).2.symm).1)
        (hS.1.2.2.1 i).2.2.2.1.le
    rw [← ENNReal.ofReal_sum_of_nonneg hj₀,← ENNReal.ofReal_one] at H
    exact (ENNReal.ofReal_eq_ofReal_iff (Finset.sum_nonneg hj₀) zero_le_one).mp H
  have hSum := Finset.sum_le_sum hSums
  rw [Finset.sum_sub_distrib,← Finset.mul_sum J p ε,hsumP,mul_one,
    Finset.sum_sub_distrib,← Finset.mul_sum J (fun j => (cR j).toReal) β] at hSum
  have he (f : E→ℝ) : (∑ j ∈ J,p j*r*f j) = r*(∑ j ∈ J,p j*f j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [he] at hSum
  unfold terminalValue switchValue value AvramDividend.BailOut.policyValue
  change (L₀:EReal)-(β:EReal)*(R₀:EReal)+(r:EReal)*terminalReward M α x ρ
    (fun u => hat S β (V S β) u i) ≤ (switchNPV S i π.L:EReal)-(β:EReal)*(switchNPV S i π.R:EReal)+(ε:EReal)
  rw [hSigned,← EReal.coe_ennreal_toReal finL.ne,← EReal.coe_ennreal_toReal finR.ne,
    ← EReal.coe_ennreal_toReal finDL.ne,← EReal.coe_ennreal_toReal finDR.ne]
  simp only [← EReal.coe_mul,← EReal.coe_sub,← EReal.coe_add,EReal.coe_le_coe_iff]
  rw [hCashL,hCashR,
    ENNReal.toReal_add finDL.ne (ENNReal.sum_ne_top.mpr (fun j hj => (fL j hj).ne)),
    ENNReal.toReal_add finDR.ne (ENNReal.sum_ne_top.mpr (fun j hj => (fR j hj).ne)),
    ht cL fL,ht cR fR,hOccEq]
  linarith
