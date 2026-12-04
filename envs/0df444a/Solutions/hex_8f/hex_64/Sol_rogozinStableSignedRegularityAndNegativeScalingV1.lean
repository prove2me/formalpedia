-- Prove2me | solution 1 for rogozinStableSignedRegularityAndNegativeScalingV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T22:10:50.906938+00:00
-- url     : https://prove2.me/submissions/a09762fd-d2af-4531-8ea2-76d1321a816b

import Theorems.hex_b6.hex_2c.Thm_Kyprianou_Ch07_realLevyProcessNegation
import Theorems.hex_1a.hex_3d.Thm_Kyprianou_Ch06_WorkerC_positiveEntranceZeroOne
open MeasureTheory Set Filter Kyprianou.Ch06
open scoped ENNReal NNReal
set_option autoImplicit false

private theorem rbEntrance {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : NNReal → Ω → ℝ)
    (hX : IsRealLevyProcess P X) (c : ENNReal) (hc : 0 < c)
    (hPos : ∀ t : NNReal, 0 < t → c ≤ P {w | 0 < X t w}) :
    P {w | firstEntranceTime X 0 (Ioi 0) w = 0} = 1 := by
  let d (n : ℕ) : NNReal := ((n:NNReal)+1)⁻¹
  have hdp (n : ℕ) : 0 < d n := by unfold d; positivity
  have hdA : Antitone d := by
    intro n m hn
    have hdn : (0:NNReal) < (n:NNReal)+1 := by positivity
    have hdm : (0:NNReal) < (m:NNReal)+1 := by positivity
    have hnm : (n:NNReal)+1 ≤ (m:NNReal)+1 := by exact_mod_cast Nat.succ_le_succ hn
    exact (inv_le_inv₀ hdm hdn).mpr hnm
  have hdSmall (v : NNReal) (hv : 0 < v) : ∃ n, d n < v := by
    have hvR : 0 < (v:ℝ) := by exact_mod_cast hv
    obtain ⟨n,hn⟩ := exists_nat_gt ((v:ℝ)⁻¹)
    refine ⟨n,?_⟩
    have hn1 : (v:ℝ)⁻¹ < (n:ℝ)+1 := by linarith
    have hnp : 0 < (n:ℝ)+1 := by positivity
    have hp : 1 < ((n:ℝ)+1)*(v:ℝ) := (div_lt_iff₀ hvR).1 (by simpa only [one_div] using hn1)
    apply NNReal.coe_lt_coe.mp
    rw [show (d n:ℝ) = ((n:ℝ)+1)⁻¹ by
      simp only [d,NNReal.coe_inv,NNReal.coe_add,NNReal.coe_natCast,NNReal.coe_one]]
    have hfin : (1:ℝ)/((n:ℝ)+1) < (v:ℝ) := (div_lt_iff₀ hnp).mpr
      (by simpa only [mul_comm] using hp)
    simpa only [one_div] using hfin
  let A (n : ℕ) : Set Ω := {w | 0 < X (d n) w}
  let E (n : ℕ) : Set Ω := ⋃ m : ℕ, ⋃ _ : n ≤ m, A m
  have hMeasA (n : ℕ) : MeasurableSet (A n) := measurableSet_lt measurable_const (hX.1 _)
  have hMeasE (n : ℕ) : MeasurableSet (E n) :=
    MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun _ => hMeasA m
  have hAnti : Antitone E := by
    intro m n hmn w hw
    rcases mem_iUnion.mp hw with ⟨k,hk⟩
    rcases mem_iUnion.mp hk with ⟨hnk,h⟩
    exact mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨hmn.trans hnk,h⟩⟩
  have hE (n : ℕ) : c ≤ P (E n) :=
    (hPos (d n) (hdp n)).trans (measure_mono
      (fun w hw => mem_iUnion.mpr ⟨n,mem_iUnion.mpr ⟨le_rfl,hw⟩⟩))
  have hLarge : c ≤ P (⋂ n, E n) := by
    rw [hAnti.measure_iInter (fun i => (hMeasE i).nullMeasurableSet) ⟨0,measure_ne_top _ _⟩]
    exact le_iInf hE
  have hSub : (⋂ n, E n) ⊆ {w | firstEntranceTime X 0 (Ioi 0) w = 0} := by
    intro w hw
    let T := firstEntranceTime X 0 (Ioi 0) w
    have hT (n : ℕ) : T ≤ (↑(d n) : WithTop NNReal) := by
      rcases mem_iUnion.mp (mem_iInter.mp hw n) with ⟨m,hm⟩
      rcases mem_iUnion.mp hm with ⟨hnm, hwm⟩
      have hv : (↑(d m):WithTop NNReal) ∈
          (fun t : NNReal => (t:WithTop NNReal)) '' {t : NNReal | 0 < t ∧ 0+X t w ∈ Ioi (0:ℝ)} :=
        mem_image_of_mem _ ⟨hdp m,by simpa only [zero_add,mem_Ioi] using (show 0 < X (d m) w from hwm)⟩
      exact (sInf_le hv).trans (WithTop.coe_le_coe.mpr (hdA hnm))
    change T = 0
    cases h : T with
    | top => exact (WithTop.not_top_le_coe (d 0) (h ▸ hT 0)).elim
    | coe v =>
      have hv : v = 0 := by
        by_contra hvn
        obtain ⟨n,hn⟩ := hdSmall v (zero_lt_iff.mpr hvn)
        have hnon : v ≤ d n := WithTop.coe_le_coe.mp (h ▸ hT n)
        exact hn.not_ge hnon
      simp [hv]
  have hgt := hc.trans_le (hLarge.trans (measure_mono hSub))
  rcases Kyprianou.Ch06.WorkerC.positiveEntranceZeroOne P X hX with hbad | hyes
  · rw [hbad] at hgt
    exact (lt_irrefl _ hgt).elim
  · exact hyes

theorem solution {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : NNReal → Ω → ℝ)
    (alpha rho : ℝ) (hX : IsRealLevyProcess P X) (hRho : 0 < rho ∧ rho < 1)
    (hStable : ∀ t : NNReal, 0 < t → ∀ B : Set ℝ, MeasurableSet B →
      P {w | X t w ∈ B} = P {w | ((t:ℝ)^(1/alpha))*X 1 w ∈ B})
    (hPos : ∀ t : NNReal, 0 < t → P {w | 0 ≤ X t w} = ENNReal.ofReal rho)
    (c : ENNReal) (hc : 0 < c)
    (hStrictPos : ∀ t : NNReal, 0 < t → c ≤ P {w | 0 < X t w}) :
    let N := fun t w => -X t w
    IsRegularFor P X 0 (Ici 0) ∧ IsRegularFor P N 0 (Ici 0) ∧
    (¬ IsSubordinatorProcess P X) ∧ (¬ IsSubordinatorProcess P N) ∧
    ∀ t : NNReal, 0 < t → ∀ B : Set ℝ, MeasurableSet B →
      P {w | N t w ∈ B} = P {w | ((t:ℝ)^(1/alpha))*N 1 w ∈ B} := by
  let N := fun t w => -X t w
  have hN := Kyprianou.Ch07.realLevyProcessNegation P X hX
  let d : ENNReal := 1 - ENNReal.ofReal rho
  have hdc : 0 < d := tsub_pos_of_lt (by simpa only [ENNReal.ofReal_one] using
    (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0:ℝ) < 1)).mpr hRho.2)
  have hNeg (t : NNReal) (ht : 0 < t) : P {w | 0 < N t w} = d := by
    have hEq : {w | 0 < N t w} = {w | 0 ≤ X t w}ᶜ := by ext w; simp [N]
    rw [hEq, measure_compl (measurableSet_le measurable_const (hX.1 t)) (measure_ne_top _ _),
      measure_univ, hPos t ht]
  have hcReg (Y : NNReal → Ω → ℝ) (hY : IsRealLevyProcess P Y)
      (k : ENNReal) (hk : 0 < k) (hkM : ∀ t : NNReal, 0 < t → k ≤ P {w | 0 < Y t w}) :
      IsRegularFor P Y 0 (Ici 0) := by
    have he := rbEntrance P Y hY k hk hkM
    unfold IsRegularFor
    apply le_antisymm ((measure_mono (Set.subset_univ _)).trans_eq (measure_univ (μ := P)))
    rw [← he]
    apply measure_mono
    intro w hw
    change firstEntranceTime Y 0 (Ioi 0) w = 0 at hw
    change firstEntranceTime Y 0 (Ici 0) w = 0
    apply le_antisymm _ (by exact bot_le)
    rw [← hw]
    unfold firstEntranceTime
    apply sInf_le_sInf
    apply Set.image_mono
    rintro t ⟨ht,hv⟩
    exact ⟨ht, mem_Ici.mpr (mem_Ioi.mp hv).le⟩
  refine ⟨hcReg X hX c hc hStrictPos,hcReg N hN d hdc (fun t ht => le_of_eq (hNeg t ht).symm),?_,?_,?_⟩
  · intro H
    have hA : ∀ᵐ w ∂P, ¬ 0 < N 1 w := by
      filter_upwards [hX.2.1,H.2] with w h0 hMon
      have hh := hMon (zero_le : (0:NNReal) ≤ 1)
      dsimp only [N]
      linarith
    rw [ae_iff] at hA
    have hz : P {w | 0 < N 1 w} = 0 := by simpa only [not_not] using hA
    rw [hNeg 1 one_pos] at hz
    exact hdc.ne' hz
  · intro H
    have hA : ∀ᵐ w ∂P, ¬ 0 < X 1 w := by
      filter_upwards [hX.2.1,H.2] with w h0 hMon
      have hh := hMon (zero_le : (0:NNReal) ≤ 1)
      dsimp only [N] at hh
      linarith
    rw [ae_iff] at hA
    have hz : P {w | 0 < X 1 w} = 0 := by simpa only [not_not] using hA
    exact (not_le_of_gt hc) (hz ▸ hStrictPos 1 one_pos)
  · intro t ht B hB
    have H := hStable t ht ((fun z : ℝ => -z) ⁻¹' B) (measurable_neg hB)
    change P {w | -X t w ∈ B} = P {w | -(((t:ℝ)^(1/alpha))*X 1 w) ∈ B} at H
    simpa only [N,mul_neg] using H
