-- Prove2me | solution 1 for TFIMPhaseDiagram.Classical.theorem_12
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T14:15:41.746346+00:00
-- url     : https://prove2.me/submissions/a14a1152-6c4c-4b54-b3fe-6d9ea8ac0507
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_e6.hex_09.Thm_TFIMPhaseDiagram_Classical_theorem_12_base
import Theorems.hex_bb.hex_3a.Thm_TFIMPhaseDiagram_Classical_theorem_12_step
import Theorems.hex_ad.hex_be.Thm_TFIMPhaseDiagram_Classical_theorem_12_kl
import Theorems.hex_c0.hex_a5.Thm_TFIMPhaseDiagram_Classical_theorem_12_tv
import Theorems.hex_e1.hex_34.Thm_TFIMPhaseDiagram_Classical_theorem_12_mix
import Theorems.hex_1d.hex_5e.Thm_TFIMPhaseDiagram_Classical_theorem_12_count

set_option autoImplicit false
open MeasureTheory ProbabilityTheory InformationTheory
open scoped BigOperators
noncomputable section

namespace TFIMPhaseDiagram.Classical.T12
open TFIMPhaseDiagram.Classical

lemma halt_step (P : RAMProgram) (ω : MatMulTimeLP.Tape) (t : ℕ) (s : MatMulTimeLP.State)
    (h : ramHalted P s) : ramStep P ω t s = s := by
  rcases h with h | h
  · unfold ramStep; rw [h]
  · unfold ramStep; rw [h]
    simp only
    have hc : (coreProjection P)[s.pc]? = some MatMulTimeLP.Instr.halt := by
      unfold coreProjection; rw [List.getElem?_map, h]; rfl
    unfold MatMulTimeLP.step; rw [hc]

lemma ram_stay (P : RAMProgram) (input : List ℝ) (ω : MatMulTimeLP.Tape) (t : ℕ)
    (h : ramHalted P (ramState P input ω t)) : ∀ k, ramState P input ω (t + k) = ramState P input ω t
  | 0 => rfl
  | k + 1 => by
    rw [← Nat.add_assoc, ramState, ram_stay P input ω t h k, halt_step P ω _ _ h]

lemma state_eq (P : RAMProgram) (input : List ℝ) (b b' : ℕ) (hbb : b ≤ b') (hh : HaltsWithin P input b)
    (ω : MatMulTimeLP.Tape) : ramState P input ω b' = ramState P input ω b := by
  obtain ⟨t, ht, hhalt⟩ := hh ω
  rw [show b' = t + (b' - t) by omega, ram_stay P input ω t hhalt,
    show b = t + (b - t) by omega, ram_stay P input ω t hhalt]

lemma halts_mono (P : RAMProgram) (input : List ℝ) (b b' : ℕ) (hbb : b ≤ b') (hh : HaltsWithin P input b) :
    HaltsWithin P input b' := by
  intro ω
  obtain ⟨t, ht, hhalt⟩ := hh ω
  exact ⟨t, by omega, hhalt⟩

lemma samples_mono (P : RAMProgram) (b b' n M : ℕ) (input : List ℝ) (μ : Measure (Fin n → Spins M)) (ε : ℝ)
    (hbb : b ≤ b') (h : SamplesSystem P b n M input μ ε) : SamplesSystem P b' n M input μ ε := by
  obtain ⟨hh, hm, htv⟩ := h
  have e : vectorOutput P input b' n M = vectorOutput P input b n M := by
    funext ω; unfold vectorOutput; rw [state_eq P input b b' hbb hh ω]
  refine ⟨halts_mono P input b b' hbb hh, ?_, ?_⟩
  · show Measurable (vectorOutput P input b' n M); rw [e]; exact hm
  · show tv (MatMulTimeLP.tapeLaw.map (vectorOutput P input b' n M)) μ ≤ ε; rw [e]; exact htv

lemma out_eq (P : RAMProgram) (input : List ℝ) (b b' : ℕ) (hbb : b ≤ b') (hh : HaltsWithin P input b) :
    ramOutput P input b' = ramOutput P input b := by
  funext ω; unfold ramOutput; rw [state_eq P input b b' hbb hh ω]

lemma mix_mono (a a' n M : ℕ) (C L ε : ℝ) (h : a ≤ a') : mixingBudget a n M C L ε ≤ mixingBudget a' n M C L ε := by
  unfold mixingBudget
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h))

lemma count_mono (a a' n M L : ℕ) (C ε δ : ℝ) (h : a ≤ a') :
    countingBudget a n M L C ε δ ≤ countingBudget a' n M L C ε δ := by
  unfold countingBudget
  exact Nat.mul_le_mul_right _ (mix_mono a a' n M _ _ _ h)

end TFIMPhaseDiagram.Classical.T12

open TFIMPhaseDiagram.Classical in
theorem solution :
  ∃ (Pbase Pstep Pmix Pcount : RAMProgram) (a : ℕ),
    Admissible Pbase ∧ Admissible Pstep ∧ Admissible Pmix ∧ Admissible Pcount ∧ 0 < a ∧
    ∀ (n M : ℕ), 0 < n → 3 ≤ M →
    ∀ (K : Fin n → CycleParameters M) (w : Fin n → Fin M → Field),
    (∀ i, ValidCycle (K i) (w i)) →
    ∀ (J : Matrix (Fin n) (Fin n) ℝ), J.IsSymm →
    ∀ η : ℝ, 0 ≤ η → (∀ i, BoundedCycle η (K i)) →
    let π := systemBase K w
    let L := annealingLength J
    let input := systemInput K w J
    (SamplesSystem Pbase (a*n*M) n M input π 0) ∧
    (∀ (lam : ℝ), 0 ≤ lam → lam ≤ 1 →
      let μ := systemTilt K w J lam
      (∀ x : Fin n → Spins M, (∀ i, 0 < specProb (K i) (w i) (x i)) →
        SamplesSystem Pstep (a*n*M) n M
          (input ++ [lam] ++ (List.finRange n).flatMap (fun i =>
            (List.finRange M).map (fun k => spin (x i k))))
          (systemRun K w J lam (Measure.dirac x) 1) 0) ∧
      (lam*spectralWidth J*alphaMesh M η < 1 →
        let C := 1/(1-lam*spectralWidth J*alphaMesh M η)
        (∀ (ρ : Measure (Fin n → Spins M)), IsProbabilityMeasure ρ → ρ ≪ μ →
          ∀ t : ℕ, klDiv (systemRun K w J lam ρ (t+1)) μ ≤
            ENNReal.ofReal (1-1/(C*n)) * klDiv (systemRun K w J lam ρ t) μ) ∧
        (∀ ε : ℝ, 0 < ε → ε < 1 →
          (∀ t : ℕ, (t : ℝ) ≥ 2*C*n*Real.log ((L : ℝ)/ε) →
            tv (systemRun K w J lam π t) μ ≤ ε) ∧
          SamplesSystem Pmix (mixingBudget a n M C L ε) n M (input ++ [lam,ε]) μ ε))) ∧
    ((1-1/(L : ℝ))*spectralWidth J*alphaMesh M η < 1 →
      let C := 1/(1-(1-1/(L : ℝ))*spectralWidth J*alphaMesh M η)
      ∀ ε δ : ℝ, 0 < ε → ε < 1 → 0 < δ → δ < 1 →
      let b := countingBudget a n M L C ε δ
      let xs := input ++ [ε,δ]
      let out := ramOutput Pcount xs b
      HaltsWithin Pcount xs b ∧ Measurable out ∧
        1-δ ≤ MatMulTimeLP.tapeLaw.real {ω | ExpApprox ε (out ω)
          (∫ s, Real.exp (cycleInteraction J s) ∂π : ℝ)}) := by
  obtain ⟨Pb, a1, hPb, ha1, hb⟩ := theorem_12_base
  obtain ⟨Ps, a2, hPs, ha2, hs⟩ := theorem_12_step
  obtain ⟨Pm, a5, hPm, ha5, hm⟩ := theorem_12_mix
  obtain ⟨Pc, a6, hPc, ha6, hc⟩ := theorem_12_count
  have h1 : a1 ≤ a1 * a2 * a5 * a6 := by
    calc a1 = a1 * 1 * 1 * 1 := by ring
      _ ≤ a1 * a2 * a5 * a6 := by gcongr <;> omega
  have h2 : a2 ≤ a1 * a2 * a5 * a6 := by
    calc a2 = 1 * a2 * 1 * 1 := by ring
      _ ≤ a1 * a2 * a5 * a6 := by gcongr <;> omega
  have h5 : a5 ≤ a1 * a2 * a5 * a6 := by
    calc a5 = 1 * 1 * a5 * 1 := by ring
      _ ≤ a1 * a2 * a5 * a6 := by gcongr <;> omega
  have h6 : a6 ≤ a1 * a2 * a5 * a6 := by
    calc a6 = 1 * 1 * 1 * a6 := by ring
      _ ≤ a1 * a2 * a5 * a6 := by gcongr <;> omega
  refine ⟨Pb, Ps, Pm, Pc, a1 * a2 * a5 * a6, hPb, hPs, hPm, hPc, by positivity, ?_⟩
  intro n M hn hM K w hval J hJ η hη hbd π L input
  refine ⟨T12.samples_mono _ _ _ _ _ _ _ _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1))
    (hb n M hn hM K w hval J hJ η hη hbd), ?_, ?_⟩
  · intro lam hl0 hl1 μ
    refine ⟨fun x hx => T12.samples_mono _ _ _ _ _ _ _ _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h2))
      (hs n M hn hM K w hval J hJ η hη hbd lam hl0 hl1 x hx), ?_⟩
    intro hsub C
    refine ⟨theorem_12_kl n M hn hM K w hval J hJ η hη hbd lam hl0 hl1 hsub, ?_⟩
    intro ε he0 he1
    exact ⟨theorem_12_tv n M hn hM K w hval J hJ η hη hbd lam hl0 hl1 hsub ε he0 he1,
      T12.samples_mono _ _ _ _ _ _ _ _ (T12.mix_mono _ _ _ _ _ _ _ h5)
        (hm n M hn hM K w hval J hJ η hη hbd lam hl0 hl1 hsub ε he0 he1)⟩
  · intro hsub C ε δ he0 he1 hd0 hd1 b xs out
    obtain ⟨hh, hmeas, hprob⟩ := hc n M hn hM K w hval J hJ η hη hbd hsub ε δ he0 he1 hd0 hd1
    have hle := T12.count_mono a6 (a1 * a2 * a5 * a6) n M (annealingLength J)
      (1/(1-(1-1/(annealingLength J : ℝ))*spectralWidth J*alphaMesh M η)) ε δ h6
    have e := T12.out_eq Pc (systemInput K w J ++ [ε,δ]) _ _ hle hh
    refine ⟨T12.halts_mono _ _ _ _ hle hh, ?_, ?_⟩
    · show Measurable (ramOutput Pc (systemInput K w J ++ [ε,δ]) _); rw [e]; exact hmeas
    · show 1-δ ≤ MatMulTimeLP.tapeLaw.real {ω | ExpApprox ε (ramOutput Pc (systemInput K w J ++ [ε,δ]) _ ω) _}
      rw [e]; exact hprob
