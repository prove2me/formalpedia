-- Prove2me | solution 1 for V7.Stage8Main.main
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:35:12.039203+00:00
-- url     : https://prove2.me/submissions/fb81ef01-44b2-409b-bf2e-a6c4b51104bf

import Definitions.hex_d3.hex_c8.Def_V7_Proofs_Stage8Main_MainExecution
import Definitions.hex_82.hex_bb.Def_V7_MainStatement
import Definitions.hex_23.hex_9a.Def_V7_Proofs_Stage8Main_Main
import Theorems.hex_55.hex_9b.Thm_O3_anchorLogConstant_pos
import Theorems.hex_12.hex_c4.Thm_V7_Stage2Resume_localCostExponent_eq_above
import Theorems.hex_8d.hex_6d.Thm_V7_Stage2Resume_localCostExponent_eq_half_of_le_two
import Theorems.hex_eb.hex_37.Thm_V7_Stage8Main_aboveConstant_pos
import Theorems.hex_cb.hex_a3.Thm_V7_Stage8Main_amortFor_pos
import Theorems.hex_fa.hex_2b.Thm_V7_Stage8Main_amortUniversal_pos
import Theorems.hex_11.hex_93.Thm_V7_Stage8Main_euclideanConstant_pos
import Theorems.hex_b0.hex_0c.Thm_V7_Stage8Main_currentExecution

set_option autoImplicit true
open V7 V7.Stage8Main
namespace V7.Stage8Main
theorem _root_.solution : V7.MainStatement := by
  have hu_pos : 0 < universalMainConstant := by
    have hproduct := mul_pos euclideanConstant_pos amortUniversal_pos
    have hanchor := O3.anchorLogConstant_pos
    unfold universalMainConstant
    positivity
  have hu_one : 1 ≤ universalMainConstant := by
    have hproduct := mul_pos euclideanConstant_pos amortUniversal_pos
    have hanchor := O3.anchorLogConstant_pos
    unfold universalMainConstant
    linarith
  have hu_anchor : 1 + O3.anchorLogConstant ≤ universalMainConstant := by
    have hproduct := mul_pos euclideanConstant_pos amortUniversal_pos
    unfold universalMainConstant
    linarith
  refine ⟨currentMethodFamily, universalMainConstant, hu_pos, ?_⟩
  intro p hp
  by_cases hpBelow : p < 2
  · let Cp := regimeMainConstant p hp
    have hsqrt : 0 < Real.sqrt (p - 1) := Real.sqrt_pos.2 (by linarith)
    have hcoeff : 0 < 4 / Real.sqrt (p - 1) + 2 := by positivity
    have hprod_p : 0 < (4 / Real.sqrt (p - 1) + 2) * amortFor p hp :=
      mul_pos hcoeff (amortFor_pos p hp)
    have hr_pos : 0 < Cp := by
      dsimp [Cp]
      simp [regimeMainConstant, hpBelow]
      nlinarith [hprod_p, O3.anchorLogConstant_pos]
    have hr_one : 1 ≤ Cp := by
      dsimp [Cp]
      have hanchor := O3.anchorLogConstant_pos
      simp [regimeMainConstant, hpBelow]
      linarith
    have hr_anchor : 1 + O3.anchorLogConstant ≤ Cp := by
      dsimp [Cp]
      simp [regimeMainConstant, hpBelow]
      linarith
    refine ⟨Cp, hr_pos, ?_⟩
    intro d input hip heps hM0 inst hsec hM0L
    subst p
    have hlocal : ∀ data : RuntimeData d, data.input = input →
        runtimeCoefficient data * selectedAmort data.input.p data.hp ≤ Cp := by
      intro data hdata
      have hpData : data.input.p = input.p := congrArg MethodInput.p hdata
      have hne : input.p ≠ 2 := ne_of_lt hpBelow
      simp [runtimeCoefficient, selectedAmort, hpData, hpBelow, hne, Cp,
        regimeMainConstant]
      linarith [O3.anchorLogConstant_pos]
    obtain ⟨run, hexec, htrace, hnonempty, hhead, hqueried, hgradient, hbound⟩ :=
      currentExecution input hp heps hM0 inst hsec hM0L Cp hr_one hr_anchor hlocal
    refine ⟨run, hexec, htrace, hnonempty, hhead, hqueried, hgradient, ?_⟩
    simpa [CurrentMainRate, hpBelow, Cp,
      V7.Stage2Resume.localCostExponent_eq_half_of_le_two hpBelow.le] using hbound
  · by_cases hpAbove : 2 < p
    · let Cp := regimeMainConstant p hp
      have hne_p : p ≠ 2 := ne_of_gt hpAbove
      have hprod_p : 0 < aboveConstant p hpAbove * amortFor p hp :=
        mul_pos (aboveConstant_pos p hpAbove) (amortFor_pos p hp)
      have hr_pos : 0 < Cp := by
        dsimp [Cp]
        simp [regimeMainConstant, hpBelow, hne_p]
        nlinarith [hprod_p, O3.anchorLogConstant_pos]
      have hr_one : 1 ≤ Cp := by
        dsimp [Cp]
        have hanchor := O3.anchorLogConstant_pos
        simp [regimeMainConstant, hpBelow, hne_p]
        linarith
      have hr_anchor : 1 + O3.anchorLogConstant ≤ Cp := by
        dsimp [Cp]
        simp [regimeMainConstant, hpBelow, hne_p]
        linarith
      refine ⟨Cp, hr_pos, ?_⟩
      intro d input hip heps hM0 inst hsec hM0L
      subst p
      have hlocal : ∀ data : RuntimeData d, data.input = input →
          runtimeCoefficient data * selectedAmort data.input.p data.hp ≤ Cp := by
        intro data hdata
        have hpData : data.input.p = input.p := congrArg MethodInput.p hdata
        simp [runtimeCoefficient, selectedAmort, hpData, hpBelow, hne_p, Cp,
          regimeMainConstant]
        linarith [O3.anchorLogConstant_pos]
      obtain ⟨run, hexec, htrace, hnonempty, hhead, hqueried, hgradient, hbound⟩ :=
        currentExecution input hp heps hM0 inst hsec hM0L Cp hr_one hr_anchor hlocal
      refine ⟨run, hexec, htrace, hnonempty, hhead, hqueried, hgradient, ?_⟩
      simpa [CurrentMainRate, hpBelow, hne_p, Cp,
        V7.Stage2Resume.localCostExponent_eq_above hpAbove] using hbound
    · have hpEq : p = 2 := by linarith
      subst p
      refine ⟨1, by norm_num, ?_⟩
      intro d input hip heps hM0 inst hsec hM0L
      rcases input with ⟨pInput, eps, x0, z0, M0⟩
      dsimp only [MethodInput.p, MethodInput.eps, MethodInput.x0,
        MethodInput.z0, MethodInput.M0] at hip heps hM0 inst hsec hM0L ⊢
      subst pInput
      let input : MethodInput d := ⟨2, eps, x0, z0, M0⟩
      have hpInput : 1 < input.p := by norm_num [input]
      have hlocal : ∀ data : RuntimeData d, data.input = input →
          runtimeCoefficient data * selectedAmort data.input.p data.hp ≤
            universalMainConstant := by
        intro data hdata
        have hpData : data.input.p = 2 := by simpa [input] using congrArg MethodInput.p hdata
        simp [runtimeCoefficient, selectedAmort, hpData, universalMainConstant]
        linarith [O3.anchorLogConstant_pos]
      obtain ⟨run, hexec, htrace, hnonempty, hhead, hqueried, hgradient, hbound⟩ :=
        currentExecution input hpInput heps hM0 inst hsec hM0L
          universalMainConstant hu_one hu_anchor hlocal
      refine ⟨run, hexec, htrace, hnonempty, hhead, hqueried, ?_, ?_⟩
      · simpa [input] using hgradient
      · simpa [CurrentMainRate, input,
          V7.Stage2Resume.localCostExponent_eq_half_of_le_two
            (show input.p ≤ 2 by norm_num [input])] using hbound
end V7.Stage8Main
