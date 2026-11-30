-- Prove2me | solution 1 for SensitivityCampaign.unaryNumerics2144
-- status  : ACCEPTED   (prove)
-- author  : @Robin Kothari
-- created : 2026-11-29T10:50:31.072123+00:00
-- url     : https://prove2.me/submissions/3f0538e3-c716-4fcd-a275-7224642f84e1

import Definitions.hex_d9.hex_7f.Def_SensitivityUnaryCertificate2144

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Lean214.Numeric144

private theorem p2m_unary_gain_0_0 : unaryGainCert 0 0 := by decide +kernel

private theorem p2m_unary_gain_0_1 : unaryGainCert 0 1 := by decide +kernel

private theorem p2m_unary_gain_0_5 : unaryGainCert 0 5 := by decide +kernel

private theorem p2m_unary_gain_0_6 : unaryGainCert 0 6 := by decide +kernel

private theorem p2m_unary_gain_0_11 : unaryGainCert 0 11 := by decide +kernel

private theorem p2m_unary_gain_0_12 : unaryGainCert 0 12 := by decide +kernel

private theorem p2m_unary_gain_0_22 : unaryGainCert 0 22 := by decide +kernel

private theorem p2m_unary_gain_0_23 : unaryGainCert 0 23 := by decide +kernel

private theorem p2m_unary_gain_0_33 : unaryGainCert 0 33 := by decide +kernel

private theorem p2m_unary_gain_0_34 : unaryGainCert 0 34 := by decide +kernel

private theorem p2m_unary_gain_0_35 : unaryGainCert 0 35 := by decide +kernel

private theorem p2m_unary_gain_0_36 : unaryGainCert 0 36 := by decide +kernel

private theorem p2m_unary_gain_0_37 : unaryGainCert 0 37 := by decide +kernel

private theorem p2m_unary_gain_0_44 : unaryGainCert 0 44 := by decide +kernel

private theorem p2m_unary_gain_0_45 : unaryGainCert 0 45 := by decide +kernel

private theorem p2m_unary_gain_0_55 : unaryGainCert 0 55 := by decide +kernel

private theorem p2m_unary_gain_0_56 : unaryGainCert 0 56 := by decide +kernel

private theorem p2m_unary_gain_0_66 : unaryGainCert 0 66 := by decide +kernel

private theorem p2m_unary_gain_0_67 : unaryGainCert 0 67 := by decide +kernel

private theorem p2m_unary_gain_0_77 : unaryGainCert 0 77 := by decide +kernel

private theorem p2m_unary_gain_0_88 : unaryGainCert 0 88 := by decide +kernel

private theorem p2m_unary_gain_0_89 : unaryGainCert 0 89 := by decide +kernel

private theorem p2m_unary_gain_0_99 : unaryGainCert 0 99 := by decide +kernel

private theorem p2m_unary_gainChecked0 (code : Nat) (h : code ∈ gainCodes 0) :
    unaryGainCert 0 code := by
  simp only [gainCodes, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact p2m_unary_gain_0_0
  · exact p2m_unary_gain_0_1
  · exact p2m_unary_gain_0_5
  · exact p2m_unary_gain_0_6
  · exact p2m_unary_gain_0_11
  · exact p2m_unary_gain_0_12
  · exact p2m_unary_gain_0_22
  · exact p2m_unary_gain_0_23
  · exact p2m_unary_gain_0_33
  · exact p2m_unary_gain_0_34
  · exact p2m_unary_gain_0_35
  · exact p2m_unary_gain_0_36
  · exact p2m_unary_gain_0_37
  · exact p2m_unary_gain_0_44
  · exact p2m_unary_gain_0_45
  · exact p2m_unary_gain_0_55
  · exact p2m_unary_gain_0_56
  · exact p2m_unary_gain_0_66
  · exact p2m_unary_gain_0_67
  · exact p2m_unary_gain_0_77
  · exact p2m_unary_gain_0_88
  · exact p2m_unary_gain_0_89
  · exact p2m_unary_gain_0_99

private theorem p2m_unary_gain_5_0 : unaryGainCert 5 0 := by decide +kernel

private theorem p2m_unary_gain_5_1 : unaryGainCert 5 1 := by decide +kernel

private theorem p2m_unary_gain_5_5 : unaryGainCert 5 5 := by decide +kernel

private theorem p2m_unary_gain_5_6 : unaryGainCert 5 6 := by decide +kernel

private theorem p2m_unary_gain_5_11 : unaryGainCert 5 11 := by decide +kernel

private theorem p2m_unary_gain_5_12 : unaryGainCert 5 12 := by decide +kernel

private theorem p2m_unary_gain_5_22 : unaryGainCert 5 22 := by decide +kernel

private theorem p2m_unary_gain_5_23 : unaryGainCert 5 23 := by decide +kernel

private theorem p2m_unary_gain_5_33 : unaryGainCert 5 33 := by decide +kernel

private theorem p2m_unary_gain_5_34 : unaryGainCert 5 34 := by decide +kernel

private theorem p2m_unary_gain_5_35 : unaryGainCert 5 35 := by decide +kernel

private theorem p2m_unary_gain_5_36 : unaryGainCert 5 36 := by decide +kernel

private theorem p2m_unary_gain_5_37 : unaryGainCert 5 37 := by decide +kernel

private theorem p2m_unary_gain_5_44 : unaryGainCert 5 44 := by decide +kernel

private theorem p2m_unary_gain_5_45 : unaryGainCert 5 45 := by decide +kernel

private theorem p2m_unary_gain_5_55 : unaryGainCert 5 55 := by decide +kernel

private theorem p2m_unary_gain_5_56 : unaryGainCert 5 56 := by decide +kernel

private theorem p2m_unary_gain_5_66 : unaryGainCert 5 66 := by decide +kernel

private theorem p2m_unary_gain_5_67 : unaryGainCert 5 67 := by decide +kernel

private theorem p2m_unary_gain_5_77 : unaryGainCert 5 77 := by decide +kernel

private theorem p2m_unary_gain_5_88 : unaryGainCert 5 88 := by decide +kernel

private theorem p2m_unary_gain_5_89 : unaryGainCert 5 89 := by decide +kernel

private theorem p2m_unary_gain_5_99 : unaryGainCert 5 99 := by decide +kernel

private theorem p2m_unary_gainChecked5 (code : Nat) (h : code ∈ gainCodes 5) :
    unaryGainCert 5 code := by
  simp only [gainCodes, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact p2m_unary_gain_5_0
  · exact p2m_unary_gain_5_1
  · exact p2m_unary_gain_5_5
  · exact p2m_unary_gain_5_6
  · exact p2m_unary_gain_5_11
  · exact p2m_unary_gain_5_12
  · exact p2m_unary_gain_5_22
  · exact p2m_unary_gain_5_23
  · exact p2m_unary_gain_5_33
  · exact p2m_unary_gain_5_34
  · exact p2m_unary_gain_5_35
  · exact p2m_unary_gain_5_36
  · exact p2m_unary_gain_5_37
  · exact p2m_unary_gain_5_44
  · exact p2m_unary_gain_5_45
  · exact p2m_unary_gain_5_55
  · exact p2m_unary_gain_5_56
  · exact p2m_unary_gain_5_66
  · exact p2m_unary_gain_5_67
  · exact p2m_unary_gain_5_77
  · exact p2m_unary_gain_5_88
  · exact p2m_unary_gain_5_89
  · exact p2m_unary_gain_5_99

private theorem p2m_unary_loss_0_0 : unaryLossCert 0 0 := by decide +kernel

private theorem p2m_unary_loss_0_1 : unaryLossCert 0 1 := by decide +kernel

private theorem p2m_unary_loss_0_11 : unaryLossCert 0 11 := by decide +kernel

private theorem p2m_unary_loss_0_12 : unaryLossCert 0 12 := by decide +kernel

private theorem p2m_unary_loss_0_22 : unaryLossCert 0 22 := by decide +kernel

private theorem p2m_unary_loss_0_23 : unaryLossCert 0 23 := by decide +kernel

private theorem p2m_unary_loss_0_33 : unaryLossCert 0 33 := by decide +kernel

private theorem p2m_unary_loss_0_34 : unaryLossCert 0 34 := by decide +kernel

private theorem p2m_unary_loss_0_36 : unaryLossCert 0 36 := by decide +kernel

private theorem p2m_unary_loss_0_44 : unaryLossCert 0 44 := by decide +kernel

private theorem p2m_unary_loss_0_45 : unaryLossCert 0 45 := by decide +kernel

private theorem p2m_unary_loss_0_55 : unaryLossCert 0 55 := by decide +kernel

private theorem p2m_unary_loss_0_56 : unaryLossCert 0 56 := by decide +kernel

private theorem p2m_unary_loss_0_66 : unaryLossCert 0 66 := by decide +kernel

private theorem p2m_unary_loss_0_67 : unaryLossCert 0 67 := by decide +kernel

private theorem p2m_unary_loss_0_77 : unaryLossCert 0 77 := by decide +kernel

private theorem p2m_unary_loss_0_78 : unaryLossCert 0 78 := by decide +kernel

private theorem p2m_unary_loss_0_79 : unaryLossCert 0 79 := by decide +kernel

private theorem p2m_unary_loss_0_88 : unaryLossCert 0 88 := by decide +kernel

private theorem p2m_unary_loss_0_89 : unaryLossCert 0 89 := by decide +kernel

private theorem p2m_unary_loss_0_99 : unaryLossCert 0 99 := by decide +kernel

private theorem p2m_unary_lossChecked0 (code : Nat) (h : code ∈ lossCodes 0) :
    unaryLossCert 0 code := by
  simp only [lossCodes, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact p2m_unary_loss_0_0
  · exact p2m_unary_loss_0_1
  · exact p2m_unary_loss_0_11
  · exact p2m_unary_loss_0_12
  · exact p2m_unary_loss_0_22
  · exact p2m_unary_loss_0_23
  · exact p2m_unary_loss_0_33
  · exact p2m_unary_loss_0_34
  · exact p2m_unary_loss_0_36
  · exact p2m_unary_loss_0_44
  · exact p2m_unary_loss_0_45
  · exact p2m_unary_loss_0_55
  · exact p2m_unary_loss_0_56
  · exact p2m_unary_loss_0_66
  · exact p2m_unary_loss_0_67
  · exact p2m_unary_loss_0_77
  · exact p2m_unary_loss_0_78
  · exact p2m_unary_loss_0_79
  · exact p2m_unary_loss_0_88
  · exact p2m_unary_loss_0_89
  · exact p2m_unary_loss_0_99

private theorem p2m_unary_loss_5_0 : unaryLossCert 5 0 := by decide +kernel

private theorem p2m_unary_loss_5_1 : unaryLossCert 5 1 := by decide +kernel

private theorem p2m_unary_loss_5_11 : unaryLossCert 5 11 := by decide +kernel

private theorem p2m_unary_loss_5_12 : unaryLossCert 5 12 := by decide +kernel

private theorem p2m_unary_loss_5_22 : unaryLossCert 5 22 := by decide +kernel

private theorem p2m_unary_loss_5_23 : unaryLossCert 5 23 := by decide +kernel

private theorem p2m_unary_loss_5_33 : unaryLossCert 5 33 := by decide +kernel

private theorem p2m_unary_loss_5_34 : unaryLossCert 5 34 := by decide +kernel

private theorem p2m_unary_loss_5_36 : unaryLossCert 5 36 := by decide +kernel

private theorem p2m_unary_loss_5_44 : unaryLossCert 5 44 := by decide +kernel

private theorem p2m_unary_loss_5_45 : unaryLossCert 5 45 := by decide +kernel

private theorem p2m_unary_loss_5_55 : unaryLossCert 5 55 := by decide +kernel

private theorem p2m_unary_loss_5_56 : unaryLossCert 5 56 := by decide +kernel

private theorem p2m_unary_loss_5_66 : unaryLossCert 5 66 := by decide +kernel

private theorem p2m_unary_loss_5_67 : unaryLossCert 5 67 := by decide +kernel

private theorem p2m_unary_loss_5_77 : unaryLossCert 5 77 := by decide +kernel

private theorem p2m_unary_loss_5_78 : unaryLossCert 5 78 := by decide +kernel

private theorem p2m_unary_loss_5_79 : unaryLossCert 5 79 := by decide +kernel

private theorem p2m_unary_loss_5_88 : unaryLossCert 5 88 := by decide +kernel

private theorem p2m_unary_loss_5_89 : unaryLossCert 5 89 := by decide +kernel

private theorem p2m_unary_loss_5_99 : unaryLossCert 5 99 := by decide +kernel

private theorem p2m_unary_lossChecked5 (code : Nat) (h : code ∈ lossCodes 5) :
    unaryLossCert 5 code := by
  simp only [lossCodes, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact p2m_unary_loss_5_0
  · exact p2m_unary_loss_5_1
  · exact p2m_unary_loss_5_11
  · exact p2m_unary_loss_5_12
  · exact p2m_unary_loss_5_22
  · exact p2m_unary_loss_5_23
  · exact p2m_unary_loss_5_33
  · exact p2m_unary_loss_5_34
  · exact p2m_unary_loss_5_36
  · exact p2m_unary_loss_5_44
  · exact p2m_unary_loss_5_45
  · exact p2m_unary_loss_5_55
  · exact p2m_unary_loss_5_56
  · exact p2m_unary_loss_5_66
  · exact p2m_unary_loss_5_67
  · exact p2m_unary_loss_5_77
  · exact p2m_unary_loss_5_78
  · exact p2m_unary_loss_5_79
  · exact p2m_unary_loss_5_88
  · exact p2m_unary_loss_5_89
  · exact p2m_unary_loss_5_99

private theorem p2m_unary_witness0 : ∀ i j : Fin 10, i ≤ j → unaryWitnessOK 0 i j := by decide +kernel

private theorem p2m_unary_witness5 : ∀ i j : Fin 10, i ≤ j → unaryWitnessOK 5 i j := by decide +kernel

end Lean214.Numeric144

open Lean214.Numeric144 in
theorem solution :
    Lean214.Numeric144.unaryNumericsOK 0 ∧ Lean214.Numeric144.unaryNumericsOK 5 := by
  exact ⟨⟨p2m_unary_gainChecked0, p2m_unary_lossChecked0, p2m_unary_witness0⟩,
         ⟨p2m_unary_gainChecked5, p2m_unary_lossChecked5, p2m_unary_witness5⟩⟩
