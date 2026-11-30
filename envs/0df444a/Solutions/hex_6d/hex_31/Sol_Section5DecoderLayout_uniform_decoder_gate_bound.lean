-- Prove2me | solution 1 for Section5DecoderLayout.uniform_decoder_gate_bound
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-11-26T19:58:17.157056+00:00
-- url     : https://prove2.me/submissions/6aa5df00-3646-4c9c-9c96-642e013271da

import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic
import Definitions.hex_dc.hex_78.Def_QAlgorithms_Defs_Circuit
import Definitions.hex_ae.hex_fb.Def_QAlgorithms_Defs_Classical
import Definitions.hex_35.hex_07.Def_QAlgorithms_Defs_Gates
import Definitions.hex_62.hex_f1.Def_QuantumLTF_Example_HermiteModel
import Definitions.hex_73.hex_74.Def_QuantumLTF_Example_qex
import Definitions.hex_6b.hex_66.Def_QuantumLTF_Membership_Supplement_band1D53
import Definitions.hex_c8.hex_04.Def_QuantumLTF_Membership_Supplement_bandKet
import Definitions.hex_0c.hex_22.Def_QuantumLTF_Membership_Supplement_bandWeight
import Definitions.hex_d2.hex_05.Def_QuantumLTF_Membership_Supplement_bitonicTrace54
import Definitions.hex_7c.hex_03.Def_QuantumLTF_Membership_Supplement_hermCoeff
import Definitions.hex_c2.hex_8b.Def_QuantumLTF_Membership_Supplement_lcgSym54ArithV2
import Definitions.hex_94.hex_db.Def_QuantumLTF_Membership_Supplement_projDist
import Definitions.hex_31.hex_5c.Def_QuantumLTF_Membership_Supplement_symBand54
import Definitions.hex_70.hex_63.Def_QuantumLTF_Membership_Supplement_thm410_router_blocks
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Definitions.hex_9f.hex_3c.Def_QuantumLTF_Membership_disagree
import Definitions.hex_ef.hex_a0.Def_QuantumLTF_Membership_flatReg
import Definitions.hex_94.hex_b3.Def_QuantumLTF_Membership_fpVal
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Definitions.hex_2c.hex_49.Def_QuantumLTF_Membership_ltf
import Definitions.hex_6f.hex_de.Def_QuantumLTF_Membership_readFp
import Definitions.hex_47.hex_25.Def_QuantumLTF_Membership_splitReg
import Definitions.hex_de.hex_c2.Def_Section5Verified_Section5DyadicDecoderParameters
import Definitions.hex_50.hex_61.Def_Section5Verified_Section5IntegerDirectionCircuit
import Mathlib
import Theorems.hex_45.hex_33.Thm_Section5DecoderLayout_decoder_gate_bound_polynomial
import Theorems.hex_3d.hex_fc.Thm_section5_decoder_parameters_polynomial
set_option autoImplicit false
namespace Section5DecoderLayout
end Section5DecoderLayout
open Section5DecoderLayout
theorem solution (N : ℕ) (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1) :
    (Section5DecoderLayout.decoderGateBound N (section5_decoder_integer_width (N+1) ε)
      (section5_decoder_fraction_bits (N+1) ε):ℝ) ≤ (10:ℝ)^35*(((N+1:ℕ):ℝ)/ε)^15 := by
  obtain ⟨hk,hf,hb⟩ := section5_decoder_parameters_polynomial (N+1) (by omega) ε hε hε'
  let x := ((N+1:ℕ):ℝ)/ε
  have hn1 : (1:ℝ) ≤ (N+1:ℕ) := by exact_mod_cast (show 1 ≤ N+1 by omega)
  have hnle : ((N+1:ℕ):ℝ) ≤ x := by
    apply (le_div_iff₀ hε).mpr
    nlinarith
  have hx : 1 ≤ x := hn1.trans hnle
  have hx3 : 1 ≤ x^3 := one_le_pow₀ hx
  have hxx : x ≤ x^3 := by simpa only [pow_one] using pow_le_pow_right₀ hx (show 1 ≤ 3 by omega)
  have h23 : x^2 ≤ x^3 := pow_le_pow_right₀ hx (by omega)
  have hP : 1 ≤ 2000002*x^3 := by linarith
  have hnP : ((N+1:ℕ):ℝ) ≤ 2000002*x^3 := by linarith
  have hbP : ((section5_decoder_integer_width (N+1) ε+1:ℕ):ℝ) ≤ 2000002*x^3 := by
    push_cast
    nlinarith
  have hfP : ((section5_decoder_fraction_bits (N+1) ε+2:ℕ):ℝ) ≤ 2000002*x^3 := by
    push_cast
    nlinarith
  have hbound := Section5DecoderLayout.decoder_gate_bound_polynomial N (section5_decoder_integer_width (N+1) ε)
    (section5_decoder_fraction_bits (N+1) ε) (2000002*x^3) hP hnP hbP hfP
  calc
    _ ≤ 500*(2000002*x^3)^5 := hbound
    _ = (500*2000002^5:ℝ)*x^15 := by ring
    _ ≤ (10:ℝ)^35*x^15 := by gcongr; norm_num
