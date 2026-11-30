-- Prove2me | solution 1 for MohP3.FormalLocal.two_le_height_Pk
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T22:42:09.76724+00:00
-- url     : https://prove2.me/submissions/e328a81a-36c6-4c0e-8140-b6c5393cc9d9

module
public import Definitions.hex_a7.hex_35.Def_MohP3_Generation
public import Definitions.hex_a8.hex_f0.Def_MohP3_Ara
public import Definitions.hex_d7.hex_a9.Def_MohP3_MvPowerSeriesAux
public import Definitions.hex_da.hex_92.Def_MohP3_HeightLocal
public import Theorems.hex_00.hex_24.Thm_MohP3_FormalLocal_Pk_isPrime
public import Theorems.hex_e7.hex_f2.Thm_MohP3_FormalLocal_Psurfk_isPrime
public import Theorems.hex_70.hex_ea.Thm_MohP3_FormalLocal_Psurfk_lt_Pk
public import Theorems.hex_74.hex_55.Thm_MohP3_FormalLocal_bot_lt_Psurfk

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MvPowerSeries
open MohP3 MohP3.FormalLocal
variable (k : Type*) [Field k] [CharZero k]
namespace MohP3.FormalLocal
theorem _root_.solution : 2 ≤ (Pk k).height := by
  haveI := Pk_isPrime k
  haveI := Psurfk_isPrime k
  haveI : (⊥ : Ideal (Sk k)).IsPrime := Ideal.isPrime_bot
  have h2 : (Psurfk k).height + 1 ≤ (Pk k).height :=
    Ideal.height_add_one_le_of_lt_of_isPrime (Psurfk_lt_Pk k)
  have h1 : (⊥ : Ideal (Sk k)).height + 1 ≤ (Psurfk k).height :=
    Ideal.height_add_one_le_of_lt_of_isPrime (bot_lt_Psurfk k)
  have hbot : (⊥ : Ideal (Sk k)).height = 0 := Ideal.height_bot
  calc (2 : ℕ∞) = (⊥ : Ideal (Sk k)).height + 1 + 1 := by rw [hbot]; rfl
    _ ≤ (Psurfk k).height + 1 := by gcongr
    _ ≤ (Pk k).height := h2
end MohP3.FormalLocal
