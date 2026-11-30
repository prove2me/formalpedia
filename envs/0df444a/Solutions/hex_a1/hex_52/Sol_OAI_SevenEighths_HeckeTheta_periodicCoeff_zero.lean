-- Prove2me | solution 1 for OAI.SevenEighths.HeckeTheta.periodicCoeff_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T19:43:02.791542+00:00
-- url     : https://prove2.me/submissions/321a57b5-8f91-4cae-b9f7-3451573a1977

import Definitions.hex_f5.hex_4e.Def_OAI_NumberTheory_DirichletL_Hecke_Theta
import Definitions.hex_42.hex_c7.Def_OAI_NumberTheory_DirichletL_LatticeSummability
import Definitions.hex_bd.hex_70.Def_OAI_NumberTheory_DirichletL_Hecke_ThetaSeries
import Theorems.hex_4b.hex_48.Thm_OAI_SevenEighths_EisensteinTheta_parityPair_k
import Theorems.hex_72.hex_63.Thm_OAI_SevenEighths_HeckeTheta_pair_k
import Theorems.hex_02.hex_6f.Thm_OAI_SevenEighths_ThetaProduct_rectangularPair_k
attribute [local simp] OAI.SevenEighths.EisensteinTheta.parityPair_k
attribute [local simp] OAI.SevenEighths.HeckeTheta.pair_k
attribute [local simp] OAI.SevenEighths.ThetaProduct.rectangularPair_k



set_option autoImplicit false
open OAI
noncomputable section
open MeasureTheory Set
open scoped BigOperators
open OAI.SevenEighths OAI.SevenEighths.HeckeTheta
open EisensteinTheta LatticeSummability
namespace OAI.SevenEighths.HeckeTheta
theorem _root_.solution {N : ℕ} [NeZero N] (w : Fin N × Fin N → ℂ) :
    periodicCoeff w (0, 0) = w (0, 0) := by
  simp [periodicCoeff, residueEquiv, regroup, Int.divModEquiv, Int.natMod]
end OAI.SevenEighths.HeckeTheta
