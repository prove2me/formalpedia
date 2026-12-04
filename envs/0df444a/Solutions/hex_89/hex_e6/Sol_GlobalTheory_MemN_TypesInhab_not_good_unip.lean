-- Prove2me | solution 1 for GlobalTheory.MemN.TypesInhab.not_good_unip
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T10:13:16.995563+00:00
-- url     : https://prove2.me/submissions/9d691d10-72b7-4e5e-b7f7-b1db52556aa7

import Mathlib
import Definitions.hex_e6.hex_50.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GoodChi
import Definitions.hex_c1.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCharpoly
import Definitions.hex_70.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GoodTupleConditionOfIdempotentZero
import Definitions.hex_8c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTameGenAtOfValuationSubring
import Definitions.hex_0f.hex_29.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTypesIdempotentCoefficients
import Theorems.hex_10.hex_72.Thm_GlobalTheory_Mem_GaloisStage_f_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions GlobalTheory.Mem GlobalTheory.MemN NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open GlobalTheory GlobalTheory.MemN GlobalTheory.MemN.TypesInhab
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} {N : NData R H what₂} {A : NAut N}
namespace GlobalTheory.MemN.TypesInhab
theorem _root_.solution (T : NTypes A) : ¬ T.goodTuple (fun _ _ => (X - 1) ^ R.r) := by
  intro h
  haveI : Fact (H.g 0).Prime := ⟨H.g_prime 0⟩
  have hne : Nonempty (N.PlG 0) := by
    rw [← Fintype.card_pos_iff, N.card_PlG]
    exact GaloisStage.f_pos R
  obtain ⟨v⟩ := hne
  have hf : Squarefree ((X - 1 : (ZMod (H.g 0))[X]) ^ R.r) := (h 0).1.2.1 v
  have h1 : IsUnit (X - 1 : (ZMod (H.g 0))[X]) :=
    hf _ (by rw [← sq]; exact pow_dvd_pow _ (GaloisStage.two_le_r R))
  have h2 := natDegree_eq_zero_of_isUnit h1
  have h3 := (GaloisStage.monic_unip (K := ZMod (H.g 0)) 1).2
  rw [pow_one] at h3
  omega
end GlobalTheory.MemN.TypesInhab
