-- Prove2me | solution 1 for GlobalTheory.InertSkewRescale.exists_exact_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:17:44.839288+00:00
-- url     : https://prove2.me/submissions/7d739adc-49ba-4f0c-b4c7-1a9000c43675

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8d.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAtAlt
import Definitions.hex_21.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocKLeLocU
import Definitions.hex_af.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InvMemDoubleCosetAndComm
import Definitions.hex_50.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueIsConjAt
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Definitions.hex_4b.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetNeZeroOfIsSkew
import Definitions.hex_c5.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationAlgebraMapEqOfInertPlace
import Definitions.hex_96.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSelfDualScaledHermitianInert
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
noncomputable section
open GlobalTheory GlobalTheory.InertSkewRescale
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.InertSkewRescale
theorem _root_.solution (w : HeightOneSpectrum (𝓞 E)) :
    ∃ k : ℕ, differentIdeal ℤ (𝓞 E) ≤ w.asIdeal ^ k ∧ ¬ differentIdeal ℤ (𝓞 E) ≤ w.asIdeal ^ (k + 1) := by
  classical
  obtain ⟨d0, hd0, hd0ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (differentIdeal_ne_bot (A := ℤ) (B := 𝓞 E))
  have hex : ∃ j, ¬ differentIdeal ℤ (𝓞 E) ≤ w.asIdeal ^ j := by
    by_contra hall
    push_neg at hall
    apply hd0ne
    have : d0 ∈ ⨅ i, w.asIdeal ^ i := Submodule.mem_iInf _ |>.2 fun i => hall i hd0
    rwa [Ideal.iInf_pow_eq_bot_of_isDomain w.asIdeal w.isPrime.ne_top, Submodule.mem_bot] at this
  have h0 : Nat.find hex ≠ 0 := fun h => Nat.find_spec hex (by rw [h, pow_zero, Ideal.one_eq_top]; exact le_top)
  refine ⟨Nat.find hex - 1, ?_, ?_⟩
  · exact not_not.1 (Nat.find_min hex (by omega))
  · rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)]; exact Nat.find_spec hex
end GlobalTheory.InertSkewRescale
