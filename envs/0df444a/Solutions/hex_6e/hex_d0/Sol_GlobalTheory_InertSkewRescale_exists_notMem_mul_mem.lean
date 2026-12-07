-- Prove2me | solution 1 for GlobalTheory.InertSkewRescale.exists_notMem_mul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:17:46.18664+00:00
-- url     : https://prove2.me/submissions/aace82f6-a040-4e86-938f-8761e272dd3b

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
open scoped nonZeroDivisors
namespace GlobalTheory.InertSkewRescale
theorem _root_.solution {R : Type} [CommRing R] [IsDedekindDomain R] {P : Ideal R} [P.IsPrime]
    {I J : Ideal R} {k : ℕ} (hJ : J ≤ P ^ k) (hJ' : ¬ J ≤ P ^ (k + 1)) (hI : I ≤ P ^ k) :
    ∃ c ∉ P, ∀ i ∈ I, c * i ∈ J := by
  obtain ⟨A, rfl⟩ := Ideal.dvd_iff_le.2 hJ
  have hA : ¬ A ≤ P := fun h => hJ' (by rw [pow_succ]; exact Ideal.mul_mono_right h)
  obtain ⟨c, hcA, hcP⟩ := Set.not_subset.1 hA
  exact ⟨c, hcP, fun i hi => by rw [mul_comm c i]; exact Ideal.mul_mem_mul (hI hi) hcA⟩
end GlobalTheory.InertSkewRescale
