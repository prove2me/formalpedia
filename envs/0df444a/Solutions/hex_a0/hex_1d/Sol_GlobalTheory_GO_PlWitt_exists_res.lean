-- Prove2me | solution 1 for GlobalTheory.GO.PlWitt.exists_res
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T23:42:03.431141+00:00
-- url     : https://prove2.me/submissions/1ee8378a-3cbb-45ba-a28b-ba4e0f9b51af

import Mathlib
import Definitions.hex_f4.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GlobSpecOfExists
import Definitions.hex_76.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FractionRingFrobeniusAlgebraMap
import Definitions.hex_53.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsDvrExtensionEmbedding
import Definitions.hex_b5.hex_32.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsFieldsOkEleven
import Definitions.hex_d4.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPlTieOfInertCore
import Theorems.hex_6d.hex_cd.Thm_GlobalTheory_GO_PlWitt_cc_eq_zero
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero



set_option autoImplicit false
open NumberField IsDedekindDomain IsLocalRing Formalism.MainNotions.G Formalism.L2.Col Formalism.BasicNotions
set_option linter.style.haveILetI false
noncomputable section
open GlobalTheory GlobalTheory.GO GlobalTheory.GO.PlWitt
variable {E : Type} [Field E] [NumberField E] (p : ℕ) [hp : Fact p.Prime]
variable {p} {n : ℕ}
variable {Q : HeightOneSpectrum (𝓞 E)} {i : E →+* Qn p n}
variable {O Kf : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf] [IsFractionRing O Kf]
variable {ι : Qn p n →+* Kf} {j : Wn p n →+* O}
omit [IsFractionRing O Kf] [Algebra O Kf]
namespace GlobalTheory.GO.PlWitt
theorem _root_.solution (hO : (p : O) ∈ maximalIdeal O) (j : Wn p n →+* O) :
    ∃ a : GaloisField p n →+* ResidueField O, ∀ x, a (WittVector.constantCoeff x) = residue O (j x) := by
  refine ⟨RingHom.liftOfSurjective _ (WittVector.constantCoeff_surjective p) ⟨(residue O).comp j, fun x hx => ?_⟩,
    fun x => RingHom.liftOfRightInverse_comp_apply _ _ _ _ x⟩
  obtain ⟨y, rfl⟩ := (cc_eq_zero x).1 hx
  rw [RingHom.mem_ker, RingHom.comp_apply, map_mul, map_natCast, residue_eq_zero_iff]
  exact Ideal.mul_mem_right _ _ hO
end GlobalTheory.GO.PlWitt
