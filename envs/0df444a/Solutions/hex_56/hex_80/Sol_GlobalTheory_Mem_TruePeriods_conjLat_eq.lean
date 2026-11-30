-- Prove2me | solution 1 for GlobalTheory.Mem.TruePeriods.conjLat_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T22:35:26.211857+00:00
-- url     : https://prove2.me/submissions/428482a8-52ce-4bbf-9e24-ff7bf58a53c5

import Mathlib
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_Retie
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EisGEqZeroOfInfinite
import Definitions.hex_ac.hex_72.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ExistsPowPrincipalFractionalIdeal
import Definitions.hex_c8.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaNormUnimodularLattice
import Definitions.hex_46.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemInvMulDifferent
import Definitions.hex_7b.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPeriodPairBaseLat
import Definitions.hex_7a.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeanSquareEvenThetaTwelfthRootInvariant
import Theorems.hex_cf.hex_d4.Thm_GlobalTheory_Mem_TruePeriods_exists_root_of_jLat_eq
import Theorems.hex_18.hex_b9.Thm_GlobalTheory_Mem_TruePeriods_discr_lamOf
import Theorems.hex_e5.hex_df.Thm_GlobalTheory_Mem_TruePeriods_jLat_lamOf
import Theorems.hex_43.hex_3c.Thm_GlobalTheory_Mem_TruePeriods_lamConj_spec
import Theorems.hex_68.hex_22.Thm_GlobalTheory_Mem_Per_Model_conjLat_spec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.Mem.Per GlobalTheory.Glob
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.TruePeriods
variable {D : D7} {δ : ℂ} {M : IntermediateField ℚ ℂ}
namespace GlobalTheory.Mem.TruePeriods
theorem _root_.solution (hF : FieldOK D.host D.what₂.embLL D.embE) (h : IsDiscriminantTwelfthRootOfIdealLattice D D.host.ccK δ)
    (hL : ∀ x, D.what₂.embLL x ∈ M) (hM : DataIn D (tor0 D D.host.ccK δ) M) (ρ : M →ₐ[ℚ] ℂ)
    (s : D.what₂.LL →+* ℂ) (hs : ∀ x, s x = ρ (into D M hL x)) :
    ∃ ζ : ℂ, ζ ^ 12 = 1 ∧ conjLat D.host D.what₂.embLL s =
      (lamConj M ρ (lamOf D D.host.ccK δ)).map (AddMonoidHom.mulLeft ζ) := by
  obtain ⟨c1, a, ha, ha'⟩ := Model.conjLat_spec D.host hF s
  obtain ⟨a2, -, a1⟩ := lamConj_spec (discr_lamOf h) hM.2.1 hM.2.2 ρ
  refine exists_root_of_jLat_eq a1 c1 ?_
  have : into D M hL a = 1728 * (⟨_, hM.2.1⟩ : M) ^ 3 := by
    apply Subtype.ext
    change D.what₂.embLL a = 1728 * g2 (lamOf D D.host.ccK δ) ^ 3
    rw [ha, ← jLat_lamOf h, jLat, discr_lamOf h, div_one]
  rw [← ha', hs, this, jLat, a1, a2, div_one, map_mul, map_pow, map_ofNat]
  rfl
end GlobalTheory.Mem.TruePeriods
