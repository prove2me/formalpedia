-- Prove2me | solution 1 for GlobalTheory.PZ.exists_ltData_of_irreducible
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T18:04:32.445406+00:00
-- url     : https://prove2.me/submissions/e37ef818-afdc-4a87-b0f0-3d434e483cda

import Mathlib
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LtSeries
import Definitions.hex_77.hex_08.Def_GroundTheory_LocalFields_LubinTateLimitGalois
import Definitions.hex_2f.hex_ee.Def_GroundTheory_LocalFields_LubinTateUnramified
import Definitions.hex_59.hex_3e.Def_GroundTheory_LocalFields_KroneckerWeber
import Definitions.hex_a9.hex_82.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankInfMaximalUnramified
import Theorems.hex_f6.hex_d7.Thm_GlobalTheory_PZ_LTExists_exists_data
import Theorems.hex_91.hex_88.Thm_GlobalTheory_PZ_LTExists_map_commute
import Theorems.hex_27.hex_12.Thm_GlobalTheory_PZ_LTExists_resCard_eq
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel GroundTheory.LocalField GroundTheory.LocalField.FormalGroup IntermediateField
open GlobalTheory GlobalTheory.PZ
open Formalism.BasicNotions Formalism.BasicNotions.Loc LTExists
attribute [local instance] omRel omTop omExt
namespace GlobalTheory.PZ
theorem _root_.solution (l : ℕ) [Fact l.Prime] (K : FinExt l) (π : ↥(OL K))
    (hπ : Irreducible π) :
    ∃ (χ : ↥(GK K) →* (↥K.1)ˣ) (z : ℕ → Om l), LTData K χ π z := by
  haveI := K.2
  obtain ⟨π, rfl⟩ := (intEquiv K).surjective π
  have hπ' : Irreducible π := (MulEquiv.irreducible_iff (intEquiv K).toMulEquiv).1 hπ
  obtain ⟨χ, z, h0, h1, hz, H⟩ := exists_data (Ω := Om l) hπ'
  refine ⟨(Units.map (𝒪[↥K.1]).subtype.toMonoidHom).comp
    (χ.comp (IntermediateField.fixingSubgroupEquiv K.1).toMonoidHom), z, hπ, h0, h1,
    fun n => by rw [resCard_eq]; exact hz n, fun g => ?_⟩
  obtain ⟨φ, c0, c1, hc, hs⟩ := H (IntermediateField.fixingSubgroupEquiv K.1 g)
  refine ⟨intEquiv K (χ (IntermediateField.fixingSubgroupEquiv K.1 g)), rfl,
    PowerSeries.map (intEquiv K).toRingHom φ, ⟨?_, ?_, ?_⟩, fun n => hs n⟩
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, c0, map_zero]
  · rw [PowerSeries.coeff_map, c1]
    rfl
  · have hq := one_lt_card_residueField' ↥K.1
    have hr : Nat.card 𝓀[↥K.1] = resCard K := (resCard_eq K).symm
    rw [hr] at hc hq
    exact map_commute (intEquiv K).toRingHom π (by omega) φ hc
end GlobalTheory.PZ
