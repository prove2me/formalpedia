-- Prove2me | solution 1 for GlobalTheory.SW.TensLat.relIndex_tens_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T04:23:32.540223+00:00
-- url     : https://prove2.me/submissions/b78a8963-ec20-4ff3-afba-a3acf858251d

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_21.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_HermitianLattices_TraceFormBilinSeparatingLeftIff
import Definitions.hex_04.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IsLocalizedModuleSubtype
import Definitions.hex_9d.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsCoeEqSpanDetOfIntVecLe
import Definitions.hex_ec.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsSmulMemOfMemSpanFraction
import Definitions.hex_97.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeSelfDualSemicharacterIndex
import Theorems.hex_de.hex_d4.Thm_GlobalTheory_SW_TensLat_tens_eq_comap
import Theorems.hex_c6.hex_41.Thm_GlobalTheory_SW_TensLat_relIndex_tens_right

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical nonZeroDivisors
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.TensLat
noncomputable section
variable {E : Type} [Field E] [NumberField E] {n r : ℕ}
namespace GlobalTheory.SW.TensLat
theorem _root_.solution {B : Lt E r} (hB : B.FG)
    (hBs : Submodule.span E (B : Set (Fin r → E)) = ⊤) {A A' : Lt E n} (hfg : A.FG)
    (hsp : Submodule.span E (A' : Set (Fin n → E)) = ⊤) :
    (tens A' B).relIndex (tens A B) = A'.toAddSubgroup.relIndex A.toAddSubgroup ^ r := by
  rw [tens_eq_comap A, tens_eq_comap A', AddSubgroup.relIndex_comap,
    AddSubgroup.map_comap_eq_self_of_surjective (AddEquiv.surjective _),
    relIndex_tens_right hB hBs hfg hsp]
end GlobalTheory.SW.TensLat
