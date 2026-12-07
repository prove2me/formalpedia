-- Prove2me | solution 1 for GlobalTheory.LocIdealAdele.mem_idealFiniteAdeles_of_locId
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T16:08:17.722475+00:00
-- url     : https://prove2.me/submissions/f3d29e77-f710-4b5d-ab36-00d8c9fe2d4b

import Mathlib
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_8d.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TmulMemLocId
import Definitions.hex_68.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousLogHomIsMultipleOfLogAbs
import Definitions.hex_aa.hex_e5.Def_GroundTheory_GlobalFields_TateThesis_AdeleIdealMeasure
import Definitions.hex_31.hex_87.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUniqueIdeleOfLinearEquivQuotientLocal
import Definitions.hex_5b.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdeleBaseChangeMemIdeal
import Theorems.hex_6d.hex_6b.Thm_GlobalTheory_LocIdealAdele_snd_apply
import Theorems.hex_b9.hex_a1.Thm_GlobalTheory_LocIdealAdele_valued_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped nonZeroDivisors TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.LocIdealAdele
open GroundTheory.Global GroundTheory.Global.AdeleBaseChange
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.LocIdealAdele
theorem _root_.solution : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (𝔞 : FractionalIdeal (𝓞 E)⁰ E) (h𝔞 : 𝔞 ≠ 0) (z : AE F E),
    (∀ v : Pl F, compFin F E v z ∈ GlobalTheory.LocIdeal.locId v 𝔞) →
    (GroundTheory.Global.AdeleBaseChange.adeleTensorAlgEquivLeft F E z).2 ∈ GroundTheory.Global.idealFiniteAdeles (Units.mk0 𝔞 h𝔞) := by
  intro F E _ _ _ _ _ 𝔞 h𝔞 z hz w
  rw [snd_apply]
  exact valued_le h𝔞 w (hz _)
end GlobalTheory.LocIdealAdele
