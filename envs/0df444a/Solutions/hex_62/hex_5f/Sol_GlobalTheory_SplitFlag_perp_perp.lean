-- Prove2me | solution 1 for GlobalTheory.SplitFlag.perp_perp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T14:09:43.831984+00:00
-- url     : https://prove2.me/submissions/8697b276-de8d-45ef-a734-45e5ee2cfef5

import Mathlib
import Definitions.hex_16.hex_94.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ConstantTermVanishing
import Definitions.hex_e8.hex_35.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_StandardMaximalParabolic
import Definitions.hex_de.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TotallyIsotropicDimBoundsOddRank
import Definitions.hex_7c.hex_08.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitInclMemExtSubIff
import Theorems.hex_93.hex_1e.Thm_GlobalTheory_SplitFlag_le_perp_perp
import Theorems.hex_bd.hex_01.Thm_GlobalTheory_IsSaturatedSubmodule_eq_of_le_of_finrank_eq
import Theorems.hex_6b.hex_8d.Thm_GlobalTheory_IsoDim_finrank_perp_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SplitFlag
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions GlobalTheory.AdelicU GlobalTheory.Cusp
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (perp extSub coordR act)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
  {V : Formalism.BasicNotions.HSpace E} {v : HeightOneSpectrum (𝓞 F)}
namespace GlobalTheory.SplitFlag
theorem _root_.solution (W : Submodule E V.V) : perp V (perp V W) = W := by
  refine (Submodule.eq_of_le_of_finrank_eq (le_perp_perp W) ?_).symm
  have h1 := GlobalTheory.IsoDim.finrank_perp_add V W
  have h2 := GlobalTheory.IsoDim.finrank_perp_add V (perp V W)
  omega
end GlobalTheory.SplitFlag
