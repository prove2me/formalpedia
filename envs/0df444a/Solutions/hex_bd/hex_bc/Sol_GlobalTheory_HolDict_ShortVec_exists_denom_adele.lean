-- Prove2me | solution 1 for GlobalTheory.HolDict.ShortVec.exists_denom_adele
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T14:57:52.355738+00:00
-- url     : https://prove2.me/submissions/1373cd7d-2b0c-42cd-b696-89b012ff1d75

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_cd.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_UnitaryLatticeDenominatorHeightBoundProof
import Definitions.hex_f7.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NormInfSubmultiplicativeLeAdelicHeight
import Definitions.hex_da.hex_37.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AtPlaceIffEqAtTau
import Definitions.hex_60.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotientHeightLowerBoundShortIsotropicVector
import Theorems.hex_db.hex_98.Thm_GlobalTheory_HolDict_ShortVec_mem_intRing
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_26.hex_ad.Thm_GlobalTheory_SmoothForms_denom_global


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HolDict GlobalTheory.HolDict.ShortVec
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped TensorProduct
variable (F : Type) [Field F] [NumberField F]
variable {F}
namespace GlobalTheory.HolDict.ShortVec
theorem _root_.solution (a : Af F) : ∃ d : ℕ, 0 < d ∧ (d : Af F) * a ∈ intRing F := by
  have hf : (Function.mulSupport fun v => max 1 ‖evalV F v a‖₊).Finite := by
    refine (Filter.eventually_cofinite.1 a.2).subset fun v hv hv' => hv (max_eq_left ?_)
    exact_mod_cast Valued.toNormedField.norm_le_one_iff.2 hv'
  obtain ⟨d, hd, -, h⟩ := GlobalTheory.SmoothForms.denom_global _ (fun v => le_max_left _ _) hf
  refine ⟨d, hd, mem_intRing.2 fun v => ?_⟩
  rw [map_mul, map_natCast]
  exact h v _ (le_max_right _ _)
end GlobalTheory.HolDict.ShortVec
