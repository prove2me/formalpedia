-- Prove2me | solution 1 for GlobalTheory.CuspRep.UnitTwist.continuous_normPowHom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T15:31:28.135153+00:00
-- url     : https://prove2.me/submissions/c05e37ff-6b68-4200-a1a9-b57885fa580c

import Mathlib
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_fd.hex_15.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHasCentChar
import Definitions.hex_cc.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterUnramifiedAeAndExistsLevel
import Definitions.hex_03.hex_79.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicLocalCompactness_AdeleLC
import Definitions.hex_c4.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspRepUnitaryTwistExists
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host Neutral.B1
open GlobalTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.UnitTwist
namespace GlobalTheory.CuspRep.UnitTwist
theorem _root_.solution (t : ℝ) : Continuous (normPowHom t) := by
  refine Units.isEmbedding_val₀.continuous_iff.2 ?_
  exact Complex.continuous_ofReal.comp ((continuous_norm.comp Units.continuous_val).rpow_const
    fun z => Or.inl (norm_ne_zero_iff.2 z.ne_zero))
end GlobalTheory.CuspRep.UnitTwist
