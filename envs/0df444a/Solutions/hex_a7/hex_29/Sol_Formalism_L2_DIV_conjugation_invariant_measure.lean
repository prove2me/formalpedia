-- Prove2me | solution 1 for Formalism.L2.DIV.conjugation_invariant_measure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-24T14:47:24.600868+00:00
-- url     : https://prove2.me/submissions/c5ae2d69-9a6d-4192-8c23-1cbfa2b26003

import Mathlib
import Definitions.hex_40.hex_51.Def_Formalism_LocalToGlobal_Divisibility_TuplesLemmas
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_ed.hex_b1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsSpan
import Definitions.hex_b2.hex_c7.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityProofs_TuplesP
import Theorems.hex_52.hex_8c.Thm_Formalism_L2_DIV_idele_conjugation_involutive
import Theorems.hex_87.hex_77.Thm_Formalism_L2_DIV_mem_ker_norm_quotient_iff
import Theorems.hex_f0.hex_f7.Thm_Formalism_L2_DIV_fixed_field_is_base

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain TensorProduct Formalism.UG Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.UG.P
open scoped nonZeroDivisors
open Formalism Formalism.L2 Formalism.L2.DIV
namespace Formalism.L2.DIV
theorem _root_.solution : ConjInv := by
  intro F E _ _ _ _ _ L _ σ ξ hσ hξ
  ext1 x
  rw [MonoidHom.comp_apply, MonoidHom.inv_apply, eq_inv_iff_mul_eq_one, ← map_mul]
  have : conjId σ x * x ∈ (h90 σ).ker := by
    rw [mem_ker_norm_quotient_iff, map_mul, idele_conjugation_involutive σ hσ, mul_comm]
  rw [fixed_field_is_base F E σ hσ] at this
  exact hξ this
end Formalism.L2.DIV
