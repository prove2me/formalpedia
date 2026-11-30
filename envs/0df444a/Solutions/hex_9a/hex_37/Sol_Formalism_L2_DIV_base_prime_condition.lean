-- Prove2me | solution 1 for Formalism.L2.DIV.base_prime_condition
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-25T17:17:14.426793+00:00
-- url     : https://prove2.me/submissions/bd9b773f-8dfe-4f26-8bee-f324652cb80e

import Mathlib
import Definitions.hex_40.hex_51.Def_Formalism_LocalToGlobal_Divisibility_TuplesLemmas
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_ed.hex_b1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsSpan
import Definitions.hex_b2.hex_c7.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityProofs_TuplesP
import Theorems.hex_d6.hex_7e.Thm_Formalism_L2_DIV_degree_one_places
import Theorems.hex_28.hex_27.Thm_Formalism_L2_DIV_residue_character_exists
import Theorems.hex_55.hex_6f.Thm_Formalism_L2_DIV_residue_character_conj
import Theorems.hex_16.hex_ae.Thm_Formalism_L2_DIV_base_prime_of_quadratic
import Theorems.hex_ba.hex_74.Thm_Formalism_L2_DIV_twist_exists_unit
import Theorems.hex_97.hex_c8.Thm_Formalism_L2_DIV_twist_wild_trivial
import Theorems.hex_30.hex_78.Thm_Formalism_L2_DIV_twist_approximation
import Theorems.hex_3e.hex_7f.Thm_Formalism_L2_DIV_twist_comap
import Theorems.hex_c9.hex_69.Thm_Formalism_L2_DIV_twist_off_support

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
theorem _root_.solution : BasePrime := fun F E _ _ _ _ _ L _ hdeg =>
  base_prime_of_quadratic twist_exists_unit twist_wild_trivial twist_approximation twist_comap twist_off_support residue_character_exists
    residue_character_conj degree_one_places F E hdeg L
end Formalism.L2.DIV
