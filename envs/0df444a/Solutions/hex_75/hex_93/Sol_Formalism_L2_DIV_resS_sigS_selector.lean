-- Prove2me | solution 1 for Formalism.L2.DIV.resS_sigS_selector
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:00:23.675576+00:00
-- url     : https://prove2.me/submissions/357e5d98-6450-447b-a639-d49a7a2b888c

import Definitions.hex_b8.hex_eb.Def_Formalism_LocalToGlobal_Divisibility_DefGroup
import Definitions.hex_5e.hex_1a.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_LevelSubgroupFiniteAdelicStandard
import Definitions.hex_8e.hex_04.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Stabstd
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_ed.hex_b1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsSpan
import Definitions.hex_26.hex_81.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsApprox
import Definitions.hex_6a.hex_2c.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsEasy
import Definitions.hex_53.hex_7d.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsEquiv
import Definitions.hex_17.hex_37.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Stdform
import Definitions.hex_ab.hex_e5.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsScale
import Definitions.hex_3b.hex_a3.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsDual
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_bd.hex_02.Def_Formalism_LocalRingCardinality_MinkMEqMinkowskiNumber
import Definitions.hex_ff.hex_51.Def_Formalism_LocalToGlobal_Divisibility_DefGroupLemmas
import Theorems.hex_11.hex_29.Thm_Formalism_L2_DIV_resS_sigS_eq_zero_iff
import Theorems.hex_48.hex_b0.Thm_Formalism_L2_DIV_isConjPl_conjPl
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.L2.Herm
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] {n : ℕ}
namespace Formalism.L2.DIV
theorem _root_.solution (hc : CMData F E) {T : Finset (Pl E)} {c : intAf F E}
    (hc1 : ∀ QQ ∈ T, resS F QQ c = 1) (hc2 : ∀ QQ : Pl E, QQ ∉ T → resS F QQ c = 0) :
    (∀ QQ : Pl E, conjPl QQ ∈ T → resS F QQ (sigS hc c) = 1) ∧
      ∀ QQ : Pl E, conjPl QQ ∉ T → resS F QQ (sigS hc c) = 0 := by
  constructor
  · intro QQ hQ
    have h1 : resS F (conjPl QQ) (c - 1) = 0 := by rw [map_sub, hc1 _ hQ, map_one, sub_self]
    have h2 := (resS_sigS_eq_zero_iff hc (isConjPl_conjPl QQ).symm (c - 1)).2 h1
    rwa [map_sub, map_sub, map_one, map_one, sub_eq_zero] at h2
  · exact fun QQ hQ => (resS_sigS_eq_zero_iff hc (isConjPl_conjPl QQ).symm c).2 (hc2 _ hQ)
end Formalism.L2.DIV
