-- Prove2me | solution 1 for Formalism.MainNotions.LatticeGluingRadicals.radical_second_of_determinant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:45:24.836442+00:00
-- url     : https://prove2.me/submissions/2fe13e58-13ac-40f7-8f3f-d5639dd62e74

import Mathlib
import Definitions.hex_42.hex_45.Def_Formalism_GelfandTransference_HadamardGelfand_Hadamard
import Definitions.hex_82.hex_fc.Def_Formalism_FlagUnipotentLattices_SignaturePreservingEntryNorms
import Definitions.hex_4e.hex_c6.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualBasic
import Definitions.hex_ae.hex_d2.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualLattice
import Definitions.hex_e3.hex_58.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualOrthSum
import Definitions.hex_78.hex_6c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IndexBasic
import Definitions.hex_8b.hex_79.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocBasic
import Definitions.hex_d7.hex_ae.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobalAssemblyOfStatements
import Definitions.hex_cd.hex_88.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GluingLemmasAndTheorems
import Definitions.hex_6e.hex_dc.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SignatureConjugationInvariant
import Definitions.hex_95.hex_82.Def_Formalism_SharpRestriction_CuspSpanNormBounds_JExistsNatSmulMemL
import Definitions.hex_09.hex_db.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MExistsNatSmulMem
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Theorems.hex_2a.hex_4d.Thm_Formalism_MainNotions_LatticeGluingRadicals_p_starConj
import Theorems.hex_9b.hex_c7.Thm_Formalism_MainNotions_LatticeGluingRadicals_p_posX
import Theorems.hex_98.hex_cc.Thm_Formalism_MainNotions_LatticeGluingRadicals_a_HNd
import Theorems.hex_41.hex_7f.Thm_Formalism_MainNotions_LatticeGluingRadicals_radical_setting_second_of
import Theorems.hex_5d.hex_f1.Thm_Formalism_MainNotions_LatticeGluingRadicals_radical_positive_definite

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LatticeGluingRadicals
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.MainNotions.LatticeGluingRadicals
theorem _root_.solution (D : D7) (h : RadicalDeterminantIdentity D) : VanishingOnXAndXPlusGluing.HyperplaneRank D := by
  intro u T' Λ F F' F'' β hF hPr hT' hT'' hP hs W hW
  have h0 : 0 < Tu D u := lt_of_lt_of_le (by norm_num) hPr.2.1
  have h0' : 0 < T' := lt_of_lt_of_le (by norm_num) hPr.2.2.2.1
  exact radical_setting_second_of D Λ (gS D) F F' F'' β W (p_starConj D) hF.1 hF.2.1 hP
    (a_HU Λ hF.1 F F' hF.2.2.1.2 hT'.1.2) (a_HNd F F' hT'.2.2)
    (a_HU Λ hF.1 F F'' hF.2.2.1.2 hT''.1.2) (a_HNd F F'' hT''.2.2)
    (p_posX D _ h0 F) (p_posX D _ h0' F'') hW
    (radical_positive_definite D u T' Λ F F' hF hPr hT').1 (radical_positive_definite D u T' Λ F F'' hF hPr hT'').1
    (h u T' Λ F F' F'' β hF hPr hT' hT'' hP hs W hW)
end Formalism.MainNotions.LatticeGluingRadicals
