-- Prove2me | solution 1 for Formalism.MainNotions.LatticeGluingRadicals.lattice_lemma_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T23:19:31.343636+00:00
-- url     : https://prove2.me/submissions/c9d024db-cfed-41d2-acc8-579edd447cd3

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
import Theorems.hex_ac.hex_fc.Thm_Formalism_MainNotions_LatticeGluingRadicals_lemma_two_unique_pair
import Theorems.hex_9b.hex_4b.Thm_Formalism_MainNotions_LatticeGluingRadicals_lemma_two_lift_difference
import Theorems.hex_bb.hex_3d.Thm_Formalism_MainNotions_LatticeGluingRadicals_lemma_two_exists_lifts
import Theorems.hex_59.hex_d8.Thm_Formalism_MainNotions_LatticeGluingRadicals_lemma_two_of_three_parts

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
theorem _root_.solution (D : D7) : VanishingOnXAndXPlusGluing.Conclusion2 D := by
  intro u T' Λ F F' hF hPr hT
  exact lemma_two_of_three_parts D u T' Λ F F' hF hPr hT
    (lemma_two_unique_pair Λ hF.1 F F' hF.2.2.1.2 hT.1.2 hT.2.2)
    (lemma_two_lift_difference Λ hF.1 F F' hF.2.2.1.2 hT.1.2 hT.2.2)
    (lemma_two_exists_lifts Λ hF.1 F F' hF.2.2.1.2 hT.1.2 hT.2.2)
end Formalism.MainNotions.LatticeGluingRadicals
