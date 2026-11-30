-- Prove2me | solution 1 for Formalism.MainNotions.LatticeGluingRadicals.h_latDet_sat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:34:54.314199+00:00
-- url     : https://prove2.me/submissions/2b60e0b0-f487-43b7-b674-75d039e2b2df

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
import Theorems.hex_19.hex_44.Thm_Formalism_MainNotions_LatticeGluingRadicals_g_mem_dualIn
import Theorems.hex_7d.hex_38.Thm_Formalism_MainNotions_LatticeGluingRadicals_g_le_span
import Theorems.hex_02.hex_25.Thm_Formalism_MainNotions_LatticeGluingRadicals_h_lidx_sat
import Theorems.hex_bb.hex_88.Thm_Formalism_MainNotions_LatticeGluingRadicals_h_dualIn_sat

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
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module Formalism.HermitianLatticesTheory
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E}
namespace Formalism.MainNotions.LatticeGluingRadicals
theorem _root_.solution {X : Submodule E S.V} (hiso : X ≤ orth S X) {L : Submodule (𝓞 E) S.V}
    (hL : L ≤ toO S (orth S X)) (hd : spanE S L ⊓ X = ⊥) :
    latDet S (L ⊔ toO S X) = latDet S L := by
  show Real.sqrt (genIdx S (dualIn S (L ⊔ toO S X)) (L ⊔ toO S X)) = Real.sqrt (genIdx S (dualIn S L) L)
  rw [h_dualIn_sat hiso hL]
  congr 1
  unfold genIdx genIdxH
  apply finprod_congr
  intro P
  have := P.isPrime
  rw [h_lidx_sat P.asIdeal hd (fun x hx => (g_mem_dualIn.1 hx).2) (g_le_span L)]
end Formalism.MainNotions.LatticeGluingRadicals
