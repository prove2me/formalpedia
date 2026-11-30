-- Prove2me | solution 1 for Formalism.MainNotions.LatticeGluingRadicals.d_place_real
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:15:18.888761+00:00
-- url     : https://prove2.me/submissions/24831c4e-5e14-4453-a096-4c18f89759cf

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
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.MainNotions.LatticeGluingRadicals
theorem _root_.solution (T T' p q C' S' C'' S'' A1 A2 : ℝ) (hT : 0 < T) (hT' : 0 < T')
    (hC' : 0 ≤ C') (hS' : 0 ≤ S') (hC'' : 0 ≤ C'') (hS'' : 0 ≤ S'') (hA1 : 0 ≤ A1) (hA2 : 0 ≤ A2)
    (hp : p = T * C' ^ 2) (hq : q = T * S' ^ 2) (h1 : T' * A1 ^ 2 = S'' ^ 2 * p)
    (h2 : T' * A2 ^ 2 = C'' ^ 2 * q) :
    T' * (A1 + A2) ^ 2 / T = (C' * S'' + S' * C'') ^ 2 := by
  subst hp hq
  have hsq : (T' * A1 * A2) ^ 2 = (T * (S'' * C') * (C'' * S')) ^ 2 := by
    linear_combination (T' * A2 ^ 2) * h1 + (S'' ^ 2 * (T * C' ^ 2)) * h2
  have hx : T' * A1 * A2 = T * (S'' * C') * (C'' * S') :=
    (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).1 hsq
  rw [div_eq_iff hT.ne']
  linear_combination h1 + h2 + 2 * hx
end Formalism.MainNotions.LatticeGluingRadicals
