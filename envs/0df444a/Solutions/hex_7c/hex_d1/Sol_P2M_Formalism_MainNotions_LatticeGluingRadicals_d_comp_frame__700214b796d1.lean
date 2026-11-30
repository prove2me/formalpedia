-- Prove2me | solution 1 for P2M_Formalism_MainNotions_LatticeGluingRadicals_d_comp_frame__700214b796d1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T15:12:45.950756+00:00
-- url     : https://prove2.me/submissions/1fc9eb96-2e28-4efb-b5d4-08bfcce4ea52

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
import Theorems.hex_9c.hex_01.Thm_Formalism_MainNotions_LatticeGluingRadicals_a_frame_castSucc
import Theorems.hex_c3.hex_fe.Thm_Formalism_MainNotions_LatticeGluingRadicals_a_frame_last
import Theorems.hex_96.hex_eb.Thm_P2M_Formalism_MainNotions_LatticeGluingRadicals_d_comp_X__9c4e4f925b53
import Theorems.hex_e0.hex_2b.Thm_Formalism_MainNotions_LatticeGluingRadicals_d_comp_alt_alt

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
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable {T T' : E} {F : LFlag S r T} {F' : LFlag S r T'} {Λ : Submodule (𝓞 E) S.V}
namespace Formalism.MainNotions.LatticeGluingRadicals
theorem _root_.solution (b : Fin (r + 1)) :
    d_Comp F F' (frame F' b) 0 (if b = Fin.last r then 1 else 0) := by
  refine Fin.lastCases ?_ (fun i => ?_) b
  · rw [a_frame_last, if_pos rfl]
    exact d_comp_alt_alt
  · rw [a_frame_castSucc, if_neg (Fin.castSucc_lt_last i).ne]
    exact d_comp_X' (Submodule.subset_span ⟨i, rfl⟩)
end Formalism.MainNotions.LatticeGluingRadicals
