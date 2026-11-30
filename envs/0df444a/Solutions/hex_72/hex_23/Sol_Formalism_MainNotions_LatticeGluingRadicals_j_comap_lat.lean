-- Prove2me | solution 1 for Formalism.MainNotions.LatticeGluingRadicals.j_comap_lat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:05:58.868735+00:00
-- url     : https://prove2.me/submissions/7cd35467-b6ee-4e18-8b77-0df232e45a51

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
import Theorems.hex_15.hex_a5.Thm_Formalism_MainNotions_LatticeGluingRadicals_j_iota_range
import Theorems.hex_71.hex_a5.Thm_Formalism_MainNotions_LatticeGluingRadicals_j_iota_inj
import Theorems.hex_7a.hex_2b.Thm_Formalism_MainNotions_LatticeGluingRadicals_j_span_map
import Theorems.hex_0f.hex_9c.Thm_Formalism_MainNotions_LatticeGluingRadicals_j_map_comap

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
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {e : ℕ}
namespace Formalism.MainNotions.LatticeGluingRadicals
theorem _root_.solution {u : Fin e → S.V} (hu : LinearIndependent E u) {M : Submodule (𝓞 E) S.V} (hM : M.FG)
    (h : spanE S M = Submodule.span E (Set.range u)) : j_Lat (M.comap (j_iotaO u)) := by
  refine ⟨?_, ?_⟩
  · apply Submodule.fg_of_fg_map_injective (j_iotaO u) (j_iota_inj hu)
    rw [j_map_comap h]; exact hM
  · apply Submodule.map_injective_of_injective (j_iota_inj hu)
    rw [← j_span_map, j_map_comap h, h, Submodule.map_top, j_iota_range]
end Formalism.MainNotions.LatticeGluingRadicals
