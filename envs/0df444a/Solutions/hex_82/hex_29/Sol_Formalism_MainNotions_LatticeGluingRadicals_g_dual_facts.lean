-- Prove2me | solution 1 for Formalism.MainNotions.LatticeGluingRadicals.g_dual_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T13:15:24.862926+00:00
-- url     : https://prove2.me/submissions/e3e1e751-1326-4efc-abaa-0f652e477494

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
import Theorems.hex_f1.hex_4f.Thm_Formalism_MainNotions_LatticeGluingRadicals_g_hU_symm
import Theorems.hex_ac.hex_76.Thm_Formalism_MainNotions_LatticeGluingRadicals_g_hU_nondeg
import Theorems.hex_1c.hex_2c.Thm_Formalism_MainNotions_LatticeGluingRadicals_g_iota_inj
import Theorems.hex_b3.hex_38.Thm_Formalism_MainNotions_LatticeGluingRadicals_g_map_comap
import Theorems.hex_03.hex_a2.Thm_Formalism_MainNotions_LatticeGluingRadicals_g_span_map
import Theorems.hex_7d.hex_38.Thm_Formalism_MainNotions_LatticeGluingRadicals_g_le_span
import Theorems.hex_f4.hex_bd.Thm_Formalism_MainNotions_LatticeGluingRadicals_g_comap_lattice
import Theorems.hex_2a.hex_c4.Thm_Formalism_MainNotions_LatticeGluingRadicals_g_dualIn_eq
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_6d.hex_1a.Thm_Formalism_HermitianLatticesTheory_dualLattice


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
theorem _root_.solution (hst : g_StarInt E) {U : Submodule E S.V} (hU : U ⊓ orth S U = ⊥)
    {M : Submodule (𝓞 E) S.V} (hM : M.FG) (hs : spanE S M = U) :
    (dualIn S M).FG ∧ spanE S (dualIn S M) = U ∧ dualIn S (dualIn S M) = M := by
  have hst' : ∀ r : 𝓞 E, star (algebraMap (𝓞 E) E r) ∈ Set.range (algebraMap (𝓞 E) E) := by
    intro r
    obtain ⟨o', ho'⟩ := hst r
    exact ⟨o', ho'⟩
  obtain ⟨hlat, hdd, -⟩ := Formalism.HermitianLatticesTheory.dualLattice (𝓞 E) E U (g_hU S U) (g_hU_symm U) (g_hU_nondeg U hU) hst'
    (M.comap (g_iota U)) (g_comap_lattice hM hs)
  have hle : M ≤ toO S U := hs ▸ g_le_span M
  have e1 := g_dualIn_eq (S := S) hs
  have s1 : spanE S (dualIn S M) = U := by
    rw [e1, g_span_map, hlat.span_eq_top, Submodule.map_top, Submodule.range_subtype]
  refine ⟨?_, s1, ?_⟩
  · rw [e1]; exact hlat.fg.map _
  · rw [g_dualIn_eq (S := S) s1, e1, Submodule.comap_map_eq_of_injective (g_iota_inj U), hdd, g_map_comap hle]
end Formalism.MainNotions.LatticeGluingRadicals
