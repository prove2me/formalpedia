-- Prove2me | solution 1 for Formalism.MainNotions.LatticeGluingRadicals.lemma_two_exists_lifts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:16:31.999946+00:00
-- url     : https://prove2.me/submissions/33c7079c-a6a9-4304-a9bf-9e349ff38259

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
import Theorems.hex_20.hex_06.Thm_Formalism_MainNotions_LatticeGluingRadicals_double_span_orth_decomposition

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
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
namespace Formalism.MainNotions.LatticeGluingRadicals
theorem _root_.solution (Λ : Submodule (𝓞 E) S.V) (hΛ : Submodule.IsLattice E Λ) {T T' : E}
    (F : LFlag S r T) (F' : LFlag S r T') (hz : F.zt = F.fl.z) (hz' : F'.zt = F'.fl.z)
    (hG : Gval F F' ≠ 0) :
    ∀ al al' : E, ∃ y ∈ Ylift Λ F F', ∃ y' ∈ Ylift' Λ F F', SgRel F F' y y' al al' := by
  intro al al'
  have hU : UUE Λ F F' = U2 F F' := a_HU Λ hΛ F F' hz hz'
  have hzU : F.fl.z ∈ U2 F F' :=
    (le_sup_left : Xplus F ≤ U2 F F') (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
  have hzU' : F'.fl.z ∈ U2 F F' :=
    (le_sup_right : Xplus F' ≤ U2 F F')
      (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
  obtain ⟨p, hp, p', hp', hpp⟩ := double_span_orth_decomposition F F' hG (al • F.fl.z + al' • F'.fl.z)
    (Submodule.add_mem _ (Submodule.smul_mem _ _ hzU) (Submodule.smul_mem _ _ hzU'))
  refine ⟨p, ?_, -p', ?_, 0, Submodule.zero_mem _, 0, Submodule.zero_mem _, ?_⟩
  · unfold Ylift; rw [hU]; exact hp
  · unfold Ylift'; rw [hU]; exact Submodule.neg_mem _ hp'
  · rw [hz, hz', sub_neg_eq_add, ← hpp]; abel
end Formalism.MainNotions.LatticeGluingRadicals
