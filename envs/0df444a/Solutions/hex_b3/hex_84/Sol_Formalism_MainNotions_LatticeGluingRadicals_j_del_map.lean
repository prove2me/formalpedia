-- Prove2me | solution 1 for Formalism.MainNotions.LatticeGluingRadicals.j_del_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:35:42.67825+00:00
-- url     : https://prove2.me/submissions/ef8fa9c7-e8c1-428c-8d02-7b67f7a1f2c2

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
import Theorems.hex_ec.hex_d1.Thm_Formalism_MainNotions_LatticeGluingRadicals_j_exists_basis
import Theorems.hex_af.hex_f6.Thm_Formalism_MainNotions_LatticeGluingRadicals_j_del_eq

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
open NumberField Module
variable {E : Type} [Field E] [NumberField E]
variable {e : ℕ}
namespace Formalism.MainNotions.LatticeGluingRadicals
theorem _root_.solution {A : Submodule (𝓞 E) (Fin e → E)} (hA : j_Lat A) (C : (Fin e → E) ≃ₗ[E] (Fin e → E)) :
    j_del (A.map ((C : (Fin e → E) →ₗ[E] (Fin e → E)).restrictScalars (𝓞 E))) =
      |Algebra.norm ℚ (LinearMap.det (C : (Fin e → E) →ₗ[E] (Fin e → E)))| * j_del A := by
  obtain ⟨a, ha⟩ := j_exists_basis hA
  let Cq : (Fin e → E) ≃ₗ[ℚ] (Fin e → E) := C.restrictScalars ℚ
  have hb : j_IsBasisOf (A.map ((C : (Fin e → E) →ₗ[E] (Fin e → E)).restrictScalars (𝓞 E))) (a.map Cq) := by
    unfold j_IsBasisOf at ha ⊢
    have h1 : Set.range (a.map Cq) = (Cq : (Fin e → E) →+ (Fin e → E)) '' Set.range a := by
      rw [← Set.range_comp]; rfl
    rw [h1, ← AddMonoidHom.map_closure, ← ha]
    rfl
  rw [j_del_eq hb, j_del_eq ha]
  have h2 : ((a.map Cq : Basis _ ℚ (Fin e → E)) : Fin _ → (Fin e → E)) =
      ((C : (Fin e → E) →ₗ[E] (Fin e → E)).restrictScalars ℚ) ∘ a := rfl
  rw [h2, Basis.det_comp, LinearMap.det_restrictScalars, abs_mul]
end Formalism.MainNotions.LatticeGluingRadicals
