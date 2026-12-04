-- Prove2me | solution 1 for Formalism.L2.G.Pend.lenLat_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T00:19:44.637727+00:00
-- url     : https://prove2.me/submissions/b586c7f9-6f9a-4587-b96f-7c44065848f2

import Definitions.hex_76.hex_c7.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DelEquiv
import Definitions.hex_e1.hex_6e.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_WittFractionAlgebraCp
import Definitions.hex_5a.hex_71.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceRepresentativesTrivial
import Theorems.hex_7e.hex_8d.Thm_Formalism_L2_G_Pend_ordP_mul
import Theorems.hex_18.hex_de.Thm_Formalism_L2_G_Pend_colSpan_mul
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_d4.hex_45.Thm_Formalism_L2_G_Pend_lenLat_colSpan
import Theorems.hex_bc.hex_9a.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Rep_mul
import Theorems.hex_50.hex_bb.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Rep_ne_zero
import Theorems.hex_de.hex_ec.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vEqK_ne_zero
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
variable {W Qq : Type} [CommRing W] [Field Qq] [Algebra W Qq]
namespace Formalism.L2.G.Pend
theorem _root_.solution [IsDomain W] [IsDiscreteValuationRing W] [IsFractionRing W Qq] {p : ℕ} (hp : Irreducible (p : W))
    {k : ℕ} (A : GL (Fin k) Qq) {L : Submodule W (Fin k → Qq)} (hL : IsLattice W L) :
    lenLat W p (L.map ((Matrix.mulVecLin (A : Matrix (Fin k) (Fin k) Qq)).restrictScalars W)) =
      lenLat W p L - ordP W p (A : Matrix (Fin k) (Fin k) Qq).det := by
  obtain ⟨g, hg, rfl⟩ := hL
  have hA : IsUnit (A : Matrix (Fin k) (Fin k) Qq).det := (Matrix.isUnit_iff_isUnit_det _).1 A.isUnit
  rw [colSpan_mul, lenLat_colSpan hp _ (by rw [Matrix.det_mul]; exact hA.mul hg), lenLat_colSpan hp g hg,
    Matrix.det_mul, ordP_mul hp hA.ne_zero hg.ne_zero]
  ring
end Formalism.L2.G.Pend
