-- Prove2me | solution 1 for GlobalTheory.T.primitive_lattice_glued_from_intersection
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:00:44.06923+00:00
-- url     : https://prove2.me/submissions/cb0867d2-b872-40b3-8079-3784d9396495

import Mathlib
import Definitions.hex_b4.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PrimitiveLatticeGluedFromIntersection
import Mathlib
import Definitions.hex_c1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemHatIffOfSelfDual
import Definitions.hex_02.hex_83.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PrimitiveLatticeGluedFromIntersectionStatement
import Theorems.hex_f7.hex_6c.Thm_GlobalTheory_AdIsom_Unglue_isLattice_capX_and_exists_glue


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain Matrix
open Formalism.L2.DIV (Pl)
open Formalism.IndefR.Lev (EAf)
open Formalism.IndefR.Datum (IsSelfDualC)
open GlobalTheory.IndefiniteRowSideFullHecke.FlatSpaceComponents GlobalTheory.AdIsom
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (u : D.what₂.Word) (Y X : HSp D) (ι : X.V →ₗ[D.host.E] Y.V) (z : Y.V), IsLine Y X ι z u → ∀ L, IsSDIn Y (flatSp Y X ι z) L → IsPrim Y z L → Submodule.IsLattice D.host.E (capX Y X ι L) ∧ ∃ x₀ : X.V, L = glueLat Y X ι z u (capX Y X ι L) x₀ := by
  first | exact @GlobalTheory.AdIsom.Unglue.isLattice_capX_and_exists_glue | exact GlobalTheory.AdIsom.Unglue.isLattice_capX_and_exists_glue | (intros; apply GlobalTheory.AdIsom.Unglue.isLattice_capX_and_exists_glue <;> assumption)
end _root_.GlobalTheory.T
