-- Prove2me | solution 1 for GlobalTheory.T.exists_subfamily_unique_repr_of_spanning_of_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T06:31:24.675484+00:00
-- url     : https://prove2.me/submissions/c20fb592-7c0d-465f-9b3f-b03dc0930c95

import Mathlib
import Definitions.hex_e7.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSubfamilyUniqueReprOfSpanningLocalRing
import Definitions.hex_b6.hex_da.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDefect
import Definitions.hex_43.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidChart
import Definitions.hex_12.hex_d1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactificationBis_b38c45fba9756034
import Definitions.hex_bd.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSubfamilyUniqueReprOfSpanningLocalRingStatement
import Theorems.hex_44.hex_e5.Thm_GlobalTheory_exists_subfamily_unique_repr_of_spanning_localRing
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj Matrix TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.KS (rsT pbT C1 IsCoc IsCob)
open GlobalTheory.LogKS (IsField)
open GlobalTheory.RayEv (Ray)
open GlobalTheory.Toroidal GlobalTheory.LogKS GlobalTheory.LogKSChart GlobalTheory.Heat
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsLocalRing R] (M : Type) [AddCommGroup M] [Module R M] (d g : ℕ), Nonempty (Module.Basis (Fin d) R M) → ∀ w : Fin g → M, (∀ u : M, ∃ cf : Fin g → R, u = ∑ a, cf a • w a) → ∃ e : Fin d → Fin g, ∀ u : M, ∃! cf : Fin d → R, u = ∑ a, cf a • w (e a) := by
  first | exact @GlobalTheory.exists_subfamily_unique_repr_of_spanning_localRing | exact GlobalTheory.exists_subfamily_unique_repr_of_spanning_localRing | (intros; apply GlobalTheory.exists_subfamily_unique_repr_of_spanning_localRing <;> assumption)
end _root_.GlobalTheory.T
