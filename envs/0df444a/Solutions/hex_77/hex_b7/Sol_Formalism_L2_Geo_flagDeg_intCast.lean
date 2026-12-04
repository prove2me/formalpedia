-- Prove2me | solution 1 for Formalism.L2.Geo.flagDeg_intCast
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T14:02:49.581658+00:00
-- url     : https://prove2.me/submissions/54b9cccd-6e73-4632-861a-6c3f04e3d388

import Definitions.hex_a4.hex_54.Def_Formalism_LocalToGlobal_LatticeGeometry_ShimuraSheafOfIndefiniteSubspace
import Definitions.hex_49.hex_c8.Def_Formalism_LocalToGlobal_LatticeGeometry_InhabLoc
import Definitions.hex_f4.hex_60.Def_Formalism_LocalToGlobal_LatticeGeometry_LevPrPrime
import Definitions.hex_d4.hex_53.Def_Formalism_LocalToGlobal_LatticeGeometry_ViewsB
import Definitions.hex_7c.hex_a7.Def_Formalism_LocalRingCardinality_SpanPowerMembership_UnitsPowSurjective
import Definitions.hex_d8.hex_bf.Def_Formalism_LocalRingCardinality_SpanPowerMembership_PlLBridge
import Definitions.hex_3c.hex_4b.Def_Formalism_LocalToGlobal_LatticeGeometry_Inhabited
import Theorems.hex_34.hex_1e.Thm_Formalism_L2_Geo_linRoot_intCast
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions MeasureTheory NumberField IsDedekindDomain Formalism.MainNotions.DIV.Inh Formalism.MainNotions.DIV.Inh.LocalProvisionModel
open Formalism Formalism.L2 Formalism.L2.Geo
variable (D : D7)
variable (ι : Type) [Fintype ι] [DecidableEq ι] (N : ℕ)
namespace Formalism.L2.Geo
theorem _root_.solution (lam : ι → Fin N → ℤ) :
    Formalism.DegreeFormula.flagDeg ι N (fun τ i => (lam τ i : ℝ)) = (flagDegZ ι N lam : ℝ) := by
  rw [Formalism.DegreeFormula.flagDeg, linRoot_intCast, Formalism.DegreeFormula.degFl, flagDegZ, degFlZ]
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← map_pow, MvPolynomial.coeff_map]
  rfl
end Formalism.L2.Geo
