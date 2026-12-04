-- Prove2me | solution 1 for Formalism.MainNotions.BridgeRowsGenus.row_lattice_cyclic_type
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T22:27:55.073456+00:00
-- url     : https://prove2.me/submissions/d7d7b741-986f-43d1-a16d-f3aeb06d1d29

import Definitions.hex_56.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocSplitType
import Definitions.hex_b9.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_GluingMassOfLiftNumberGenus
import Definitions.hex_a8.hex_1c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocDual
import Definitions.hex_d2.hex_33.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RowsOneGenusOfCyclic
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_8e.hex_2a.Thm_P2M_Formalism_MainNotions_BridgeLemma__dual_orthLattice_quotient_cyclic_baa7eb1c272d
import Theorems.hex_7d.hex_97.Thm_P2M_Formalism_MainNotions_BridgeLemma__orthLattice_isIntegral_of_unimodular_cabfd9cadd00
import Theorems.hex_82.hex_78.Thm_P2M_Formalism_MainNotions_BridgeLemma__orthLattice_isLattice_31b1e6cd27c5


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeRowsGenus
open NumberField Formalism.HermitianLatticesTheory
open Module Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.MainNotions.BridgeLemma₂
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.MainNotions.BridgeRowsGenus
theorem _root_.solution (D : D7) (u : D.what₂.Word) (hT : (Tu D u).Prime)
    (F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)) (he : F0.e = D.sp.hypE) (hz : F0.z = D.zmOf u)
    (Λ : LatV D) (hΛr : IsRowLat D F0 Λ) :
    IsCycT (D.sp.X 0).hT (Tu D u) (L0X D Λ (lf D F0)) := by
  obtain ⟨hΛ, hu, hlift, hconv⟩ := hΛr.2.1
  obtain ⟨w₁, hw₁, hgen, hann⟩ := dual_orthLattice_quotient_cyclic F0 he hz Λ hΛ hu hlift.1 hconv.2 hT.ne_zero
  exact ⟨orthLattice_isLattice F0 he hz Λ hΛ hu, orthLattice_isIntegral_of_unimodular Λ (lf D F0) hu, w₁, hw₁, hgen, hann⟩
end Formalism.MainNotions.BridgeRowsGenus
