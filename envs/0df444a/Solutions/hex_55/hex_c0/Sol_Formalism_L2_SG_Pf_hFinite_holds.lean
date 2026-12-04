-- Prove2me | solution 1 for Formalism.L2.SG.Pf.hFinite_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T10:54:53.831286+00:00
-- url     : https://prove2.me/submissions/e071eb17-7cd5-462e-946a-557eab6cc86e

import Mathlib
import Definitions.hex_67.hex_e8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_IUnfold
import Definitions.hex_fb.hex_c0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HaarOn
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_06.hex_9b.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IndefiniteUnitaryPreservesForm
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_34.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHAlg
import Definitions.hex_72.hex_61.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SCompact
import Theorems.hex_8f.hex_39.Thm_Formalism_L2_SG_Pf_hinf_compact
import Theorems.hex_5a.hex_d2.Thm_Formalism_L2_SG_Pf_haarOnSet_isHaar_inst


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Topology Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open scoped Classical ENNReal
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open Formalism.L2.SG Formalism.L2.SG.PoincareInHH
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
namespace Formalism.L2.SG.Pf
theorem _root_.solution : X.muH u Set.univ < ⊤ := by
  have hc := hinf_compact X u
  obtain ⟨-, hfin, -⟩ := haarOnSet_isHaar_inst X.B.I (Hinf X u) hc.isClosed (X.muH u) (X.muH_haar u)
  have h0 : X.muH u ((Hinf X u : Subgroup X.B.I.Ginf) : Set X.B.I.Ginf)ᶜ = 0 := (X.muH_haar u).2.2.1
  calc X.muH u Set.univ = X.muH u (((Hinf X u : Subgroup X.B.I.Ginf) : Set X.B.I.Ginf) ∪
        ((Hinf X u : Subgroup X.B.I.Ginf) : Set X.B.I.Ginf)ᶜ) := by rw [Set.union_compl_self]
    _ ≤ X.muH u ((Hinf X u : Subgroup X.B.I.Ginf) : Set X.B.I.Ginf) +
        X.muH u ((Hinf X u : Subgroup X.B.I.Ginf) : Set X.B.I.Ginf)ᶜ := measure_union_le _ _
    _ < ⊤ := by rw [h0, add_zero]; exact hfin _ hc
end Formalism.L2.SG.Pf
