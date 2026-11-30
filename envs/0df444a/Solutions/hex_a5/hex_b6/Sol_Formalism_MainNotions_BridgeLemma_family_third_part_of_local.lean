-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.family_third_part_of_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:56:56.138781+00:00
-- url     : https://prove2.me/submissions/b94b599c-b2e9-44f3-afd9-8cdeba75b7aa

import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_7a.hex_0a.Def_Formalism_FlagUnipotentLattices_HalfDeltaL1Bound
import Definitions.hex_d5.hex_fe.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalFunctionIntegrableOfLocal
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData
attribute [instance] CData.hN CData.hI CData.hC CData.sN CData.sI CData.sC CData.sf
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (Cres : ℝ) (n₀ : ℕ) (A Cb C c cb : ℝ) (hc : 0 < c)
    (hcb : 0 < cb) (h : ∀ x (i : Fm.Ix x), TowerRallisLemma (Fm.D x i) Cres n₀ A Cb C c cb) :
    FlatLineDegreeFamilyStatement Fm Cres n₀ A Cb C c cb :=
  fun ha h1 h2 => ⟨hc, hcb, fun x i =>
    h x i ⟨ha.1 x i, ha.2.1 x i, ha.2.2.1 x i, ha.2.2.2.1 x i, ha.2.2.2.2 x i⟩ (h1 x i) (h2 x i)⟩
end Formalism.MainNotions.BridgeLemma
