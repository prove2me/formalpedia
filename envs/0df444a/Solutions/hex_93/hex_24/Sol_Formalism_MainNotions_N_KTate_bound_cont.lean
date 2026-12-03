-- Prove2me | solution 1 for Formalism.MainNotions.N.KTate.bound_cont
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T18:48:13.378897+00:00
-- url     : https://prove2.me/submissions/c7601e6f-74c6-4df5-91fa-503b99262ce0

import Definitions.hex_c1.hex_3a.Def_Formalism_AdmissibleDesigns_MemImageOfTensorSum
import Definitions.hex_cd.hex_be.Def_Formalism_AdmissibleDesigns_CohomZeroEquivContinuous
import Definitions.hex_4f.hex_b6.Def_Formalism_SharpRestriction_LevelLetterCocycles_IsobaricMultiplicityOne
import Definitions.hex_ab.hex_30.Def_Formalism_AdmissibleDesigns_EKSymmCont
import Definitions.hex_32.hex_49.Def_Formalism_AdmissibleDesigns_MemIntegralSpanIffImage

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
open Classical Module Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.NG
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.KTate
open Formalism.MainNotions.N.KHf
variable {G : Type} [Group G] [TopologicalSpace G] {Qp LL OL : Type} [Field Qp] [Field LL] [Algebra Qp LL]
  [CommRing OL] [IsDomain OL] [Algebra OL LL] [TopologicalSpace LL] (A : GRep G Qp LL OL)
variable [CompactSpace G]
namespace Formalism.MainNotions.N.KTate
theorem _root_.solution (T : Submodule OL A.V) (hopen : IsOpen (T : Set A.V)) (hdiv : DivT A T) (c : G → A.V)
    (hc : Continuous c) : ∃ a : OL, a ≠ 0 ∧ ∀ g, a • c g ∈ T := by
  obtain ⟨a, ha, h⟩ := bound_compact A T hopen hdiv _ (isCompact_range hc)
  exact ⟨a, ha, fun g => h _ ⟨g, rfl⟩⟩
end Formalism.MainNotions.N.KTate
