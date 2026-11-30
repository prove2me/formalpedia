-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot33.tens_td
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:01:43.822135+00:00
-- url     : https://prove2.me/submissions/679e5b65-c6e1-4002-9803-55581167fa10

import Mathlib
import Definitions.hex_66.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_CMFieldLemmas
import Definitions.hex_bc.hex_4c.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_ExistsOpenNormalOrderOf
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_30.hex_02.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_UnitaryKronecker
import Definitions.hex_ca.hex_a9.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_LemmaOneSevenOfFiniteOrder
import Theorems.hex_a1.hex_fc.Thm_Formalism_MainNotions_UnusedSlot33_td_of_inj
import Theorems.hex_17.hex_12.Thm_Formalism_MainNotions_UnusedSlot33_tens_finite

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain TensorProduct
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot33
open Formalism.BasicNotions
variable {F E K : Type} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
  [Field K] [Algebra F K] [TopologicalSpace K] [IsTopologicalRing K]
namespace Formalism.MainNotions.UnusedSlot33
theorem _root_.solution [TotallyDisconnectedSpace K] :
    letI := tensTop (F := F) (E := E) K
    TotallyDisconnectedSpace (E ⊗[F] K) := by
  letI : Algebra K (E ⊗[F] K) := Algebra.TensorProduct.rightAlgebra
  letI := tensTop (F := F) (E := E) K
  haveI : Module.Finite K (E ⊗[F] K) := tens_finite
  haveI : IsModuleTopology K (E ⊗[F] K) := ⟨rfl⟩
  let e := (Module.finBasis K (E ⊗[F] K)).equivFun
  exact td_of_inj e (IsModuleTopology.continuous_of_linearMap e.toLinearMap) e.injective
end Formalism.MainNotions.UnusedSlot33
