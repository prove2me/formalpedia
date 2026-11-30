-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.modK_unitO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:47:04.261758+00:00
-- url     : https://prove2.me/submissions/d7474959-9fcb-4fdb-a796-ce87d3ee700c

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_c5.hex_d3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ProductLValuesPolynomialBound
import Definitions.hex_ff.hex_4d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonGenericAndKTwoTheorems
import Definitions.hex_51.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalBesselAndTopKernel
import Definitions.hex_e3.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AuxiliaryNormPrimes
import Definitions.hex_16.hex_cc.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AdmissibleBoundsFromSource
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_82.hex_fc.Def_Formalism_FlagUnipotentLattices_SignaturePreservingEntryNorms
import Definitions.hex_61.hex_85.Def_Formalism_FlagUnipotentLattices_ValuationProductBound
import Definitions.hex_78.hex_0a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NormAdditiveCharacterTypePrimeEqOne
import Theorems.hex_88.hex_d6.Thm_Formalism_MainNotions_BridgeLemma_R_eq_O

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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG ValuativeRel
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V]
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (hOK : M.OK) (hs : M.split = none) {x : E} (hx : IsUnitO M x) : M.modK x = 1 := by
  obtain ⟨hx, y, hy, hxy⟩ := hx
  have hR := R_eq_O hs
  have himg : (fun z => x * z) '' (M.R : Set E) = (M.R : Set E) := by
    rw [hR]
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact M.L.O.mul_mem hx hw
    · intro hz
      exact ⟨y * z, M.L.O.mul_mem hy hz, by show x * (y * z) = z; rw [← mul_assoc, hxy, one_mul]⟩
  unfold Model.modK
  rw [himg, hOK.haar.volR]
  rfl
end Formalism.MainNotions.BridgeLemma
