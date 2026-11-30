-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.NSet_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:00:12.288806+00:00
-- url     : https://prove2.me/submissions/d92c92a2-66c1-49bf-be5e-9c6472c64729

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
import Theorems.hex_8e.hex_3c.Thm_Formalism_MainNotions_BridgeLemma_Fj_mono
import Theorems.hex_a3.hex_c7.Thm_Formalism_MainNotions_BridgeLemma_Fj_r
import Theorems.hex_99.hex_7f.Thm_Formalism_MainNotions_BridgeLemma_NSet_inv_Fj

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
variable {H : HermSp M V} {r : ℕ}
variable (Fr : FrameD H r)
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution {g : V ≃ₗ[E] V} (hg : g ∈ Fr.NSet) : g⁻¹ ∈ Fr.NSet := by
  refine ⟨fun x y => ?_, NSet_inv_Fj Fr hg, fun v hv => ?_⟩
  · show H.h (g.symm x) (g.symm y) = _
    rw [← hg.1 (g.symm x) (g.symm y), LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  · show g.symm v - v ∈ _
    have hu := hg.2.2 v hv
    have h1 := NSet_inv_Fj Fr hg r le_rfl (g v - v) (by rw [Fj_r]; exact hu)
    have h2 : g.symm (g v - v) ∈ H.X Fr.f := by
      have e : g.symm (g v - v) = (g.symm (g v - v) - (g v - v)) + (g v - v) := by abel
      rw [e]
      refine Submodule.add_mem _ ?_ hu
      rw [← Fj_r]
      exact Fj_mono Fr (Nat.sub_le r 1) h1
    have e : g.symm v - v = -(g.symm (g v - v)) := by
      rw [map_sub, LinearEquiv.symm_apply_apply]; abel
    rw [e]
    exact Submodule.neg_mem _ h2
end Formalism.MainNotions.BridgeLemma
