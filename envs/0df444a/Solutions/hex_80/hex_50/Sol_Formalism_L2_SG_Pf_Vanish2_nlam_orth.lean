-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Vanish2.nlam_orth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:49:20.676475+00:00
-- url     : https://prove2.me/submissions/f3368ce9-0b07-4ee2-ac60-532b3ff64d45

import Mathlib
import Definitions.hex_3d.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_Vanish
import Definitions.hex_02.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HermitianETransportInvariant
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_c5.hex_b0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_RegUnitary
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RrgCountableField
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_a8.hex_f2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NilradicalLatticeZMemSpan
import Theorems.hex_f9.hex_1e.Thm_Formalism_L2_SG_Pf_Vanish2_hfL_apply
import Theorems.hex_89.hex_ae.Thm_P2M_Formalism_L2_SG_Pf_Vanish2_crd_span__93996d5f270a
import Theorems.hex_dc.hex_34.Thm_Formalism_L2_SG_Pf_Vanish2_orth_of_e
import Theorems.hex_8b.hex_81.Thm_Formalism_L2_SG_Pf_Vanish2_mcrd
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate TensorProduct
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp
open Matrix
set_option linter.dupNamespace false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Vanish2
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D)
variable {u : D.what₂.Word}
variable {Λ : Submodule (𝓞 D.host.E) (VS D).V} {n : (VS D).V ≃ₗ[D.host.E] (VS D).V}
  (hn : n ∈ NLam Λ (lf D (X.Fu u))) {M : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E}
  (h3 : ∀ y, X.crd (n y) = M *ᵥ X.crd y)
include hn h3
namespace Formalism.L2.SG.Pf.Vanish2
theorem _root_.solution (w : Fin X.B.I.n → X.B.I.E)
    (hw : ∀ a, hfL (starRingEnd X.B.I.E) X.B.I.J (X.eR a) w = 0) :
    (M - 1) *ᵥ w ∈ Submodule.span X.B.I.E (Set.range X.eR) := by
  have ho : toV X w ∈ orth (VS D) (Xsp (lf D (X.Fu u))) := by
    refine orth_of_e X fun a => ?_
    have h := iota_hE X (X.eR a) w
    rw [HidaSetting.eR, toV_crd] at h
    rw [← h]
    have : hE X (X.crd (X.eX a)) w = 0 := by
      have := hw a
      rw [hfL_apply] at this
      exact this
    rw [this, map_zero]
  have h1 := hn.2.2 _ ho
  have e : Xsp (lf D (X.Fu u)) = Submodule.span D.host.E (Set.range (X.Fu u).e) := rfl
  rw [e, X.Fu_e] at h1
  have := crd_span' X h1
  rw [← Set.range_comp] at this
  have hw' : w = X.crd (toV X w) := (crd_toV X w).symm
  rw [hw', mcrd X h3]
  exact this
end Formalism.L2.SG.Pf.Vanish2
