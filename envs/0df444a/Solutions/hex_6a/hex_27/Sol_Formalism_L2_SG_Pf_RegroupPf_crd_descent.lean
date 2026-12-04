-- Prove2me | solution 1 for Formalism.L2.SG.Pf.RegroupPf.crd_descent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T13:19:48.324251+00:00
-- url     : https://prove2.me/submissions/3e6c5d4a-3b5b-4c09-bad8-7b2d303a10f9

import Definitions.hex_42.hex_65.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RegroupPfOrbitAlg
import Definitions.hex_4b.hex_32.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RegroupPfStabN
import Theorems.hex_a0.hex_4e.Thm_P2M_Formalism_L2_SG_Pf_RegroupPf_crd_inj__c110352cda95
import Theorems.hex_49.hex_6d.Thm_Formalism_L2_SG_Pf_crd_smul
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate ENNReal NNReal
open MeasureTheory
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RegroupPf
open Formalism.L2.SG.FoldBound Formalism.L2.SG.PoincareSeriesSquareIntegrable NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermOp
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.TermOp.KExpCut Formalism.L2.SG.Full
open Matrix
open scoped TensorProduct
namespace Formalism.L2.SG.Pf.RegroupPf
theorem _root_.solution {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (v : (VS D).V)
    (hv : X.crd v ∈ Submodule.span X.B.I.E (Set.range X.eR)) :
    v ∈ Submodule.span D.host.E (Set.range X.eX) := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun X.B.I.E).1 hv
  have e : v = ∑ a, X.ιE (c a) • X.eX a := by
    apply crd_inj' X
    rw [← hc]
    change _ = Formalism.L2.SG.Pf.Vanish2.crdHom X (∑ a, X.ιE (c a) • X.eX a)
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    show _ = X.crd (X.ιE (c a) • X.eX a)
    rw [Formalism.L2.SG.Pf.crd_smul X, RingEquiv.symm_apply_apply]
    rfl
  rw [e]
  exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
end Formalism.L2.SG.Pf.RegroupPf
