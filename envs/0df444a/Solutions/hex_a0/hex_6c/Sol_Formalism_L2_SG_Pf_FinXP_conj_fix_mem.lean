-- Prove2me | solution 1 for Formalism.L2.SG.Pf.FinXP.conj_fix_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T20:06:04.92888+00:00
-- url     : https://prove2.me/submissions/806133d7-63f8-4443-b35d-68150d2d5d02

import Mathlib
import Definitions.hex_5b.hex_a0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_TermTieOf
import Definitions.hex_52.hex_13.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_NeatTies
import Definitions.hex_e8.hex_c2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LatSpanLeSpan
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_d0.hex_fe.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_AutLzFinite
import Definitions.hex_bf.hex_d8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_DifferentIdealMapNeBot
import Definitions.hex_35.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_XLeSpanEXLam
import Theorems.hex_3e.hex_b9.Thm_Formalism_L2_SG_Pf_Xflag_le_X
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
import Theorems.hex_86.hex_15.Thm_P2M_Formalism_L2_SG_Pf_mem_orth__87c6f3b26d72
import Theorems.hex_26.hex_53.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_Carry_symm_8d5f0ee26747
import Theorems.hex_4a.hex_22.Thm_P2M_PI_UnitaryGroupMassFormula_ScalRelRepFree_mem_orth__4528501dc737
import Theorems.hex_df.hex_bb.Thm_PI_DCRelEquiv_UnitaryGroupMassFormula_Xflag_le_X
import Theorems.hex_7b.hex_6a.Thm_PI_UnitaryGroupMassFormula_ScalRelRepFree_isom_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.PackageTie2
  Formalism.L2.SG.Full
set_option linter.unusedVariables false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FinXP
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D} {Y : Full X} {u u' : D.what₂.Word}
namespace Formalism.L2.SG.Pf.FinXP
theorem _root_.solution {Λ' : Submodule (𝓞 D.host.E) (VS D).V} {c ν : (VS D).V ≃ₗ[D.host.E] (VS D).V}
    (hc : c ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT) (hg : Formalism.HermitianLatticesTheory.gmap c Λ' = Λ')
    (hX : ∀ x ∈ (X.Fu u').X, c x = x) (hν : ν ∈ NLam Λ' (lf D (X.Fu u'))) :
    c⁻¹ * ν * c ∈ NLam Λ' (lf D (X.Fu u')) := by
  have hXi : ∀ x ∈ (X.Fu u').X, c⁻¹ x = x := fun x hx => by
    show c.symm x = x
    rw [LinearEquiv.symm_apply_eq]; exact (hX x hx).symm
  refine ⟨⟨(Formalism.HermitianLatticesTheory.isom (VS D).hT).mul_mem ((Formalism.HermitianLatticesTheory.isom (VS D).hT).mul_mem
      ((Formalism.HermitianLatticesTheory.isom (VS D).hT).inv_mem hc) hν.1.1) hc, ?_⟩, fun j x hx => ?_, fun x hx => ?_⟩
  · rw [Formalism.L2.SG.Pf.gmap_mul, Formalism.L2.SG.Pf.gmap_mul, hg, hν.1.2, Formalism.L2.SG.Pf.gmap_inv hg]
  · have hxX : x ∈ (X.Fu u').X := Formalism.L2.SG.Pf.Xflag_le_X (lf D (X.Fu u')) _ hx
    have h1 := hν.2.1 j x hx
    have h1X : ν x - x ∈ (X.Fu u').X := Formalism.L2.SG.Pf.Xflag_le_X (lf D (X.Fu u')) _ h1
    have : (c⁻¹ * ν * c) x - x = c⁻¹ (ν x - x) := by
      rw [Formalism.L2.SG.Pf.le_mul_app, Formalism.L2.SG.Pf.le_mul_app, hX x hxX, map_sub, hXi x hxX]
    rw [this, hXi _ h1X]; exact h1
  · have hcx : c x ∈ orth (VS D) (Xsp (lf D (X.Fu u'))) := by
      rw [Formalism.L2.SG.Pf.mem_orth'] at hx ⊢
      intro y hy
      rw [← hX y hy, Formalism.L2.SG.Saturated.isom_apply hc]; exact hx y hy
    have h1 := hν.2.2 (c x) hcx
    have : (c⁻¹ * ν * c) x - x = c⁻¹ (ν (c x) - c x) := by
      rw [Formalism.L2.SG.Pf.le_mul_app, Formalism.L2.SG.Pf.le_mul_app, map_sub]
      congr 1
      show x = c.symm (c x)
      rw [LinearEquiv.symm_apply_apply]
    rw [this, hXi _ h1]; exact h1
end Formalism.L2.SG.Pf.FinXP
