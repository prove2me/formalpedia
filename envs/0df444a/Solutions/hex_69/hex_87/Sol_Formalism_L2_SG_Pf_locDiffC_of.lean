-- Prove2me | solution 1 for Formalism.L2.SG.Pf.locDiffC_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T19:05:47.14918+00:00
-- url     : https://prove2.me/submissions/5c2d4454-0588-4856-a582-c0f353fb9f52

import Mathlib
import Definitions.hex_62.hex_1a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalDiscriminantIsUnit
import Definitions.hex_ae.hex_ce.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocalAdditiveCharContinuous
import Definitions.hex_5a.hex_2c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_RingInverseAlgebraMap
import Definitions.hex_d6.hex_ed.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_TrDual
import Definitions.hex_3f.hex_77.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_LGSmall
import Definitions.hex_31.hex_90.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_T2SpaceOfNonarchimedeanLocalField
import Definitions.hex_7c.hex_a8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_DApprox
import Definitions.hex_e4.hex_52.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_LocLatSat
import Definitions.hex_fa.hex_96.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_LocLatEq
import Definitions.hex_ae.hex_d2.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualLattice
import Definitions.hex_25.hex_3e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_DensInertDisplayHolds
import Definitions.hex_be.hex_0d.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_TrDualLoc
import Definitions.hex_ad.hex_ef.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocFacts
import Theorems.hex_98.hex_6e.Thm_Formalism_L2_SG_Pf_LocFacts_isUnit_localConstant
import Theorems.hex_3f.hex_c0.Thm_Formalism_L2_SG_Pf_LocFacts_lf_mem_pow
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_05.hex_74.Thm_PI_CntNotIntW_dualApprox_of
import Theorems.hex_d8.hex_65.Thm_PI_CntNotIntW_dual_lattice_powers
import Theorems.hex_9d.hex_6d.Thm_PI_CntNotIntW_locDiff_of
import Theorems.hex_75.hex_4a.Thm_PI_CntNotIntW_locGen_of
import Theorems.hex_82.hex_2e.Thm_PI_CntNotIntW_small_powers_bound
import Theorems.hex_c0.hex_8d.Thm_PI_CntNotIntW_tensorLiftSurjective
import Theorems.hex_3a.hex_39.Thm_PI_CntNotIntW_trace_dual_lattice


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical BigOperators
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef
  Formalism.L2.SG.Saturated Formalism.L2.SG.TermLoc ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open PI.CntNotIntW
namespace Formalism.L2.SG.Pf
theorem _root_.solution (hDL : DualLoc) (D : D7) (Z : LocDat D) : LocDiffC D Z := by
  intro p a
  have hO : (Z.M p).L.O = (D.s.atP p).O := (Z.agree p).2.2.2.1
  have hexp : (-((D.R.rS : ℤ) - ((a : ℕ) : ℤ))) = -((D.R.rS - a.val : ℕ) : ℤ) := by
    rw [Nat.cast_sub (by omega : a.val ≤ D.R.rS)]
  have hpow : ∀ m : ℕ, (ddS D) ^ (-(m : ℤ)) = (ddS D)⁻¹ ^ m := fun m => by rw [zpow_neg, zpow_natCast, inv_pow]
  have hfr : frFac Z.δ p a = Ring.inverse (LocFacts.cP p Z ^ (D.R.rS - a.val)) := rfl
  rw [hexp, hpow, hfr]
  have hc := LocFacts.isUnit_localConstant p Z
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_span_singleton]
    have hmem := LocFacts.lf_mem_pow p hDL Z (D.R.rS - a.val) x hx
    refine ⟨⟨(D.s.atP p).ιE x * LocFacts.cP p Z ^ (D.R.rS - a.val), by rw [hO]; exact hmem⟩, ?_⟩
    show ((D.s.atP p).ιE x * LocFacts.cP p Z ^ (D.R.rS - a.val)) *
      Ring.inverse (LocFacts.cP p Z ^ (D.R.rS - a.val)) = _
    rw [mul_assoc, Ring.mul_inverse_cancel _ (hc.pow _), mul_one]
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    obtain ⟨x, hx, -, w, hw, hxw⟩ := locGen_of (locDiff_of trace_dual_lattice
      (dualApprox_of small_powers_bound tensorLiftSurjective) small_powers_bound) dual_lattice_powers D Z.δ Z.M Z.agree p (D.R.rS - a.val)
    rw [hpow] at hx
    have e : Ring.inverse (LocFacts.cP p Z ^ (D.R.rS - a.val)) = w * (D.s.atP p).ιE x := hxw
    rw [SetLike.mem_coe, e]
    have hw' : w ∈ (Z.M p).L.O := by rw [hO]; exact hw
    exact Submodule.smul_mem _ (⟨w, hw'⟩ : (Z.M p).L.O) (Submodule.subset_span ⟨x, hx, rfl⟩)
end Formalism.L2.SG.Pf
