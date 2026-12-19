-- Prove2me | solution 1 for CVQKD.Discrete.canonical_branch
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:30:47.570154+00:00
-- url     : https://prove2.me/submissions/a678bad8-29f2-489c-babe-8a1928007816

import Definitions.hex_f9.hex_9a.Def_CVQKD_Discrete_Recovery_BranchForm
import Definitions.hex_46.hex_ae.Def_CVQKD_Discrete_Recovery_Instrument
import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_f3.hex_1c.Def_CVQKD_Heterodyne_Bra
import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_e6.hex_b8.Def_CVQKD_Purification_CanonicalVector
import Definitions.hex_c2.hex_55.Def_CVQKD_Purification_EveAction
import Definitions.hex_fb.hex_93.Def_CVQKD_Purification_EveCutoff
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_c8.hex_ce.Def_CVQKD_Purification_FiniteEnsemble
import Definitions.hex_52.hex_6f.Def_CVQKD_Purification_FullCopyTensor
import Definitions.hex_73.hex_fd.Def_CVQKD_Purification_OccupationCutoff
import Definitions.hex_8a.hex_51.Def_CVQKD_Purification_PhysicalFlag
import Definitions.hex_eb.hex_5c.Def_CVQKD_Purification_PhysicalRecoveryDefinitions
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_ec.hex_3e.Def_CVQKD_TraceClass_Finite
import Definitions.hex_02.hex_37.Def_CVQKD_TraceClass_Isometry
import Definitions.hex_0c.hex_da.Def_CVQKD_TraceClass_Sandwich
import Definitions.hex_7e.hex_7a.Def_CVQKD_VirtualSymmetry_Compression
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Theorems.hex_54.hex_ed.Thm_CVQKD_Heterodyne_eveBra_covariance
import Theorems.hex_c5.hex_b6.Thm_CVQKD_VirtualSymmetry_eveBra_outputIsometry
import Theorems.hex_9a.hex_e5.Thm_CVQKD_VirtualSymmetry_measured_physicalRecovery

noncomputable section

section
/-! The fixed photon compression and actual physical recovery. A finite
direct sum of Hilbert-space row norms represents the branch probabilities.
Branch outputs themselves are trace-class operators on the original Eve. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Invariant ContinuousLinearMap
namespace CVQKD.Discrete

open CVQKD.TraceClass CVQKD.Operator CVQKD.Resolution InnerProductSpace

variable {H J E : Type*} [Fintype J] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

variable {n K : ℕ}

/-- Pull a tagged output through a general optical bra. This applies also
to discrete label kets, without any covariance property for the labels. -/
private theorem tag_bra_block (i j : J) (x : Space (ABModes n)) (ρ : TC (Joint n E)) :
    block (crossMap (eveBra x) (eveBra x) (fullTag i ρ)) j j =
      if i = j then crossMap (eveBra x) (eveBra x) ρ else 0 := by
  have he : (coord (F := E) j).comp (flagInsertIsometry i).toContinuousLinearMap =
      if i = j then ContinuousLinearMap.id ℂ E else 0 := by
    apply ContinuousLinearMap.ext
    intro z
    change TraceClass.insert i z j = _
    by_cases h : i = j
    · subst i
      simp
    · simp [h, Ne.symm h]
  rw [fullTag, crossMap_comp, eveBra_outputIsometry]
  delta block
  rw [crossMap_comp, ← comp_assoc, he]
  by_cases h : i = j
  · rw [if_pos h, if_pos h]
    rfl
  · rw [if_neg h, if_neg h]
    apply Subtype.ext
    simp [crossMap_val]

private theorem undo_bra (U : ModeUnitary n) (x : Space (ABModes n)) (ρ : TC (Joint n E)) :
    crossMap (eveBra (abAction n U x)) (eveBra (abAction n U x))
      (crossMap (eveABAction n U).toLinearIsometry.toContinuousLinearMap
        (eveABAction n U).toLinearIsometry.toContinuousLinearMap ρ) =
      crossMap (eveBra x) (eveBra x) ρ := by
  rw [crossMap_comp, eveBra_covariance (E := E) n U x]
end CVQKD.Discrete
end

/-! The fixed photon compression and actual physical recovery. A finite
direct sum of Hilbert-space row norms represents the branch probabilities.
Branch outputs themselves are trace-class operators on the original Eve. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Invariant ContinuousLinearMap
open CVQKD
open CVQKD.Discrete
open CVQKD.TraceClass CVQKD.Operator CVQKD.Resolution InnerProductSpace
variable {H J E : Type*} [Fintype J] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {n K : ℕ}
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000

theorem solution (ρ : TC (Joint n E)) (hρ : ρ.val.IsPositive)
    (hs : sandwich (evePhotonCutoff K) ρ.val = ρ.val) (e₀ : E) (he₀ : ‖e₀‖ = 1)
    (j : Flag n K) (x : Space (ABModes n)) :
    branchState (recoveryChannel n K ρ e₀) j
      (eveBra (abAction n ((fixedEnsemble n K).unitary j) x) (canonicalInput n K ρ)) =
      ((fixedEnsemble n K).weight j : ℂ) • crossMap (eveBra x) (eveBra x) ρ := by
  let y := abAction n ((fixedEnsemble n K).unitary j) x
  have he := measured_physicalRecovery n K ρ hρ hs e₀ he₀ y
  rw [crossMap_rankOne, crossMap_rankOne] at he
  change physicalRecovery n K ρ e₀ (photonCompression (ABModes n) K
    (rankOneTC (eveBra y (canonicalInput n K ρ)) (eveBra y (canonicalInput n K ρ)))) =
      crossMap (eveBra y) (eveBra y) (physicalFlagged n K ρ) at he
  unfold branchState recoveryChannel
  rw [LinearMap.comp_apply]
  rw [he, physicalFlagged, map_sum]
  delta block
  rw [map_sum]
  simp only [map_smul]
  change ∑ i, ((fixedEnsemble n K).weight i : ℂ) •
    block (crossMap (eveBra y) (eveBra y) (fullTag i _)) j j = _
  simp_rw [tag_bra_block]
  rw [Finset.sum_eq_single j]
  · unfold y
    rw [if_pos rfl, undo_bra _ x ρ]
  · intro i _ hi
    rw [if_neg hi, smul_zero]
  · simp
