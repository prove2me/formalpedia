-- Prove2me | solution 1 for CVQKD.SecondSimplification.projection_acceptedDensity_physicalRecovery
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:23:27.124663+00:00
-- url     : https://prove2.me/submissions/3afc6ce2-8b23-4fdf-bad7-498aee7ea192

import Definitions.hex_78.hex_08.Def_CVQKD_Amplitude_CanonicalLifting
import Definitions.hex_d0.hex_f5.Def_CVQKD_Channels_Normal
import Definitions.hex_d2.hex_40.Def_CVQKD_Channels_Normal_GaussExt
import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_f3.hex_1c.Def_CVQKD_Heterodyne_Bra
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent
import Definitions.hex_0c.hex_aa.Def_CVQKD_Heterodyne_Covariance
import Definitions.hex_62.hex_68.Def_CVQKD_Heterodyne_Density
import Definitions.hex_24.hex_18.Def_CVQKD_Heterodyne_Density_GaussExt
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_e6.hex_b8.Def_CVQKD_Purification_CanonicalVector
import Definitions.hex_fb.hex_93.Def_CVQKD_Purification_EveCutoff
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_c8.hex_ce.Def_CVQKD_Purification_FiniteEnsemble
import Definitions.hex_c9.hex_36.Def_CVQKD_Purification_Flagged
import Definitions.hex_52.hex_6f.Def_CVQKD_Purification_FullCopyTensor
import Definitions.hex_73.hex_fd.Def_CVQKD_Purification_OccupationCutoff
import Definitions.hex_97.hex_09.Def_CVQKD_Purification_PhysicalEmbedding
import Definitions.hex_8a.hex_51.Def_CVQKD_Purification_PhysicalFlag
import Definitions.hex_a9.hex_32.Def_CVQKD_Purification_PhysicalFlagProperties
import Definitions.hex_77.hex_33.Def_CVQKD_Purification_PhysicalFlagProperties_GaussExt
import Definitions.hex_eb.hex_5c.Def_CVQKD_Purification_PhysicalRecoveryDefinitions
import Definitions.hex_89.hex_a1.Def_CVQKD_Purification_Vectorization
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Definitions.hex_2a.hex_da.Def_CVQKD_SecondSimplification_ProjectedRecovery
import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_ec.hex_3e.Def_CVQKD_TraceClass_Finite
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_02.hex_37.Def_CVQKD_TraceClass_Isometry
import Definitions.hex_4c.hex_3b.Def_CVQKD_TraceClass_MatrixInterface
import Definitions.hex_f8.hex_06.Def_CVQKD_TraceClass_OutputAction
import Definitions.hex_0c.hex_da.Def_CVQKD_TraceClass_Sandwich
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Definitions.hex_18.hex_68.Def_CVQKD_TraceClass_TraceNormBlocks
import Definitions.hex_73.hex_75.Def_CVQKD_TraceClass_TraceNormBlocks_GaussExt
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap
import Definitions.hex_5c.hex_c9.Def_CVQKD_VirtualSymmetry_ControlledTransport
import Definitions.hex_fc.hex_ea.Def_CVQKD_VirtualSymmetry_ControlledTransportMarginal
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_77.hex_2a.Def_CVQKD_VirtualSymmetry_FlagUndo
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Definitions.hex_2d.hex_c3.Def_CVQKD_VirtualSymmetry_MeasuredFiniteBra
import Definitions.hex_ec.hex_85.Def_CVQKD_VirtualSymmetry_MeasuredRecovery
import Definitions.hex_d5.hex_f4.Def_CVQKD_VirtualSymmetry_MeasuredRecovery_GaussExt
import Theorems.hex_e5.hex_55.Thm_CVQKD_VirtualSymmetry_crossMap_eveBra_include
import Theorems.hex_58.hex_4f.Thm_CVQKD_VirtualSymmetry_eveBra_physicalEmbed_vec
import Theorems.hex_fc.hex_63.Thm_CVQKD_VirtualSymmetry_finiteBra_physicalRecovery

noncomputable section

section
/-! Full-copy auxiliary recovery by projection followed by the existing finite
recovery. The full-copy vacuum fallback is absent. The finite recovery's
internal support-complement fallback and input-first transpose convention remain. -/

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder Classical CVQKD.Resolution
open MeasureTheory
namespace CVQKD.SecondSimplification
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Purification CVQKD.Fock CVQKD.Heterodyne CVQKD.Invariant CVQKD.Operator CVQKD.Amplitude CVQKD.VirtualSymmetry CVQKD.Channels ContinuousLinearMap
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The fixed compression exactly removes the already-proved canonical copy
inclusion after ordinary full optical measurement. -/
private theorem projection_measured_canonical (n K : ℕ) (x : Space (ABModes n))
    (M : Matrix (ABIndex n K) (ABIndex n K) ℂ) :
    crossMap (cutoffInclude (ABModes n) K).toContinuousLinearMap.adjoint
      (cutoffInclude (ABModes n) K).toContinuousLinearMap.adjoint
      (crossMap (eveBra x) (eveBra x)
        (crossMap (physicalEveEquiv n).toLinearIsometry.toContinuousLinearMap
          (physicalEveEquiv n).toLinearIsometry.toContinuousLinearMap
          (rankOneTC (canonicalVector n K M) (canonicalVector n K M)))) =
      rankOneTC
        (contractedVector (fun a : ABIndex n K => x a.val) (canonicalMatrix (physicalTwirl n K M)))
        (contractedVector (fun a : ABIndex n K => x a.val) (canonicalMatrix (physicalTwirl n K M))) := by
  rw [crossMap_rankOne, crossMap_rankOne]
  change crossMap (cutoffInclude (ABModes n) K).toContinuousLinearMap.adjoint
      (cutoffInclude (ABModes n) K).toContinuousLinearMap.adjoint
    (rankOneTC (eveBra x (physicalEveEquiv n (physicalEmbed n K (CVQKD.Purification.vec _))))
      (eveBra x (physicalEveEquiv n (physicalEmbed n K (CVQKD.Purification.vec _))))) = _
  rw [eveBra_physicalEmbed_vec]
  let y := contractedVector (fun a : ABIndex n K => x a.val)
    (canonicalMatrix (physicalTwirl n K M))
  rw [crossMap_rankOne]
  have hi : (cutoffInclude (ABModes n) K).toContinuousLinearMap.adjoint
      (cutoffInclude (ABModes n) K y) = y := by
    change ((cutoffInclude (ABModes n) K).toContinuousLinearMap.adjoint ∘L
      (cutoffInclude (ABModes n) K).toContinuousLinearMap) y = y
    rw [LinearIsometry.adjoint_comp_self]
    rfl
  rw [hi]

/-- Equality of the actual full retained bra outputs before the common
ordinary heterodyne density factor is applied. -/
private theorem projection_measured_physicalRecovery (n K : ℕ)
    (ρ : TC (EveSpace (Occupation (ABModes n)) E)) (hρ : ρ.val.IsPositive)
    (hs : sandwich (evePhotonCutoff K) ρ.val = ρ.val) (e0 : E) (he0 : ‖e0‖ = 1)
    (x : Space (ABModes n)) :
    physicalRecovery n K ρ e0
      (crossMap (cutoffInclude (ABModes n) K).toContinuousLinearMap.adjoint
      (cutoffInclude (ABModes n) K).toContinuousLinearMap.adjoint
        (crossMap (eveBra x) (eveBra x)
          (crossMap (physicalEveEquiv n).toLinearIsometry.toContinuousLinearMap
            (physicalEveEquiv n).toLinearIsometry.toContinuousLinearMap
            (rankOneTC (canonicalVector n K (inputMarginal n K ρ))
              (canonicalVector n K (inputMarginal n K ρ)))))) =
      crossMap (eveBra x) (eveBra x) (physicalFlagged n K ρ) := by
  rw [projection_measured_canonical, finiteBra_physicalRecovery n K ρ hρ e0 he0,
    physicalFlagged_eq_include n K ρ hs, crossMap_eveBra_include]
end CVQKD.SecondSimplification
end

/-! Full-copy auxiliary recovery by projection followed by the existing finite
recovery. The full-copy vacuum fallback is absent. The finite recovery's
internal support-complement fallback and input-first transpose convention remain. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder Classical CVQKD.Resolution
open MeasureTheory
open CVQKD
open CVQKD.SecondSimplification
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Purification CVQKD.Fock CVQKD.Heterodyne CVQKD.Invariant CVQKD.Operator CVQKD.Amplitude CVQKD.VirtualSymmetry CVQKD.Channels ContinuousLinearMap
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem solution (n K : ℕ)
    (ρ : TC (EveSpace (Occupation (ABModes n)) E)) (hρ : ρ.val.IsPositive)
    (hs : sandwich (evePhotonCutoff K) ρ.val = ρ.val) (e0 : E) (he0 : ‖e0‖ = 1)
    (A : Set (Outcome n × Outcome n)) (z : Outcome n × Outcome n) :
    physicalRecoveryCLM n K ρ hρ hs e0 he0
      (copyProjectionCLM n K
        (acceptedDensity n A (physicalToEve n
          (rankOneHermitian (canonicalVector n K (inputMarginal n K ρ)))) z)) =
      acceptedDensity n A (ofPositive (physicalFlagged n K ρ)
        (physicalFlagged_positive n K ρ hρ hs)) z := by
  by_cases hz : z ∈ A
  · simp only [acceptedDensity, Set.indicator_of_mem hz, rawDensity, map_smul]
    congr 1
    apply operator_injective
    have h := projection_measured_physicalRecovery n K ρ hρ hs e0 he0
      (opticalCoherent (recordAmplitude n z.1 z.2))
    exact congrArg (fun T => T.val) h
  · simp only [acceptedDensity, Set.indicator_of_notMem hz, map_zero]
