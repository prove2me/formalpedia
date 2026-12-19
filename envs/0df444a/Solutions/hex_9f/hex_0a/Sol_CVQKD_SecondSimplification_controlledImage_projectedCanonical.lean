-- Prove2me | solution 1 for CVQKD.SecondSimplification.controlledImage_projectedCanonical
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:24:56.920849+00:00
-- url     : https://prove2.me/submissions/d27648b2-abb2-4c39-870d-c2cedd5d2979

import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_62.hex_68.Def_CVQKD_Heterodyne_Density
import Definitions.hex_4e.hex_dd.Def_CVQKD_Parallel_Reconciliation_PrehashReference
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_fb.hex_93.Def_CVQKD_Purification_EveCutoff
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_c8.hex_ce.Def_CVQKD_Purification_FiniteEnsemble
import Definitions.hex_73.hex_fd.Def_CVQKD_Purification_OccupationCutoff
import Definitions.hex_8a.hex_51.Def_CVQKD_Purification_PhysicalFlag
import Definitions.hex_77.hex_33.Def_CVQKD_Purification_PhysicalFlagProperties_GaussExt
import Definitions.hex_2a.hex_da.Def_CVQKD_SecondSimplification_ProjectedRecovery
import Definitions.hex_35.hex_1e.Def_CVQKD_SecondSimplification_ProjectedWitness
import Definitions.hex_28.hex_fa.Def_CVQKD_SecondSimplification_TraceNormIntegration
import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_0c.hex_da.Def_CVQKD_TraceClass_Sandwich
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_73.hex_75.Def_CVQKD_TraceClass_TraceNormBlocks_GaussExt
import Definitions.hex_5c.hex_c9.Def_CVQKD_VirtualSymmetry_ControlledTransport
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_77.hex_2a.Def_CVQKD_VirtualSymmetry_FlagUndo
import Definitions.hex_fc.hex_56.Def_CVQKD_VirtualSymmetry_GaussianReference
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Definitions.hex_d5.hex_f4.Def_CVQKD_VirtualSymmetry_MeasuredRecovery_GaussExt
import Theorems.hex_61.hex_78.Thm_CVQKD_SecondSimplification_projection_acceptedDensity_physicalRecovery
import Theorems.hex_08.hex_db.Thm_CVQKD_VirtualSymmetry_discard_undoClassicalFlag_physicalFlagged

noncomputable section

/-! The globally mass-corrected amplitude witness enters recovery through
actual canonical-copy projection. The reference loses exactly the projected
mass; it is never completed with a fallback or normalised by parameter. -/
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter TopologicalSpace
open scoped ComplexOrder Classical CVQKD.Resolution
open CVQKD
open CVQKD.SecondSimplification
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Components CVQKD.VirtualSymmetry CVQKD.Fock CVQKD.Purification CVQKD.Resolution CVQKD.Operator CVQKD.Heterodyne CVQKD.Invariant CVQKD.Integration CVQKD.Amplitude ContinuousLinearMap
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem solution (n K : ℕ)
    (ρ : TC (EveSpace (Occupation (ABModes n)) E)) (hρ : ρ.val.IsPositive)
    (hs : sandwich (evePhotonCutoff K) ρ.val = ρ.val) (e0 : E) (he0 : ‖e0‖ = 1)
    (A : Set (Outcome n × Outcome n))
    (hA : ∀ (j : Flag n K) z, z ∈ A ↔
      (recordAction n ((fixedEnsemble n K).unitary j)).symm z ∈ A)
    (z : Outcome n × Outcome n) :
    controlledImage n (fixedEnsemble n K).unitary (physicalRecoveryCLM n K ρ hρ hs e0 he0)
      (projectedCanonicalDensity n K A (ofPositive ρ hρ)) z =
        acceptedDensity n A (ofPositive ρ hρ) z := by
  have he : (fun z => physicalRecoveryCLM n K ρ hρ hs e0 he0
      (projectedCanonicalDensity n K A (ofPositive ρ hρ) z)) =
      acceptedDensity n A
        (ofPositive (physicalFlagged n K ρ) (physicalFlagged_positive n K ρ hρ hs)) :=
    funext (projection_acceptedDensity_physicalRecovery n K ρ hρ hs e0 he0 A)
  unfold controlledImage
  rw [he]
  exact discard_undoClassicalFlag_physicalFlagged n K ρ hρ hs A hA z
