-- Prove2me | solution 1 for CVQKD.VirtualSymmetry.measured_physicalRecovery
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:27:51.571514+00:00
-- url     : https://prove2.me/submissions/e9bcaaca-8db5-41d5-9ab1-7ecc8942e86b

import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_f3.hex_1c.Def_CVQKD_Heterodyne_Bra
import Definitions.hex_62.hex_68.Def_CVQKD_Heterodyne_Density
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
import Definitions.hex_00.hex_f9.Def_CVQKD_Purification_PhysicalRecovery
import Definitions.hex_eb.hex_5c.Def_CVQKD_Purification_PhysicalRecoveryDefinitions
import Definitions.hex_89.hex_a1.Def_CVQKD_Purification_Vectorization
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_a4.hex_eb.Def_CVQKD_TraceClass_Choi
import Definitions.hex_ec.hex_3e.Def_CVQKD_TraceClass_Finite
import Definitions.hex_02.hex_37.Def_CVQKD_TraceClass_Isometry
import Definitions.hex_4c.hex_3b.Def_CVQKD_TraceClass_MatrixInterface
import Definitions.hex_f8.hex_06.Def_CVQKD_TraceClass_OutputAction
import Definitions.hex_64.hex_26.Def_CVQKD_TraceClass_PartialTrace
import Definitions.hex_0c.hex_da.Def_CVQKD_TraceClass_Sandwich
import Definitions.hex_18.hex_68.Def_CVQKD_TraceClass_TraceNormBlocks
import Definitions.hex_7e.hex_7a.Def_CVQKD_VirtualSymmetry_Compression
import Definitions.hex_2d.hex_c3.Def_CVQKD_VirtualSymmetry_MeasuredFiniteBra
import Definitions.hex_ec.hex_85.Def_CVQKD_VirtualSymmetry_MeasuredRecovery
import Theorems.hex_34.hex_63.Thm_CVQKD_Purification_physicalEveEquiv_ket
import Theorems.hex_e5.hex_55.Thm_CVQKD_VirtualSymmetry_crossMap_eveBra_include
import Theorems.hex_c0.hex_bb.Thm_CVQKD_VirtualSymmetry_finiteBra_amplification
import Theorems.hex_9b.hex_a9.Thm_CVQKD_VirtualSymmetry_matrixEquiv_finiteContraction_vecRankOne
import Theorems.hex_5c.hex_01.Thm_CVQKD_VirtualSymmetry_photonCompression_include

noncomputable section

section
/-! The actual ordinary optical measurement intertwines the fixed copy
compression and the constructed physical recovery channel. The untruncated
physical-to-Eve equivalence is used throughout; only the canonical state is
proved to lie in the finite copy image. -/

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder Classical
namespace CVQKD.VirtualSymmetry
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Purification CVQKD.Fock CVQKD.Heterodyne CVQKD.Invariant CVQKD.Operator ContinuousLinearMap
variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- The actual full optical bra of a finitely embedded physical vector is
the fixed cutoff inclusion of the literal contracted canonical-copy vector. -/
private theorem eveBra_physicalEmbed_vec (n K : ℕ) (x : Space (ABModes n))
    (C : Matrix (ABIndex n K) (ABIndex n K) ℂ) :
    eveBra x (physicalEveEquiv n (physicalEmbed n K (vec C))) =
      cutoffInclude (ABModes n) K (contractedVector (fun a : ABIndex n K => x a.val) C) := by
  rw [physicalEmbed_eq_sum, map_sum, map_sum, cutoffInclude_eq_sum]
  simp only [map_smul, physicalPairKet, physicalEveEquiv_ket, eveBra_product,
    smul_smul,
    Fintype.sum_prod_type, vec_apply, contractedVector_apply, Finset.sum_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  rw [mul_comm, ← inner_conj_symm x (occupationKet a.val), occupationKet_inner_vector]

/-- Pointwise measured recovery on finite coordinates, with the actual channel
constructed from the flagged mixed extension. -/
private theorem finiteBra_physicalRecovery (n K : ℕ)
    (ρ : TC (EveSpace (Occupation (ABModes n)) E)) (hρ : ρ.val.IsPositive)
    (e0 : E) (he0 : ‖e0‖ = 1) (x : ABIndex n K → ℂ) :
    physicalRecovery n K ρ e0
      (rankOneTC (contractedVector x (canonicalMatrix (physicalTwirl n K (inputMarginal n K ρ))))
        (contractedVector x (canonicalMatrix (physicalTwirl n K (inputMarginal n K ρ))))) =
      crossMap (finiteBra x) (finiteBra x) (finiteFlagged n K (compressEve K ρ)) := by
  rw [← matrixEquiv_finiteContraction_vecRankOne]
  change ((physicalRecovery n K ρ e0).comp matrixEquiv.toLinearMap) _ = _
  rw [physicalRecovery_matrix, ← finiteBra_amplification]
  have hrec := (flaggedRecovery_spec n K (compressEve K ρ)
    (compressEve_positive K ρ hρ) e0 he0).2.2.2
  exact congrArg (crossMap (finiteBra x) (finiteBra x)) hrec

/-- The fixed compression exactly removes the already-proved canonical copy
inclusion after ordinary full optical measurement. -/
private theorem photonCompression_measured_canonical (n K : ℕ) (x : Space (ABModes n))
    (M : Matrix (ABIndex n K) (ABIndex n K) ℂ) :
    photonCompression (ABModes n) K
      (crossMap (eveBra x) (eveBra x)
        (crossMap (physicalEveEquiv n).toLinearIsometry.toContinuousLinearMap
          (physicalEveEquiv n).toLinearIsometry.toContinuousLinearMap
          (rankOneTC (canonicalVector n K M) (canonicalVector n K M)))) =
      rankOneTC
        (contractedVector (fun a : ABIndex n K => x a.val) (canonicalMatrix (physicalTwirl n K M)))
        (contractedVector (fun a : ABIndex n K => x a.val) (canonicalMatrix (physicalTwirl n K M))) := by
  rw [crossMap_rankOne, crossMap_rankOne]
  change photonCompression (ABModes n) K
    (rankOneTC (eveBra x (physicalEveEquiv n (physicalEmbed n K (vec _))))
      (eveBra x (physicalEveEquiv n (physicalEmbed n K (vec _))))) = _
  rw [eveBra_physicalEmbed_vec]
  let y := contractedVector (fun a : ABIndex n K => x a.val)
    (canonicalMatrix (physicalTwirl n K M))
  have h := photonCompression_include (ABModes n) K (rankOneTC y y)
  rw [crossMap_rankOne] at h
  exact h
end CVQKD.VirtualSymmetry
end

/-! The actual ordinary optical measurement intertwines the fixed copy
compression and the constructed physical recovery channel. The untruncated
physical-to-Eve equivalence is used throughout; only the canonical state is
proved to lie in the finite copy image. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder Classical
open CVQKD
open CVQKD.VirtualSymmetry
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Purification CVQKD.Fock CVQKD.Heterodyne CVQKD.Invariant CVQKD.Operator ContinuousLinearMap
variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem solution (n K : ℕ)
    (ρ : TC (EveSpace (Occupation (ABModes n)) E)) (hρ : ρ.val.IsPositive)
    (hs : sandwich (evePhotonCutoff K) ρ.val = ρ.val) (e0 : E) (he0 : ‖e0‖ = 1)
    (x : Space (ABModes n)) :
    physicalRecovery n K ρ e0
      (photonCompression (ABModes n) K
        (crossMap (eveBra x) (eveBra x)
          (crossMap (physicalEveEquiv n).toLinearIsometry.toContinuousLinearMap
            (physicalEveEquiv n).toLinearIsometry.toContinuousLinearMap
            (rankOneTC (canonicalVector n K (inputMarginal n K ρ))
              (canonicalVector n K (inputMarginal n K ρ)))))) =
      crossMap (eveBra x) (eveBra x) (physicalFlagged n K ρ) := by
  rw [photonCompression_measured_canonical, finiteBra_physicalRecovery n K ρ hρ e0 he0,
    physicalFlagged_eq_include n K ρ hs, crossMap_eveBra_include]
