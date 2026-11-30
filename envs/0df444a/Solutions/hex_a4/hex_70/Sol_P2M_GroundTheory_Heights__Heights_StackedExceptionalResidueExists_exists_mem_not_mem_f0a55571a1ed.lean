-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_StackedExceptionalResidueExists_exists_mem_not_mem_f0a55571a1ed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:48:30.82602+00:00
-- url     : https://prove2.me/submissions/9b56383c-e5cc-4cd9-a27f-d429670400ab

import Mathlib
import Definitions.hex_e0.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcResidue
import Definitions.hex_d7.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualLatticeModPrime
import Definitions.hex_ea.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcGeoFirst
import Definitions.hex_af.hex_07.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualLatticeIndex
import Definitions.hex_28.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcResidueExists
import Theorems.hex_ad.hex_c2.Thm_P2M_GroundTheory_Heights__Heights_DualEmbBijective_proof_80ddea4cacea
import Theorems.hex_71.hex_6e.Thm_P2M_GroundTheory_Heights__Heights_DualLatticeBasisExists_proof_9a89227d5e7b
import Theorems.hex_3d.hex_49.Thm_P2M_GroundTheory_Heights__Heights_DualStackedDegree_proof_50aef93bcde5
import Theorems.hex_2f.hex_59.Thm_P2M_GroundTheory_Heights__Heights_DualStackedExcGeoFirst_proof_0677421db121
import Theorems.hex_b4.hex_21.Thm_P2M_GroundTheory_Heights__Heights_DualTopLatticeChange_proof_2b8c651b3054
import Theorems.hex_aa.hex_01.Thm_P2M_GroundTheory_Heights__Heights_LinesGenIndexDet_proof_45e3ad0c112c
import Theorems.hex_45.hex_89.Thm_P2M_GroundTheory_Heights__Heights_LinesGenIndexTrans_proof_111d4bda05c6
import Theorems.hex_03.hex_91.Thm_P2M_GroundTheory_Heights__Heights_LinesIdealLatticeFG_proof_67d24ec7f127
import Theorems.hex_78.hex_af.Thm_P2M_GroundTheory_Heights__Heights_LinesIsLattice_proof_02d454bfaf2d
import Theorems.hex_0a.hex_3e.Thm_P2M_GroundTheory_Heights__Heights_LinesLatticeBasis_proof_e1dc639893aa


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open NumberField StackedExceptionalFirstGeometric
noncomputable section
open GroundTheory.Heights₂.Heights.StackedExceptionalResidueExists
variable {K : Type} [Field K] [NumberField K] {i : ℕ} {F F' : HermLattice K i}
namespace GroundTheory.Heights₂.Heights.StackedExceptionalResidueExists
theorem _root_.solution (hlt : F'.lattice < F.lattice) :
    ∃ φc ∈ dualLattice F', φc ∉ dualLattice F := by
  by_contra! h
  have h1 : (dualLattice F).toAddSubgroup.relIndex (dualLattice F').toAddSubgroup = 1 :=
    AddSubgroup.relIndex_eq_one.mpr fun φ hφ => h φ hφ
  rw [DualLatticeIndex.proof K i F F' hlt.le] at h1
  have h2 := AddSubgroup.relIndex_eq_one.mp h1
  exact hlt.not_ge fun x hx => h2 hx
end GroundTheory.Heights₂.Heights.StackedExceptionalResidueExists
