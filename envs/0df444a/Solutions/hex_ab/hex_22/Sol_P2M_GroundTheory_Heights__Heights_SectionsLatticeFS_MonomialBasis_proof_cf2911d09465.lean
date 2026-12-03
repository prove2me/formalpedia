-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_MonomialBasis_proof_cf2911d09465
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T02:39:20.240576+00:00
-- url     : https://prove2.me/submissions/c4a6cded-b19c-4fe4-bcb4-1335ee2c29f4

import Mathlib
import Definitions.hex_dc.hex_4e.Def_GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization_Statements
import Definitions.hex_5e.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization_PMonomialBasis
import Theorems.hex_cd.hex_3c.Thm_P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_polySection_congr_dadfbcea007f
import Theorems.hex_b4.hex_78.Thm_P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_monomialBasisGrading_apply_b58eb74d8a12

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
open AlgebraicGeometry GroundTheory.Arith.SchemeCoh
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
open GroundTheory.Heights₂.Heights.SectionsLatticeFS
open ProjScheme
namespace GroundTheory.Heights₂.Heights.SectionsLatticeFS
namespace MonomialBasis
theorem _root_.solution (h : PolySections.Statement.{u}) : MonomialBasis.Statement.{u} := by
  intro A _ N n
  obtain ⟨e, he⟩ := h A N n
  refine ⟨(monomialBasisGrading A N n).map e, fun a => ?_⟩
  rw [Module.Basis.map_apply, he]
  exact polySection_congr _ _ (monomialBasisGrading_apply A N n a)
end MonomialBasis
end GroundTheory.Heights₂.Heights.SectionsLatticeFS
