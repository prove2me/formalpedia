-- Prove2me | solution 1 for GlobalTheory.TwRat.ratUnitCol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T20:38:18.928341+00:00
-- url     : https://prove2.me/submissions/eaf3c353-52d6-4b57-8309-e9b15fcb570c

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_e5.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_OrthonormalCoordsConjUnitaryStandardForm
import Definitions.hex_8d.hex_35.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsUnitaryAutColumnFieldOfStandardUnitaryMatrStatement
import Definitions.hex_53.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RationalUnitaryOrthonormalCoordsIsColumnIsometry
import Theorems.hex_95.hex_b0.Thm_GlobalTheory_T_exists_unitaryAut_columnField_of_standard_unitary_matrix
import Theorems.hex_da.hex_1b.Thm_GlobalTheory_unitary_conj_orthonormal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.UG Formalism.MainNotions Formalism.L2.Col Formalism.L2.Ker Formalism.L2.DIV Formalism.L2.PairingIndexBounds.F Formalism.MainNotions.G.KAat Formalism.L2.Forms Formalism.MainNotions.G GlobalTheory.TwU GlobalTheory.TwV
noncomputable section
open GlobalTheory GlobalTheory.TwRat
namespace GlobalTheory.TwRat
theorem _root_.solution : UnderTie (fun {D L hT Gi Gl Kc Y cX ex t u μ St} A dtU a =>
    ∀ i (hi : i ≤ D.R.m) (γ : GL (Fin (D.R.N i)) D.host.E), γ ∈ UJ (sigD D : D.host.E →+* D.host.E) (gramN D i hi) →
      ∃ g : UF t.X.E (D.R.N i), seamGL t.seam g.1 = A.crd i hi * γ * (A.crd i hi)⁻¹) := by
  intro D _ _ _ _ _ _ _ _ t u μ St A dtU a hP _ i hi γ hγ
  exact GlobalTheory.T.exists_unitaryAut_columnField_of_standard_unitary_matrix t.seam t.seam_ok (A.crd i hi * γ * (A.crd i hi)⁻¹)
    (GlobalTheory.unitary_conj_orthonormal D _ _ _ (hP.crd_orth i hi) hγ)
end GlobalTheory.TwRat
