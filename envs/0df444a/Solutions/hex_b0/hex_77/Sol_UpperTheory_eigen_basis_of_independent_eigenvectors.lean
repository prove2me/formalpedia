-- Prove2me | solution 1 for UpperTheory.eigen_basis_of_independent_eigenvectors
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:58:02.511832+00:00
-- url     : https://prove2.me/submissions/e69233f7-8e1d-41f3-bc6b-959205cabe1b

import Mathlib
import Definitions.hex_fd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HtValOnSubset
import Definitions.hex_db.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatDegreeStatementOfDegreeTheorem
import Definitions.hex_48.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameCoord
import Definitions.hex_ce.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_VolMeasureOfAdd
import Definitions.hex_5b.hex_fc.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_NonemptyUnitAt
import Definitions.hex_8a.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorusExt
import Definitions.hex_c9.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StepIdeal
import Definitions.hex_39.hex_de.Def_Development_AutomorphicArithmetic_DivisorFrames_EigenBasisOfIndependentEigenvectors
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_92.hex_44.Thm_GlobalTheory_CompHt_PointOver_act
import Theorems.hex_33.hex_b3.Thm_GlobalTheory_FlatDegreeCompare_Indep_vecMul_eq_zero
import Theorems.hex_ab.hex_1f.Thm_GlobalTheory_FlatDegreeCompare_comb_comb
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_61.hex_0d.Thm_GlobalTheory_ZH_WeightZeroUnit_comb_comb
import Theorems.hex_52.hex_63.Thm_ReciprocityTheory_ChartRestriction_G_FD_OrthonormalPerpBasis_comb_comb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G.Semi NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.CompHt GlobalTheory.FlatCore GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.FlatDegreeCompare
namespace UpperTheory
theorem _root_.solution :
    ∀ (K O : Type) [Field K] [CommRing O] (A : Over (Sp K)) [GrpObj A] [IsCommMonObj A] (act : OAct O A) (χ : O →+* K) (m : ℕ) (x v : Fin m → (epsR K ⟶ A)), EigenvectorLieDegree.IsEigBasis act χ x → (∀ i, EigenvectorLieDegree.IsEigVec act χ (v i)) → Indep v → EigenvectorLieDegree.IsEigBasis act χ v := by
  intro K O _ _ A _ _ act χ m x v hx hv hi
  have tx : ∀ i, IsTangent (x i) := fun i => (hx.1 i).1
  choose T hT _ using fun i => hx.2 (v i) (hv i)
  let T' : Matrix (Fin m) (Fin m) K := T
  have hT' : ∀ i, IsLieComb (T' i) x (v i) := hT
  have hinj : Function.Injective (fun c => Matrix.vecMul c T') := fun c c' h =>
    sub_eq_zero.1 (hi.vecMul_eq_zero tx hT' _ (by rw [Matrix.sub_vecMul]; exact sub_eq_zero.2 h))
  have hu : IsUnit T' := Matrix.vecMul_injective_iff_isUnit.1 hinj
  refine ⟨hv, fun w hw => ?_⟩
  obtain ⟨c, hc, -⟩ := hx.2 w hw
  obtain ⟨c, rfl⟩ := Matrix.vecMul_surjective_iff_isUnit.2 hu c
  have h := (comb_comb tx hT' c w).2 hc
  exact ⟨c, h, fun c' h' => hi.2 _ _ w h' h⟩
end UpperTheory
