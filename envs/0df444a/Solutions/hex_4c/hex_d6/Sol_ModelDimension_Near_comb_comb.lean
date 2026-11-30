-- Prove2me | solution 1 for ModelDimension.Near.comb_comb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:09:18.370707+00:00
-- url     : https://prove2.me/submissions/65b46dc8-b2b0-42fb-b18f-6e5154966f5c

import Mathlib
import Definitions.hex_9c.hex_41.Def_Formalism_LocalToGlobal_ProjectiveLattices_VAtVNeBot
import Definitions.hex_af.hex_e7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_LiePush
import Definitions.hex_00.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_OneArc
import Definitions.hex_09.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_LieCombBaseChange
import Definitions.hex_46.hex_99.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_IsEigenvectorIffLieBasisCoordinates
import Definitions.hex_ec.hex_46.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_CombComb
import Theorems.hex_80.hex_f1.Thm_GlobalTheory_Reg_VecEig_epsScale_comb
import Theorems.hex_67.hex_24.Thm_GlobalTheory_Reg_VecEig_epsScale_sum_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ModelDimension ModelDimension.Near
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Chart (dualMapR)
open scoped CategoryTheory.Obj
variable {X X' : Scheme.{0}} {R R' : Type} [CommRing R] [CommRing R']
variable {G : Over X} [GrpObj G] {G' : Over X'} [GrpObj G'] {f : X' ⟶ X} {φ : G'.left ⟶ G.left}
open GlobalTheory.Reg.VecEig GlobalTheory.GrpTangent
variable {A : Over (Sp R)} [GrpObj A] [IsCommMonObj A]
namespace ModelDimension.Near
theorem _root_.solution {n r : ℕ} {v : Fin n → (epsR R ⟶ A)} (hv : ∀ i, IsTangent (v i)) (u : Matrix (Fin n) (Fin r) R)
    (a : Fin r → R) : comb (fun i => comb v fun j => u j i) a = comb v (u.mulVec a) := by
  rw [comb]
  simp only [epsScale_comb]
  simp only [comb, Matrix.mulVec, dotProduct, epsScale_sum_comp (hv _)]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_comm]
end ModelDimension.Near
