-- Prove2me | solution 1 for GlobalTheory.PtExt.HodgeOrth.fv_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T13:17:56.196239+00:00
-- url     : https://prove2.me/submissions/893b0c2b-737d-440d-93e3-b89e970a8e96

import Mathlib
import Definitions.hex_82.hex_27.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PtAlgSpOver
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_57.hex_6a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PoincareDeRhamDuality_77844eca5689d026
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_42.hex_c5.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrystallinePull2SumCup_58eb8b9f79a66057
import Definitions.hex_2a.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystallineCocycleOnPointsIsCocycleAndEvalEq
import Definitions.hex_6f.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemHodgeFiltrationIffPointwiseCoboundary
import Definitions.hex_9b.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPointwiseCochainCoboundaryEqChernCocycleAlStatement
import Definitions.hex_a2.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CupPullbackCocyclesPointValueStatement
import Definitions.hex_f8.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystallineCocycleOnTrivialThickeningsAdditiveLiStatement
import Definitions.hex_83.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoboundaryOfMemHodgeFiltrationStatement
import Definitions.hex_c3.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeFiltrationsOrthogonalLineBundlePairingProdu
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_84.hex_28.Thm_GlobalTheory_SS_Smoothening_Cov_empty
import Theorems.hex_c2.hex_d2.Thm_GlobalTheory_T_crystallineCocycleOnTrivialThickenings_additive_linear
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap epsR IsTangent IsGrpPullback)
open ReciprocityTheory.ChartRestriction.G.Semi (IsAbelianScheme LB)
open GlobalTheory GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.PDiv GlobalTheory.PtExt
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PtExt GlobalTheory.PtExt.HodgeOrth
namespace GlobalTheory.PtExt.HodgeOrth
theorem _root_.solution {R : Type} [CommRing R] {X : Over (Sp R)} {J : Type} (s : Finset J) (c : J → R)
    (α : J → Z1 (O (dp0 R) (X.hom ≫ 𝟙 _))) (D : Type) [CommRing D] [Algebra R D] (D' : Type) [CommRing D']
    [Algebra R D'] (φ : D →ₐ[R] D') (x : Pt X D) :
    fv (∑ i ∈ s, c i • α i) D D' φ x = ∑ i ∈ s, fv (α i) D D' φ x * algebraMap R D' (c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; rfl
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, (GlobalTheory.T.crystallineCocycleOnTrivialThickenings_additive_linear R X).1, ← ih, mul_comm,
      ← (GlobalTheory.T.crystallineCocycleOnTrivialThickenings_additive_linear R X).2.1]
    rfl
end GlobalTheory.PtExt.HodgeOrth
