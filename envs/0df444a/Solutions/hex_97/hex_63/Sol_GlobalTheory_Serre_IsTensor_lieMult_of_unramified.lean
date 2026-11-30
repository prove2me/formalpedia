-- Prove2me | solution 1 for GlobalTheory.Serre.IsTensor.lieMult_of_unramified
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T04:34:25.879153+00:00
-- url     : https://prove2.me/submissions/f4cd3ab0-cb62-4865-abe8-b5f28d697cf8

import Mathlib
import Definitions.hex_7d.hex_76.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_PowObjGeometricallyConnected
import Definitions.hex_5c.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LeftEqIffLieVecSmul
import Definitions.hex_f2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedOfTangentMapInjective
import Definitions.hex_6b.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPushEquiv
import Definitions.hex_e1.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedRingOfIntegers
import Definitions.hex_d4.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsLieBasis
import Definitions.hex_bb.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomLieEquivScalarTmul
import Theorems.hex_46.hex_69.Thm_GlobalTheory_Serre_IsTensor_nonempty_eig_equiv
import Theorems.hex_12.hex_a0.Thm_GlobalTheory_Serre_Lie_lieMult_iff_basis
import Theorems.hex_6d.hex_0f.Thm_GlobalTheory_Serre_Lie_lieMult_iff_finrank
import Theorems.hex_5b.hex_8a.Thm_GlobalTheory_Serre_IsTensor_isLinearPullback_algAct
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory MonObj TensorProduct
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding epsScale
open GlobalTheory.GrpTangent
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Serre
variable {k : Type} [Field k] {O O' : Type} [CommRing O] [CommRing O']
open GlobalTheory.Serre.IsTensor
variable {S : Scheme.{0}} {G H : Over S} [GrpObj G] [GrpObj H] [IsCommMonObj G] [IsCommMonObj H]
namespace GlobalTheory.Serre.IsTensor
theorem _root_.solution {a : OAct O G} {b : OAct O H} {M : Type} [AddCommGroup M]
    [Module O M] (h : IsTensor H b G a M) [Algebra O O'] [Module O' M] [IsScalarTower O O' M]
    [Module.Finite O M] [Module.Projective O M] [Algebra O k] [Algebra O' k] [IsScalarTower O O' k]
    [Algebra.FormallyUnramified k (k ⊗[O] O')] [Algebra.EssFiniteType k (k ⊗[O] O')]
    (t : Sp k ⟶ S) {n : ℕ} (hn : LieMult a t (algebraMap O k) n) :
    LieMult (h.algAct O') t (algebraMap O' k) (n * Module.finrank k (k ⊗[O'] M)) := by
  obtain ⟨v⟩ := (Lie.lieMult_iff_basis (isLinearPullback_pullback a t) _ _).mp hn
  obtain ⟨e⟩ := (h.pullback t).nonempty_eig_equiv (O' := O') v.equivFun.symm
  have : Module.Finite O' M := .of_restrictScalars_finite O O' M
  let e' := AlgebraTensorModule.cancelBaseChange O' k k (Fin n → k) M ≪≫ₗ e
  rw [Lie.lieMult_iff_finrank (h.isLinearPullback_algAct t)]
  refine ⟨.equiv e', ?_⟩
  rw [← e'.finrank_eq, Module.finrank_tensorProduct, Module.finrank_fin_fun]
end GlobalTheory.Serre.IsTensor
