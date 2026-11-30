-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.KerGeom.assemble
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:18:50.081824+00:00
-- url     : https://prove2.me/submissions/1aa902a1-756e-4ccb-a6d4-095000e7094b

import Mathlib
import Definitions.hex_6e.hex_70.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_KernelRankMultiplicationCharP
import Definitions.hex_d2.hex_ef.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GermSys
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_80.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProperGroupGermFiniteSubscheme
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.KerGeom
open PositivityTheory.Xgn.JetKernelRank Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1.GermD ReciprocityTheory.ChartRestriction.G.DVR TensorProduct Algebra.TensorProduct TrivSqZeroExt
local notation "hm" φ:max => Formalism.L2.Pj.homAt (𝟙 (Sp _)) φ
namespace GlobalTheory.CompanionTheory.Ar.Flat.KerGeom
theorem _root_.solution {k H : Type} [Field k] [CommRing H] [HopfAlgebra k H] {V V' : Type} [AddCommGroup V] [Module k V]
    [AddCommGroup V'] [Module k V'] {r s : ℕ} (bV : Module.Basis (Fin r) k V') (bU : Module.Basis (Fin s) k V)
    (f : Fin r → H) (hf : ∀ i, Coalgebra.comul (R := k) (f i) = f i ⊗ₜ[k] (1 : H) + (1 : H) ⊗ₜ[k] f i)
    (hfi : LinearIndependent k f) (D₀ : Fin s → H →ₗ[k] k)
    (hD : ∀ i x y, D₀ i (x * y) = D₀ i x * Coalgebra.counit (R := k) y + Coalgebra.counit (R := k) x * D₀ i y)
    (hli : LinearIndependent k D₀) (P : V →ₗ[k] V' →ₗ[k] k) (hP : ∀ j i, D₀ j (f i) = P (bU j) (bV i)) :
    ∃ (D : V →ₗ[k] (H →ₗ[k] k)) (T : V' →ₗ[k] H), Function.Injective D ∧ Function.Injective T ∧
      (∀ u x y, D u (x * y) = D u x * Coalgebra.counit (R := k) y + Coalgebra.counit (R := k) x * D u y) ∧
      (∀ z, Coalgebra.comul (R := k) (T z) = T z ⊗ₜ[k] (1 : H) + (1 : H) ⊗ₜ[k] T z) ∧
      ∀ u z, D u (T z) = P u z := by
  have inj : ∀ {W M : Type} [AddCommGroup W] [Module k W] [AddCommGroup M] [Module k M] {n : ℕ}
      (b : Module.Basis (Fin n) k W) (c : Fin n → M), LinearIndependent k c → Function.Injective (b.constr k c) := by
    intro W M _ _ _ _ n b c hc
    refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    rw [Module.Basis.constr_apply_fintype] at hx
    have h0 := Fintype.linearIndependent_iff.1 hc _ hx
    exact b.equivFun.injective (by ext i; simpa using h0 i)
  refine ⟨bU.constr k D₀, bV.constr k f, inj bU D₀ hli, inj bV f hfi, fun u x y => ?_, fun z => ?_, fun u z => ?_⟩
  · simp only [Module.Basis.constr_apply_fintype, LinearMap.sum_apply, LinearMap.smul_apply, hD, smul_eq_mul,
      mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ => by ring) (Finset.sum_congr rfl fun _ _ => by ring)
  · simp only [Module.Basis.constr_apply_fintype, map_sum, map_smul, hf, smul_add, Finset.sum_add_distrib,
      TensorProduct.sum_tmul, TensorProduct.tmul_sum, TensorProduct.smul_tmul', TensorProduct.tmul_smul]
  · conv_rhs => rw [← bU.sum_equivFun u, ← bV.sum_equivFun z]
    simp only [Module.Basis.constr_apply_fintype, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, hP]
end GlobalTheory.CompanionTheory.Ar.Flat.KerGeom
