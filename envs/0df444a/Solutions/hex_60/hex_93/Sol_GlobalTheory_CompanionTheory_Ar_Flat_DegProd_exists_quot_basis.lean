-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.DegProd.exists_quot_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:58:26.488152+00:00
-- url     : https://prove2.me/submissions/aa3b0492-5904-40a3-bf6d-00a0e13970bf

import Mathlib
import Definitions.hex_38.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsSubMemEigW
import Definitions.hex_4e.hex_44.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SplitHermitianGeneratorsExistStatement
import Definitions.hex_a6.hex_06.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FamilyHodgeLatticeDataStatement
import Definitions.hex_b9.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IntersectionHiddenSecondStatement
import Definitions.hex_d1.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FormalIsomorphismTransportStatement
import Definitions.hex_df.hex_06.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_BundleDegreeEqSumValuations
import Definitions.hex_75.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SubAndQuotientBundles
import Definitions.hex_a0.hex_30.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValuationBoundedFrame
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_45.hex_0d.Thm_GlobalTheory_FormalCalc_formalExp_zero
import Theorems.hex_5a.hex_9e.Thm_GlobalTheory_FormalCalc_formalLog_one
import Theorems.hex_3e.hex_a0.Thm_GlobalTheory_FormalSeries_jacobian_X
import Theorems.hex_3d.hex_4e.Thm_GlobalTheory_FormalSeries_jacobian_apply
import Theorems.hex_65.hex_7d.Thm_PositivityTheory_HtPt_Cb_scl_apply
import Theorems.hex_fc.hex_3a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_succ_alt
import Theorems.hex_84.hex_ad.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_zero_alt
import Theorems.hex_21.hex_1a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_succ_alt
import Theorems.hex_9a.hex_bf.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_zero_alt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.FormalCalc.formalExp_zero
attribute [local simp] GlobalTheory.FormalCalc.formalLog_one
attribute [local simp] GlobalTheory.FormalSeries.jacobian_X
attribute [local simp] GlobalTheory.FormalSeries.jacobian_apply
attribute [local simp] PositivityTheory.HtPt.Cb.scl_apply
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_zero_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_zero_alt



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.CompanionTheory.Ar.Flat.DegZ
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.DegProd
open Module
variable {O : Type} [CommRing O] {J : Type} [Fintype J] (b : Basis J ℤ O)
  {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V]
  (ρ : O →+* Module.End K V) (χ : O →+* K)
namespace GlobalTheory.CompanionTheory.Ar.Flat.DegProd
theorem _root_.solution {r : ℕ} (x : Fin r → V)
    (hli : LinearIndependent K fun q : Fin r × J => ρ (b q.2) (x q.1))
    (hsp : Submodule.span K (Set.range fun q : Fin r × J => ρ (b q.2) (x q.1)) = ⊤) :
    ∃ bq : Basis (Fin r) K (V ⧸ eigSpan ρ χ), (∀ j, bq j = (eigSpan ρ χ).mkQ (x j)) ∧
      ∀ (c : Fin r × J → K) (j : Fin r),
        bq.repr ((eigSpan ρ χ).mkQ (∑ q, c q • ρ (b q.2) (x q.1))) j = ∑ k, c (j, k) * χ (b k) := by
  classical
  obtain ⟨B, hB⟩ : ∃ B : Basis (Fin r × J) K V, ∀ q, B q = ρ (b q.2) (x q.1) :=
    ⟨Basis.mk hli hsp.ge, fun q => by simp⟩
  obtain ⟨φ, hφB⟩ : ∃ φ : V →ₗ[K] (Fin r → K),
      ∀ q, φ (B q) = χ (b q.2) • Pi.single q.1 (1 : K) :=
    ⟨B.constr K fun q => χ (b q.2) • Pi.single q.1 (1 : K), fun q => B.constr_basis K _ q⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : (Fin r → K) →ₗ[K] V ⧸ eigSpan ρ χ,
      ∀ j, ψ (Pi.single j 1) = (eigSpan ρ χ).mkQ (x j) :=
    ⟨(Pi.basisFun K (Fin r)).constr K fun j => (eigSpan ρ χ).mkQ (x j), fun j => by
      simpa using (Pi.basisFun K (Fin r)).constr_basis K (fun j => (eigSpan ρ χ).mkQ (x j)) j⟩
  have hχ : ∀ a : O, χ a = ∑ k, ((b.repr a k : ℤ) : K) * χ (b k) := by
    intro a
    conv_lhs => rw [← b.sum_repr a]
    simp [map_sum, zsmul_eq_mul]
  have hρ : ∀ (a : O) (v : V), ρ a v = ∑ k, (b.repr a k : ℤ) • ρ (b k) v := by
    intro a v
    conv_lhs => rw [← b.sum_repr a]
    simp [map_sum, LinearMap.sum_apply]
  have hφx : ∀ (a : O) (j : Fin r), φ (ρ a (x j)) = χ a • Pi.single j (1 : K) := by
    intro a j
    rw [hρ, map_sum, hχ a, Finset.sum_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h := hφB (j, k)
    rw [hB] at h
    rw [map_zsmul, h, mul_smul, Int.cast_smul_eq_zsmul]
  have hx : ∀ j, φ (x j) = Pi.single j (1 : K) := by
    intro j
    simpa using hφx 1 j
  have hφρ : ∀ (a : O) (v : V), φ (ρ a v) = χ a • φ v := by
    intro a v
    have h : φ ∘ₗ ρ a = χ a • φ := by
      refine B.ext fun q => ?_
      rw [LinearMap.comp_apply, LinearMap.smul_apply, hφB, hB, ← Module.End.mul_apply, ← map_mul,
        hφx, map_mul, mul_smul]
    exact LinearMap.congr_fun h v
  have hWk : eigSpan ρ χ ≤ LinearMap.ker φ := by
    refine iSup_le fun a => ?_
    rintro _ ⟨v, rfl⟩
    simp [hφρ]
  have hmk : ∀ v, (eigSpan ρ χ).mkQ v = ψ (φ v) := by
    have h : (eigSpan ρ χ).mkQ = ψ ∘ₗ φ := by
      refine B.ext fun q => ?_
      rw [LinearMap.comp_apply, hφB, map_smul, hψ, hB, ← map_smul, Submodule.mkQ_apply,
        Submodule.mkQ_apply, Submodule.Quotient.eq]
      exact Submodule.mem_iSup_of_mem (b q.2) (LinearMap.mem_range.2 ⟨x q.1, rfl⟩)
    exact fun v => LinearMap.congr_fun h v
  let e : (V ⧸ eigSpan ρ χ) ≃ₗ[K] (Fin r → K) :=
    LinearEquiv.ofLinear ((eigSpan ρ χ).liftQ φ hWk) ψ
      ((Pi.basisFun K (Fin r)).ext fun j => by simp [hψ, hx])
      (Submodule.linearMap_qext _ (LinearMap.ext fun v => by
        simp only [LinearMap.comp_apply, LinearMap.id_apply, Submodule.mkQ_apply, Submodule.liftQ_apply]
        exact (hmk v).symm))
  have he : ∀ v, e ((eigSpan ρ χ).mkQ v) = φ v := fun v => by simp [e]
  refine ⟨(Pi.basisFun K (Fin r)).map e.symm, fun j => ?_, fun c j => ?_⟩
  · simp [e, hψ]
  · rw [Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_symm, he, Pi.basisFun_repr]
    simp_rw [← hB]
    rw [map_sum, Finset.sum_apply, Fintype.sum_prod_type, Finset.sum_eq_single j]
    · simp [hφB]
    · intro j' _ hj'
      simp [hφB, Pi.single_apply, Ne.symm hj']
    · simp
end GlobalTheory.CompanionTheory.Ar.Flat.DegProd
