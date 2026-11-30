-- Prove2me | solution 1 for PositivityTheory.Xgn.JetKernelRank.hopf_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:50:07.561133+00:00
-- url     : https://prove2.me/submissions/b1b6226f-b070-4766-8407-c40a8b397469

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GermSys
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_30.hex_c8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbelianSchemeGerms
import Definitions.hex_e1.hex_ec.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FBIdAd
import Definitions.hex_b5.hex_70.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermBGen
import Definitions.hex_29.hex_cd.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermBSer
import Definitions.hex_34.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FibreRankCompOfSurjective
import Definitions.hex_72.hex_df.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CubeDescendsAlongEtaleIsogeny
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_41.hex_61.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_FlatAndSurjectiveOfIsFiniteAbelianEnd
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsIntegralOfSmoothFieldOfConnectedSpace
import Definitions.hex_e3.hex_54.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LocallyQuasiFiniteOfFiniteGeometricPoints
import Definitions.hex_5a.hex_98.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FormalGermDimensionUnique
import Definitions.hex_74.hex_fe.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GermCompOneAssocOfConstantCoeffZero
import Definitions.hex_6e.hex_70.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_KernelRankMultiplicationCharP
import Theorems.hex_0f.hex_a0.Thm_PositivityTheory_Xgn_JetKernelRank_finrank_quot_add
import Theorems.hex_0f.hex_3c.Thm_PositivityTheory_Xgn_JetKernelRank_inv_mul
import Theorems.hex_9e.hex_03.Thm_PositivityTheory_Xgn_JetKernelRank_dvd_quot
import Theorems.hex_9e.hex_14.Thm_Formalism_FG_InjVAux_Good_mul
import Theorems.hex_0c.hex_c1.Thm_Formalism_FG_InjVAux_HasOrd_add
import Theorems.hex_17.hex_2f.Thm_Formalism_FG_InjVAux_HasOrd_mul
import Theorems.hex_9f.hex_09.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hF
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_3d.hex_68.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsMapOf_trans
import Theorems.hex_84.hex_84.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FibreCurve_HasDeg_mul
import Theorems.hex_1e.hex_66.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ZUnit_inv
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_ea.hex_23.Thm_GlobalTheory_IsBicharacter_mul
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_64.hex_06.Thm_GlobalTheory_PDiv_finrank_eq_ker_mul_range
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_90.hex_6e.Thm_GlobalTheory_SqZero_IsLiftAlong_mul
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_c4.hex_c1.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_add
import Theorems.hex_0b.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_zero
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_da.hex_97.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_smul
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_86.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_smul
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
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
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.JetKernelRank
open Module TensorProduct Coalgebra Bialgebra WithConv
variable {k H : Type} [Field k] [CommRing H] [HopfAlgebra k H]
open GlobalTheory GlobalTheory.PDiv
namespace PositivityTheory.Xgn.JetKernelRank
theorem _root_.solution [IsAlgClosed k] [Module.Finite k H] [IsCocomm k H] (p : ℕ) [Fact p.Prime] [CharP k p] {r s : ℕ}
    (f : Fin r → H) (hf : ∀ i, comul (f i) = f i ⊗ₜ[k] 1 + 1 ⊗ₜ[k] f i) (hf0 : ∀ i, counit (R := k) (f i) = 0)
    (hfi : LinearIndependent k f)
    (D : Fin s → H →ₗ[k] k) (hD : ∀ i a b, D i (a * b) = counit (R := k) a * D i b + D i a * counit (R := k) b)
    (hli : LinearIndependent k D) (h0 : ∀ i j, D i (f j) = 0) : p ^ (r + s) ∣ finrank k H := by
  let P := SymmetricAlgebra k (Fin r → k)
  letI : HopfAlgebra k P := HopfAlgebra.ofAlgHom (SymmetricAlgebra.lift (-SymmetricAlgebra.ι k (Fin r → k)))
    (by
      ext x; simp [P, SymmetricAlgebra.algebraMapInv_ι]
      erw [Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.lift_tmul]; simp)
    (by ext x; simp [P, SymmetricAlgebra.algebraMapInv_ι])
  let l : (Fin r → k) →ₗ[k] H := Fintype.linearCombination k f
  have hl : ∀ i, l (Pi.single i 1) = f i := fun i => by simp [l]
  let F : P →ₐc[k] H := BialgHom.ofAlgHom (SymmetricAlgebra.lift l)
    (by ext x; simp [P, SymmetricAlgebra.algebraMapInv_ι, hl, hf0]) (by ext x; simp [P, hl, hf])
  have hF : ∀ x, F (SymmetricAlgebra.ι k _ x) = l x := fun x => SymmetricAlgebra.lift_ι_apply _ x
  rw [finrank_eq_ker_mul_range k H P F, pow_add, mul_comm]
  have h1 : ∀ i, D i 1 = 0 := fun i => by simpa using hD i 1 1
  refine mul_dvd_mul (dvd_quot p D hD hli _ fun i a ha => ?_) ?_
  · have key : ∀ x : P, counit (R := k) x = 0 → F x ∈ kerIdeal F := fun x hx => Ideal.mem_map_of_mem _ hx
    have k2 : ∀ x : P, inv (D i) (F x) = 0 := fun x => by
      induction x using SymmetricAlgebra.induction with
      | algebraMap c => simp [inv, Algebra.algebraMap_eq_smul_one, Algebra.TensorProduct.one_def, h1]
      | ι x => simp [hF, l, Fintype.linearCombination_apply, inv, hf, h0, h1]
      | mul a b ha hb => rw [map_mul, inv_mul _ (hD i), ha, hb]; simp
      | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
    induction ha using Submodule.span_induction with
    | mem a ha => obtain ⟨x, -, rfl⟩ := ha; exact (k2 x).symm ▸ zero_mem _
    | zero => simp
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | smul a b hb' hb =>
      rw [smul_eq_mul, inv_mul _ (hD i)]
      exact add_mem (Ideal.mul_mem_left _ _ hb) (Ideal.mul_mem_left _ _ hb')
  · let G := CartierDual.mapAlgHom (F : P →ₗc[k] H)
    have e1 : finrank k (CartierDual k H ⧸ RingHom.ker G) =
        finrank k (LinearMap.range (F : P →ₐ[k] H).toLinearMap) := by
      rw [← LinearMap.finrank_range_dualMap_eq_finrank_range]
      have a1 := finrank_quot_add (k := k) (RingHom.ker G)
      have a2 := ((F : P →ₐ[k] H).toLinearMap.dualMap ∘ₗ
        (CartierDual.toDual k H).toLinearMap).finrank_range_add_finrank_ker
      rw [LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _)] at a2
      have a3 : LinearMap.ker ((F : P →ₐ[k] H).toLinearMap.dualMap ∘ₗ
        (CartierDual.toDual k H).toLinearMap) = (RingHom.ker G).restrictScalars k := by
        ext φ
        exact ⟨fun h => CartierDual.ext_apply fun x => DFunLike.congr_fun h x,
          fun h => LinearMap.ext fun x => congrArg (fun q : CartierDual k P => q x) h⟩
      rw [a3] at a2
      exact Nat.add_right_cancel (a1.trans a2.symm)
    rw [← e1]
    have ev : ∀ (φ : CartierDual k H) (b a : H), inv (CartierDual.evalAt k H b) φ a = φ (a * b) := fun φ b a => by
      rw [← CartierDual.pair_comul_tmul, inv]
      simp only [LinearMap.comp_apply]
      generalize comul (R := k) φ = t
      induction t with
      | zero => simp
      | add x y hx hy => simp only [map_add, LinearMap.add_apply, ← hx, ← hy]; rfl
      | tmul a b => simp [mul_comm]
    refine dvd_quot p (fun i => CartierDual.evalAt k H (f i)) (fun i φ ψ => ?_) ?_ _ fun i φ hφ => ?_
    · simp [CartierDual.mul_apply, hf, add_comm]
    · refine hfi.map' _ (LinearMap.ker_eq_bot'.2 fun a ha => ?_)
      exact CartierDual.eq_of_forall_apply (R := k) fun φ => (DFunLike.congr_fun ha φ).trans (map_zero _).symm
    · refine CartierDual.ext_apply fun x => ?_
      have := congrArg (fun q : CartierDual k P => q (x * SymmetricAlgebra.ι k _ (Pi.single i 1))) hφ
      change inv (CartierDual.evalAt k H (f i)) φ (F x) = 0
      rw [ev, ← hl, ← hF, ← map_mul]
      exact this
end PositivityTheory.Xgn.JetKernelRank
