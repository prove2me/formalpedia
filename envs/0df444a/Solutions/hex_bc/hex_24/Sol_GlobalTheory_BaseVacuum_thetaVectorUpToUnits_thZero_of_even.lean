-- Prove2me | solution 1 for GlobalTheory.BaseVacuum.thetaVectorUpToUnits_thZero_of_even
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T00:02:11.430433+00:00
-- url     : https://prove2.me/submissions/a66c1582-a5a2-4f56-a7cf-a617c4015ee0

import Mathlib
import Definitions.hex_42.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlkLat
import Definitions.hex_83.hex_f9.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_FourthTensorThetaEqKernel
import Definitions.hex_74.hex_fe.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PStdOK
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_99.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrthonormalBasisBlockVacuumLatticeBasisFamilyStatement
import Definitions.hex_bf.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockVacuumLatticeBasisCoordinateEqCoordinateEquStatement
import Definitions.hex_e9.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockVacuumLatticeEqComapStandardLatticeStatement
import Definitions.hex_c1.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseLatticeEqComapBlockwiseLatticeStatement
import Definitions.hex_e1.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockVacuumCoordinateEquivIsometryStatement
import Definitions.hex_a8.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KappaProductPowAlgebraicModulusOneAllStatement
import Definitions.hex_4f.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaVacuumEqKappaPowMulBlockKernelsStatement
import Definitions.hex_54.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeIntertwinerProdOrthogonalBlocksStatement
import Definitions.hex_0e.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeIntertwinerComapLinearIsometryStatement
import Definitions.hex_60.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackBasisThetaEqF0FormStatement
import Definitions.hex_40.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseThetaVectorIsVacuumEvenRanks
import Theorems.hex_0b.hex_29.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_stdOK
import Theorems.hex_1f.hex_67.Thm_Formalism_L2_Ker_Base_qInt0
import Theorems.hex_8f.hex_64.Thm_Formalism_L2_Ker_Iop_eq
import Theorems.hex_fb.hex_9d.Thm_Formalism_L2_Ker_al_eq
import Theorems.hex_fc.hex_43.Thm_Formalism_L2_Th1_H_product_theta_mem
import Theorems.hex_b5.hex_37.Thm_Formalism_L2_Th1_H_standardFormBasic
import Theorems.hex_4d.hex_2b.Thm_GlobalTheory_BaseVacuum_inter_congr_al
import Theorems.hex_09.hex_89.Thm_GlobalTheory_T_blockVacuumCoordinateEquiv_isometry
import Theorems.hex_71.hex_f7.Thm_GlobalTheory_T_blockVacuumLattice_eq_comap_standardLattice
import Theorems.hex_97.hex_af.Thm_GlobalTheory_T_kappaProduct_pow_algebraicModulusOneAll
import Theorems.hex_8e.hex_09.Thm_GlobalTheory_T_la_tor0_stdL_eq_blkLat
import Theorems.hex_21.hex_54.Thm_GlobalTheory_T_latticeIntertwiner_comap_linear_isometry
import Theorems.hex_ec.hex_8b.Thm_GlobalTheory_T_latticeIntertwiner_prod_orthogonal_blocks
import Theorems.hex_12.hex_ba.Thm_GlobalTheory_T_orthonormalBasis_blockVacuumLatticeBasisFamily
import Theorems.hex_6a.hex_ff.Thm_GlobalTheory_T_pullback_basis_theta_eq_F0_form
import Theorems.hex_9b.hex_4e.Thm_GlobalTheory_T_thetaVacuum_eq_kappa_pow_mul_block_kernels
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.BaseVacuum
open scoped BigOperators
open Classical
open GlobalTheory GlobalTheory.BaseVacuum
theorem solution : ∀ (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (B : Base D cc δ), TaylorLogMetric.adm1 D → GL3Theta.InducedCMType D →
    TaylorLogMetric.IsCurveIdeal D cc → TaylorLogMetric.IsDiscriminantTwelfthRootOfIdealLattice D cc δ → B.kc.YFinite → ∀ N N' : ℕ, Even N → Even N' →
    StandardLatticesGL3.ThetaVectorUpToUnits D (TaylorLogMetric.tor0 D cc δ) (B.ω₀ / 2) (StandardLatticesGL3.stdL D N) (StandardLatticesGL3.stdL D N') (B.thZero N N') := by
  intro D cc δ B _ _ hcc hδ _ N N' hN hN'
  obtain ⟨n, hn⟩ := hN
  obtain ⟨n', hn'⟩ := hN'
  obtain rfl : N = n * 2 := by omega
  obtain rfl : N' = n' * 2 := by omega
  have hS : B.StdOK := Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.SO.stdOK B hcc hδ
  refine ⟨bas B n n', B.kappa ^ (n' * n), GlobalTheory.T.orthonormalBasis_blockVacuumLatticeBasisFamily D cc δ B n n', GlobalTheory.T.kappaProduct_pow_algebraicModulusOneAll D cc δ B _, ?_⟩
  funext z
  obtain ⟨hsc', hF0', hidx', hprod⟩ := GlobalTheory.T.latticeIntertwiner_prod_orthogonal_blocks B.L B.ω₀ B.cq (Fin n' × Fin n) (Fin 4 × D.what₂.Tau)
    (imgLat (B.gC : (Fin 4 × D.what₂.Tau → ℂ) →ₗ[ℂ] (Fin 4 × D.what₂.Tau → ℂ)) (pow4 B.lamM)) hS.betaSemi
    (product_theta_mem B.L B.ω₀ _ hS.per hS.half _ hS.betaStd).1.2 hS.idx₁
  have hH : IsHerm (stdH B.L (Ix D n n')) := (standardFormBasic B.L _).2.1
  have hnat := GlobalTheory.T.latticeIntertwiner_comap_linear_isometry _ _ (formV (TaylorLogMetric.area (TaylorLogMetric.tor0 D cc δ).abelian₂) D.what₂.Tau (n * 2) (n' * 2))
    (stdH B.L (Ix D n n')) (phi B n n') (fun x y => GlobalTheory.T.blockVacuumCoordinateEquiv_isometry D cc δ B n n' x y) hH _ _ _ _ hsc' hF0' hidx' z
  rw [GlobalTheory.T.thetaVacuum_eq_kappa_pow_mul_block_kernels D cc δ B hS n n' z]
  congr 1
  rw [Iop_eq, GlobalTheory.T.blockVacuumLattice_eq_comap_standardLattice, GlobalTheory.T.la_tor0_stdL_eq_blkLat, show StandardLatticesGL3.pullB D (TaylorLogMetric.tor0 D cc δ) (bas B n n') (GL3Theta.th0 (TaylorLogMetric.tor0 D cc δ).abelian₂ (B.ω₀ / 2))
      = fun v => F0 B.L B.ω₀ (Ix D n n') (phi B n n' v) from funext (GlobalTheory.T.pullback_basis_theta_eq_F0_form D cc δ B n n')]
  rw [inter_congr_al _ _ (fun v => alphaQ B.cq (stdH B.L (Ix D n n')) (phi B n n' v)) _ _ _ ?_, hnat, hprod]
  · rfl
  · intro x hx
    have hx' : x ∈ TaylorLogMetric.La D (TaylorLogMetric.tor0 D cc δ) (StandardLatticesGL3.stdL D (n * 2)) (StandardLatticesGL3.stdL D (n' * 2)) := by
      rw [GlobalTheory.T.la_tor0_stdL_eq_blkLat D cc δ B n n']; exact hx
    obtain ⟨m, hm⟩ := B.qInt0 hS (n * 2) (n' * 2) x hx'
    rw [al_eq D _ x m hm]
    unfold alphaQ qOf
    rw [← GlobalTheory.T.blockVacuumCoordinateEquiv_isometry D cc δ B n n' x x]
    rfl
