-- Prove2me | solution 1 for GroundTheory.Automorphic.Anisotropic.exists_scalar_mem_normOneUnits
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T07:31:58.722517+00:00
-- url     : https://prove2.me/submissions/a4eb39af-0b07-46f5-bdc5-08a040f3a59b

import Mathlib
import Definitions.hex_2e.hex_6b.Def_GroundTheory_AutomorphicForms_AnisotropicUnitaryCompact
import Definitions.hex_41.hex_65.Def_GroundTheory_AutomorphicForms_AnisotropicDivisionCompact
import Definitions.hex_6b.hex_c0.Def_GroundTheory_AutomorphicForms_Anisotropic
import Theorems.hex_93.hex_70.Thm_GroundTheory_Automorphic_AdelicGLn_diagonal_apply
import Theorems.hex_9d.hex_32.Thm_GroundTheory_Automorphic_Anisotropic_mem_normOneUnits
import Theorems.hex_16.hex_b2.Thm_GroundTheory_Automorphic_Anisotropic_pos_of_basis
import Theorems.hex_19.hex_75.Thm_GroundTheory_Automorphic_Anisotropic_rmatHom_apply
import Theorems.hex_fa.hex_22.Thm_GroundTheory_Automorphic_Anisotropic_rmatUnits_val
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_14.hex_cc.Thm_GroundTheory_Automorphic_Reduction_coe_blockOneHom
import Theorems.hex_2d.hex_d9.Thm_GroundTheory_Automorphic_Reduction_coe_diagUnits
import Theorems.hex_74.hex_aa.Thm_GroundTheory_Automorphic_Reduction_finAt_apply
import Theorems.hex_a0.hex_32.Thm_GroundTheory_Automorphic_Reduction_finEval_apply
import Theorems.hex_9b.hex_81.Thm_GroundTheory_Automorphic_Reduction_ideleModule_posIdele
import Theorems.hex_44.hex_41.Thm_GroundTheory_Automorphic_Reduction_infAt_apply
import Theorems.hex_d1.hex_45.Thm_GroundTheory_Automorphic_Reduction_infEval_apply
import Theorems.hex_d9.hex_7d.Thm_GroundTheory_Automorphic_Reduction_mem_normOneGL
import Theorems.hex_a5.hex_26.Thm_GroundTheory_Automorphic_RestrictedProduct_matrixUnitsEquiv_apply
import Theorems.hex_4d.hex_d9.Thm_GroundTheory_Automorphic_coe_iwasawaHomeomorph_apply
import Theorems.hex_bc.hex_05.Thm_GroundTheory_Automorphic_conj_conj
import Theorems.hex_a0.hex_42.Thm_GroundTheory_Automorphic_finiteAdeleUnitaryEquiv_apply
import Theorems.hex_76.hex_44.Thm_GroundTheory_Automorphic_matrixCoords_zero
import Theorems.hex_78.hex_8f.Thm_GroundTheory_Automorphic_unitaryPiEquiv_apply
import Theorems.hex_b7.hex_a6.Thm_GroundTheory_Global_IdeleClassGroup_ideleModule_mk
import Theorems.hex_00.hex_9b.Thm_GroundTheory_Global_IdeleGroup_coe_finiteEmbedding
import Theorems.hex_16.hex_4a.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj
import Theorems.hex_04.hex_92.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj_diagonal
import Theorems.hex_4e.hex_63.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteEmbedding
import Theorems.hex_f3.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj
import Theorems.hex_cb.hex_99.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj_diagonal
import Theorems.hex_c7.hex_30.Thm_GroundTheory_Global_IdeleGroup_coe_standardOpenSubgroupEquiv_symm_apply
import Theorems.hex_f7.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_unitsToUnits
import Theorems.hex_a4.hex_30.Thm_GroundTheory_Global_IdeleGroup_finiteAdeleSingle_apply_self
import Theorems.hex_01.hex_52.Thm_GroundTheory_Global_IdeleGroup_finiteProj_finiteEmbedding
import Theorems.hex_32.hex_dd.Thm_GroundTheory_Global_IdeleGroup_finiteProj_infiniteEmbedding
import Theorems.hex_75.hex_53.Thm_GroundTheory_Global_IdeleGroup_finiteUnitsEquiv_apply
import Theorems.hex_7d.hex_23.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_finiteEmbedding
import Theorems.hex_c6.hex_e8.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_infiniteEmbedding
import Theorems.hex_df.hex_db.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_fst
import Theorems.hex_13.hex_87.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_snd
import Theorems.hex_f4.hex_50.Thm_GroundTheory_Global_IdeleGroup_standardOpenSubgroupEquiv_apply_fst
import Theorems.hex_00.hex_61.Thm_GroundTheory_Global_IdeleGroup_standardOpenSubgroupEquiv_apply_snd
import Theorems.hex_58.hex_1c.Thm_GroundTheory_Global_RestrictedProduct_continuousUnitsEquiv_apply
import Theorems.hex_17.hex_07.Thm_GroundTheory_Global_coe_integerEquivAdicCompletionIntegers
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.AdelicGLn.diagonal_apply
attribute [local simp] GroundTheory.Automorphic.Anisotropic.rmatHom_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.Reduction.coe_blockOneHom
attribute [local simp] GroundTheory.Automorphic.Reduction.coe_diagUnits
attribute [local simp] GroundTheory.Automorphic.Reduction.finAt_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.finEval_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.infAt_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.infEval_apply
attribute [local simp] GroundTheory.Automorphic.RestrictedProduct.matrixUnitsEquiv_apply
attribute [local simp] GroundTheory.Automorphic.coe_iwasawaHomeomorph_apply
attribute [local simp] GroundTheory.Automorphic.conj_conj
attribute [local simp] GroundTheory.Automorphic.finiteAdeleUnitaryEquiv_apply
attribute [local simp] GroundTheory.Automorphic.matrixCoords_zero
attribute [local simp] GroundTheory.Automorphic.unitaryPiEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleClassGroup.ideleModule_mk
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_standardOpenSubgroupEquiv_symm_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_unitsToUnits
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteAdeleSingle_apply_self
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_snd
attribute [local simp] GroundTheory.Global.IdeleGroup.standardOpenSubgroupEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.standardOpenSubgroupEquiv_apply_snd
attribute [local simp] GroundTheory.Global.RestrictedProduct.continuousUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.coe_integerEquivAdicCompletionIntegers
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open Module Matrix TensorProduct Topology NumberField IsDedekindDomain
open scoped NumberField.AdeleRing
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.Anisotropic
variable (K : Type*) [Field K] [NumberField K] (D : Type*) [DivisionRing D] [Algebra K D]
  [FiniteDimensional K D]
attribute [local instance] adeleTensorTopology isModuleTopology_adeleTensor
  isTopologicalRing_adeleTensor t2Space_adeleTensor
variable {K D} {d : ℕ} (b : Basis (Fin d) K D)
namespace GroundTheory.Automorphic.Anisotropic
theorem _root_.solution (x : (𝔸[K] ⊗[K] D)ˣ) :
    ∃ a : (𝔸[K])ˣ, scalarUnits K D a * x ∈ normOneUnits b := by
  set t : ℝ := (GroundTheory.Global.IdeleGroup.ideleModule K (AdelicGLn.det K d (rmatUnits b 𝔸[K] x)) : ℝ)
    with ht
  have htpos : 0 < t := (GroundTheory.Global.IdeleGroup.ideleModule K _).2
  have hn : 0 < Module.finrank ℚ K := Module.finrank_pos
  have hd := pos_of_basis b
  set ρ : ℝ := t⁻¹ ^ ((1 : ℝ) / ((Module.finrank ℚ K * d : ℕ) : ℝ)) with hρdef
  have hρ : 0 < ρ := Real.rpow_pos_of_pos (inv_pos.2 htpos) _
  have hρpow : ρ ^ (Module.finrank ℚ K * d) = t⁻¹ := by
    rw [hρdef, ← Real.rpow_natCast, ← Real.rpow_mul (inv_nonneg.2 htpos.le),
      one_div_mul_cancel (by positivity), Real.rpow_one]
  refine ⟨Reduction.posIdele ρ hρ, ?_⟩
  rw [mem_normOneUnits, Reduction.mem_normOneGL]
  have hdet : AdelicGLn.det K d (rmatUnits b 𝔸[K] (scalarUnits K D (Reduction.posIdele ρ hρ) * x)) =
      Reduction.posIdele ρ hρ ^ d * AdelicGLn.det K d (rmatUnits b 𝔸[K] x) := by
    ext
    simp only [map_mul, Units.val_mul, Units.val_pow_eq_pow_val, AdelicGLn.coe_det, rmatUnits_val]
    congr 1
    have hs : rmat b 𝔸[K] (scalarUnits K D (Reduction.posIdele ρ hρ) : 𝔸[K] ⊗[K] D) =
        algebraMap 𝔸[K] (Matrix (Fin d) (Fin d) 𝔸[K])
          ((Reduction.posIdele (K := K) ρ hρ : GroundTheory.Global.IdeleGroup K) : 𝔸[K]) :=
      (rmatHom b 𝔸[K]).commutes (Reduction.posIdele (K := K) ρ hρ : 𝔸[K])
    rw [hs, Matrix.algebraMap_eq_diagonal, det_diagonal]
    simp
  rw [hdet, map_mul, map_pow]
  simp only [Positive.val_mul, Positive.val_pow, Reduction.ideleModule_posIdele]
  rw [← ht, ← pow_mul, hρpow, inv_mul_cancel₀ htpos.ne']
end GroundTheory.Automorphic.Anisotropic
