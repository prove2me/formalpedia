-- Prove2me | solution 1 for PositivityTheory.KB.sRedGL2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T09:42:42.205533+00:00
-- url     : https://prove2.me/submissions/861b6cf4-ea92-4b75-93b1-8903e067b843

import Definitions.hex_f7.hex_19.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_ExistsFinsetCosets
import Definitions.hex_25.hex_9f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_UnitaryConeEstimates_PhMemUnitary
import Theorems.hex_0a.hex_2c.Thm_PositivityTheory_KB_MomentRationality_Cz_Arch_ph_apply
import Theorems.hex_f3.hex_7a.Thm_PositivityTheory_KB_MomentRationality_Cz_Arch_ph_diag
import Theorems.hex_70.hex_b2.Thm_PositivityTheory_KB_MomentRationality_Cz_Arch_ph_posIdele
import Theorems.hex_d5.hex_28.Thm_PositivityTheory_KB_MomentRationality_Cz_Arch_ph_mem_unitary
import Theorems.hex_d0.hex_18.Thm_PositivityTheory_KB_MomentRationality_Cz_Arch_ph_borel
import Theorems.hex_93.hex_70.Thm_GroundTheory_Automorphic_AdelicGLn_diagonal_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_3c.hex_59.Thm_GroundTheory_Automorphic_Reduction_chamberCoords_castSucc
import Theorems.hex_04.hex_0b.Thm_GroundTheory_Automorphic_Reduction_chamberCoords_last
import Theorems.hex_14.hex_cc.Thm_GroundTheory_Automorphic_Reduction_coe_blockOneHom
import Theorems.hex_2d.hex_d9.Thm_GroundTheory_Automorphic_Reduction_coe_diagUnits
import Theorems.hex_59.hex_33.Thm_GroundTheory_Automorphic_Reduction_exists_siegelSet
import Theorems.hex_74.hex_aa.Thm_GroundTheory_Automorphic_Reduction_finAt_apply
import Theorems.hex_a0.hex_32.Thm_GroundTheory_Automorphic_Reduction_finEval_apply
import Theorems.hex_44.hex_41.Thm_GroundTheory_Automorphic_Reduction_infAt_apply
import Theorems.hex_53.hex_e7.Thm_GroundTheory_Automorphic_Reduction_infAt_mul
import Theorems.hex_d1.hex_45.Thm_GroundTheory_Automorphic_Reduction_infEval_apply
import Theorems.hex_54.hex_e1.Thm_GroundTheory_Automorphic_Reduction_isCompact_maxCompact
import Theorems.hex_90.hex_19.Thm_GroundTheory_Automorphic_Reduction_prodEquiv_diagUnits_posIdele_snd
import Theorems.hex_a5.hex_26.Thm_GroundTheory_Automorphic_RestrictedProduct_matrixUnitsEquiv_apply
import Theorems.hex_ad.hex_41.Thm_GroundTheory_Automorphic_coe_diagConj
import Theorems.hex_4d.hex_d9.Thm_GroundTheory_Automorphic_coe_iwasawaHomeomorph_apply
import Theorems.hex_e5.hex_41.Thm_GroundTheory_Automorphic_diagUnipotentHomeomorph_apply
import Theorems.hex_a4.hex_54.Thm_GroundTheory_Automorphic_iwasawaDelta_one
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
import Theorems.hex_7d.hex_a9.Thm_PositivityTheory_KB_MomentRationality_RedGL_exists_bound_omega
import Theorems.hex_a5.hex_51.Thm_PositivityTheory_KB_MomentRationality_RedGL_exists_finset_cosets
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.AdelicGLn.diagonal_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.Reduction.chamberCoords_castSucc
attribute [local simp] GroundTheory.Automorphic.Reduction.chamberCoords_last
attribute [local simp] GroundTheory.Automorphic.Reduction.coe_blockOneHom
attribute [local simp] GroundTheory.Automorphic.Reduction.coe_diagUnits
attribute [local simp] GroundTheory.Automorphic.Reduction.finAt_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.finEval_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.infAt_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.infEval_apply
attribute [local simp] GroundTheory.Automorphic.RestrictedProduct.matrixUnitsEquiv_apply
attribute [local simp] GroundTheory.Automorphic.coe_diagConj
attribute [local simp] GroundTheory.Automorphic.coe_iwasawaHomeomorph_apply
attribute [local simp] GroundTheory.Automorphic.diagUnipotentHomeomorph_apply
attribute [local simp] GroundTheory.Automorphic.iwasawaDelta_one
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
noncomputable section
set_option linter.unusedSectionVars false
open NumberField NumberField.InfinitePlace Matrix UpperTheory.V.KT UpperTheory.V.KL GroundTheory.Automorphic
open scoped NumberField.AdeleRing
open PositivityTheory PositivityTheory.KB
open MomentRationality MomentRationality.RedGL MomentRationality.Cz.Arch
namespace PositivityTheory.KB
theorem _root_.solution : SRedGL := by
  intro L _ _ hTC N hN
  haveI := hTC
  obtain ⟨ω, hωc, hωB, t, ht, hS⟩ := Reduction.exists_siegelSet (K := L) N
  obtain ⟨M0, hM0, hM⟩ := exists_bound_omega hωc
  let C : Set (AdelicGLn.FiniteAdelicGL L N) :=
    (fun p : AdelicGLn.AdelicGL L N × AdelicGLn.AdelicGL L N => (AdelicGLn.prodEquiv L N (p.1 * p.2)).2) ''
      (ω ×ˢ ((Reduction.maxCompact : Subgroup (AdelicGLn.AdelicGL L N)) : Set (AdelicGLn.AdelicGL L N)))
  have hCc : IsCompact C :=
    (hωc.prod Reduction.isCompact_maxCompact).image
      (continuous_snd.comp ((AdelicGLn.prodEquiv L N).continuous.comp continuous_mul))
  obtain ⟨R, hR⟩ := exists_finset_cosets hCc
  classical
  refine ⟨R.image (·⁻¹), M0 + 1, t, by linarith, ht, ?_⟩
  intro x
  let e : ∀ w : InfinitePlace L, w.Completion ≃+* ℂ := fun w =>
    Completion.ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex w)
  let xC : (w : InfinitePlace L) → GL (Fin N) w.Completion := fun w =>
    Matrix.GeneralLinearGroup.map (e w).symm.toRingHom (x w)
  let gx : AdelicGLn.AdelicGL L N :=
    (AdelicGLn.prodEquiv L N).symm ((AdelicGLn.infiniteEquiv L N).symm xC, 1)
  have hgx : ∀ w, Reduction.infAt w gx = xC w := by
    intro w
    ext a b
    rw [Reduction.infAt_apply, ← AdelicGLn.prodEquiv_apply_fst, ← AdelicGLn.infiniteEquiv_apply]
    simp [gx]
  have hgx2 : (AdelicGLn.prodEquiv L N gx).2 = 1 := by simp [gx]
  obtain ⟨γ, hγ⟩ := hS gx
  obtain ⟨b, hbω, a, ⟨r, hr, hrt, rfl⟩, k, hk, hbak⟩ := hγ
  have hfin : ((AdelicGLn.prodEquiv L N) ((AdelicGLn.diagonal L N) γ)).2 ∈ C := by
    refine ⟨(b, k), ⟨hbω, hk⟩, ?_⟩
    have h1 := congrArg (fun G => (AdelicGLn.prodEquiv L N G).2) hbak
    simp only [map_mul, Prod.snd_mul, hgx2, mul_one, Reduction.prodEquiv_diagUnits_posIdele_snd] at h1
    simpa using h1.symm
  obtain ⟨g, hgR, δ, hδ⟩ := hR γ hfin
  refine ⟨δ, g⁻¹, Finset.mem_image.mpr ⟨g, hgR, rfl⟩, r, hr, hrt, ?_⟩
  intro w
  have hw : w.IsComplex := IsTotallyComplex.isComplex w
  obtain ⟨hU, hB1, hB2⟩ := ph_borel hw (hωB hbω) (hM b hbω w)
  refine ⟨ph hw ((Reduction.infAt w b : GL (Fin N) w.Completion) : Matrix (Fin N) (Fin N) w.Completion),
    hU, hB1, hB2, ph hw ((Reduction.infAt w k : GL (Fin N) w.Completion) : Matrix (Fin N) (Fin N) w.Completion),
    ph_mem_unitary hw (hk.1 w), ?_⟩
  have key := congrArg
    (fun G => ph hw ((Reduction.infAt w G : GL (Fin N) w.Completion) : Matrix (Fin N) (Fin N) w.Completion)) hbak
  simp only [Reduction.infAt_mul, Units.val_mul, map_mul, hgx] at key
  rw [ph_diag, ph_posIdele hw r hr] at key
  have hx : ph hw ((xC w : GL (Fin N) w.Completion) : Matrix (Fin N) (Fin N) w.Completion) =
      ((x w : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) := by
    ext i j
    rw [ph_apply]
    simp [xC, e]
  rw [hx] at key
  have hinv : (toK L N δ : Matrix (Fin N) (Fin N) L) =
      ((g⁻¹ : GL (Fin N) L) : Matrix (Fin N) (Fin N) L) * (γ : Matrix (Fin N) (Fin N) L) := by
    rw [hδ, Units.val_mul]
  show ((emb L N δ w : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) * ((x w : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) = _
  have hemb : ((emb L N δ w : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) =
      (toK L N δ : Matrix (Fin N) (Fin N) L).map w.embedding := rfl
  rw [hemb, hinv, Matrix.map_mul, Matrix.mul_assoc, key]
  simp only [Matrix.mul_assoc]
end PositivityTheory.KB
