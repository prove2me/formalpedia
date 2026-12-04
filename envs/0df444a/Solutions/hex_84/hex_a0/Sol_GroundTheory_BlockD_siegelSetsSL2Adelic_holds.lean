-- Prove2me | solution 1 for GroundTheory.BlockD.siegelSetsSL2Adelic_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T16:18:08.141593+00:00
-- url     : https://prove2.me/submissions/b230233e-5c5f-4787-a6b0-74f1cba7d643

import Mathlib
import Definitions.hex_ee.hex_4a.Def_Formalism_UnipotentAdelicQuotients_SiegelSetsSL2Adelic
import Definitions.hex_75.hex_0d.Def_GroundTheory_AutomorphicForms_ReductionSiegel
import Definitions.hex_39.hex_12.Def_GroundTheory_AutomorphicForms_ReductionSplitting
import Definitions.hex_be.hex_c3.Def_GroundTheory_IdeleRoots_ClassicalIdeles_ExistsPosBoundsOfIsCompact
import Theorems.hex_7c.hex_4a.Thm_GroundTheory_BlockD_exists_pos_bounds_of_isCompact
import Theorems.hex_8e.hex_87.Thm_GroundTheory_BlockD_mem_bounds_of_pow
import Theorems.hex_a1.hex_bd.Thm_GroundTheory_BlockD_extensionEmbedding_posIdele
import Theorems.hex_2e.hex_c3.Thm_GroundTheory_BlockD_det_diagonal_eq
import Theorems.hex_c6.hex_95.Thm_GroundTheory_BlockD_det_toGL
import Theorems.hex_a8.hex_6e.Thm_GroundTheory_BlockD_det_diagUnits_two
import Theorems.hex_43.hex_3c.Thm_GroundTheory_BlockD_posIdele_congr
import Theorems.hex_b6.hex_1a.Thm_GroundTheory_BlockD_posIdele_mul
import Theorems.hex_1e.hex_7c.Thm_GroundTheory_BlockD_posIdele_one
import Theorems.hex_45.hex_cc.Thm_GroundTheory_BlockD_adeleOfParts_posIdele
import Theorems.hex_ef.hex_6f.Thm_GroundTheory_Automorphic_AdelicGLn_continuous_det
import Theorems.hex_93.hex_70.Thm_GroundTheory_Automorphic_AdelicGLn_diagonal_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul
import Theorems.hex_14.hex_cc.Thm_GroundTheory_Automorphic_Reduction_coe_blockOneHom
import Theorems.hex_2d.hex_d9.Thm_GroundTheory_Automorphic_Reduction_coe_diagUnits
import Theorems.hex_59.hex_33.Thm_GroundTheory_Automorphic_Reduction_exists_siegelSet
import Theorems.hex_74.hex_aa.Thm_GroundTheory_Automorphic_Reduction_finAt_apply
import Theorems.hex_a0.hex_32.Thm_GroundTheory_Automorphic_Reduction_finEval_apply
import Theorems.hex_47.hex_cb.Thm_GroundTheory_Automorphic_Reduction_glNormOneSplitting_symm_apply
import Theorems.hex_9b.hex_81.Thm_GroundTheory_Automorphic_Reduction_ideleModule_posIdele
import Theorems.hex_44.hex_41.Thm_GroundTheory_Automorphic_Reduction_infAt_apply
import Theorems.hex_d1.hex_45.Thm_GroundTheory_Automorphic_Reduction_infEval_apply
import Theorems.hex_54.hex_e1.Thm_GroundTheory_Automorphic_Reduction_isCompact_maxCompact
import Theorems.hex_a5.hex_26.Thm_GroundTheory_Automorphic_RestrictedProduct_matrixUnitsEquiv_apply
import Theorems.hex_4d.hex_d9.Thm_GroundTheory_Automorphic_coe_iwasawaHomeomorph_apply
import Theorems.hex_e4.hex_d2.Thm_GroundTheory_Global_IdeleClassGroup_continuous_ideleModule
import Theorems.hex_b7.hex_a6.Thm_GroundTheory_Global_IdeleClassGroup_ideleModule_mk
import Theorems.hex_00.hex_9b.Thm_GroundTheory_Global_IdeleGroup_coe_finiteEmbedding
import Theorems.hex_16.hex_4a.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj
import Theorems.hex_04.hex_92.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj_diagonal
import Theorems.hex_4e.hex_63.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteEmbedding
import Theorems.hex_f3.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj
import Theorems.hex_cb.hex_99.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj_diagonal
import Theorems.hex_c7.hex_30.Thm_GroundTheory_Global_IdeleGroup_coe_standardOpenSubgroupEquiv_symm_apply
import Theorems.hex_f7.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_unitsToUnits
import Theorems.hex_90.hex_56.Thm_GroundTheory_Global_IdeleGroup_continuous_ideleModule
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
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.Reduction.coe_blockOneHom
attribute [local simp] GroundTheory.Automorphic.Reduction.coe_diagUnits
attribute [local simp] GroundTheory.Automorphic.Reduction.finAt_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.finEval_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.glNormOneSplitting_symm_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.infAt_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.infEval_apply
attribute [local simp] GroundTheory.Automorphic.RestrictedProduct.matrixUnitsEquiv_apply
attribute [local simp] GroundTheory.Automorphic.coe_iwasawaHomeomorph_apply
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
open NumberField IsDedekindDomain Topology Filter Set Matrix
open scoped NumberField.AdeleRing RestrictedProduct
open GroundTheory.Global GroundTheory.Global.IdeleGroup GroundTheory.Automorphic GroundTheory.Automorphic.Reduction
open GroundTheory GroundTheory.BlockD
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
namespace GroundTheory.BlockD
theorem _root_.solution : Formalism.D.siegelSetsSL2Adelic := by
  intro F _ _
  classical
  obtain ⟨ω, hω, hωB, t, ht, hsieg⟩ := exists_siegelSet (K := F) 2
  set d : ℕ := Module.finrank ℚ F with hd_def
  have hd : d ≠ 0 := Module.finrank_pos.ne'
  let fdet : AdelicGLn.AdelicGL F 2 → ℝ := fun h => (ideleModule F (AdelicGLn.det F 2 h) : ℝ)
  have hfdet : Continuous fdet :=
    continuous_subtype_val.comp ((continuous_ideleModule (K := F)).comp (AdelicGLn.continuous_det F 2))
  have hfpos : ∀ h, 0 < fdet h := fun h => (ideleModule F (AdelicGLn.det F 2 h)).2
  obtain ⟨lb, ub, hlb, hub, hbnd⟩ := exists_pos_bounds_of_isCompact hω hfdet hfpos
  obtain ⟨lk, uk, hlk, huk, hknd⟩ :=
    exists_pos_bounds_of_isCompact (isCompact_maxCompact (K := F) (n := 2)) hfdet hfpos
  set L : ℝ := √(min 1 (ub * uk)⁻¹) with hL
  set U : ℝ := √(max 1 (lb * lk)⁻¹) with hU
  let SZ : Set {r : ℝ // 0 < r} := {s | L ≤ s.1 ∧ s.1 ≤ U}
  have hLpos : 0 < L := Real.sqrt_pos.2 (lt_min one_pos (inv_pos.2 (mul_pos hub huk)))
  have hSZ : IsCompact SZ := by
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
    convert (isCompact_Icc : IsCompact (Set.Icc L U)) using 1
    ext x
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact hs
    · intro hx
      exact ⟨⟨x, hLpos.trans_le hx.1⟩, hx, rfl⟩
  let zA : {r : ℝ // 0 < r} → 𝔸[F] := fun s => ((posIdeleHom F s : IdeleGroup F) : 𝔸[F])
  let zAi : {r : ℝ // 0 < r} → 𝔸[F] := fun s => (((posIdeleHom F s)⁻¹ : IdeleGroup F) : 𝔸[F])
  let kap : AdelicGLn.AdelicGL F 2 → 𝔸[F] := fun k => ((AdelicGLn.det F 2 k : IdeleGroup F) : 𝔸[F])
  let kapi : AdelicGLn.AdelicGL F 2 → 𝔸[F] :=
    fun k => (((AdelicGLn.det F 2 k)⁻¹ : IdeleGroup F) : 𝔸[F])
  have hzA : Continuous zA := Units.continuous_val.comp continuous_posIdeleHom
  have hzAi : Continuous zAi := Units.continuous_coe_inv.comp continuous_posIdeleHom
  have hkap : Continuous kap := Units.continuous_val.comp (AdelicGLn.continuous_det F 2)
  have hkapi : Continuous kapi := Units.continuous_coe_inv.comp (AdelicGLn.continuous_det F 2)
  let Φ : AdelicGLn.AdelicGL F 2 × {r : ℝ // 0 < r} × AdelicGLn.AdelicGL F 2 →
      Matrix (Fin 2) (Fin 2) 𝔸[F] := fun q =>
    !![(q.1 : Matrix (Fin 2) (Fin 2) 𝔸[F]) 0 0 * zA q.2.1,
        (q.1 : Matrix (Fin 2) (Fin 2) 𝔸[F]) 0 1 * zA q.2.1 * kap q.2.2;
      0, ((q.1⁻¹ : AdelicGLn.AdelicGL F 2) : Matrix (Fin 2) (Fin 2) 𝔸[F]) 0 0 * zAi q.2.1]
  let Ψ : AdelicGLn.AdelicGL F 2 → Matrix (Fin 2) (Fin 2) 𝔸[F] :=
    fun k => !![1, 0; 0, kapi k] * (k : Matrix (Fin 2) (Fin 2) 𝔸[F])
  have hB : ∀ i j, Continuous fun h : AdelicGLn.AdelicGL F 2 =>
      (h : Matrix (Fin 2) (Fin 2) 𝔸[F]) i j := fun i j => Units.continuous_val.matrix_elem i j
  have hBi : ∀ i j, Continuous fun h : AdelicGLn.AdelicGL F 2 =>
      ((h⁻¹ : AdelicGLn.AdelicGL F 2) : Matrix (Fin 2) (Fin 2) 𝔸[F]) i j :=
    fun i j => Units.continuous_coe_inv.matrix_elem i j
  have hΦ : Continuous Φ := by
    refine continuous_matrix fun i j => ?_
    fin_cases i <;> fin_cases j
    · exact ((hB 0 0).comp continuous_fst).mul (hzA.comp (continuous_fst.comp continuous_snd))
    · exact (((hB 0 1).comp continuous_fst).mul (hzA.comp (continuous_fst.comp continuous_snd))).mul
        (hkap.comp (continuous_snd.comp continuous_snd))
    · exact continuous_const
    · exact ((hBi 0 0).comp continuous_fst).mul (hzAi.comp (continuous_fst.comp continuous_snd))
  have hΨ : Continuous Ψ := by
    refine Continuous.matrix_mul ?_ Units.continuous_val
    refine continuous_matrix fun i j => ?_
    fin_cases i <;> fin_cases j
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const
    · exact hkapi
  refine ⟨Subtype.val ⁻¹' (Φ '' (ω ×ˢ SZ ×ˢ ((maxCompact (K := F) (n := 2) : Subgroup _) : Set (AdelicGLn.AdelicGL F 2)))),
    Subtype.val ⁻¹' (Ψ '' ((maxCompact (K := F) (n := 2) : Subgroup _) : Set (AdelicGLn.AdelicGL F 2))), √t, ?_, ?_, ?_,
    Real.sqrt_pos.2 ht, ?_⟩
  · exact Matrix.SpecialLinearGroup.isClosedEmbedding_val.isCompact_preimage
      ((hω.prod (hSZ.prod isCompact_maxCompact)).image hΦ)
  · rintro p ⟨q, -, hq⟩
    rw [← hq]
    simp [Φ]
  · exact Matrix.SpecialLinearGroup.isClosedEmbedding_val.isCompact_preimage
      (isCompact_maxCompact.image hΨ)
  · intro g
    obtain ⟨γ, b, hbω, a, ⟨r, hr, hrt, rfl⟩, k, hkK, heq⟩ := hsieg (Matrix.SpecialLinearGroup.toGL g)
    have hrt' : t * r 1 ≤ r 0 := hrt 0 1 rfl
    have hdetGL := congrArg (AdelicGLn.det F 2) heq
    rw [map_mul, map_mul, map_mul, det_diagonal_eq, det_toGL, mul_one, det_diagUnits_two] at hdetGL
    have hmod := congrArg (fun x : IdeleGroup F => (ideleModule F x : ℝ)) hdetGL
    simp only [map_mul, Positive.val_mul, ideleModule_diagonal, ideleModule_posIdele,
      Positive.val_one] at hmod
    have hb' := hbnd b hbω
    have hk' := hknd k hkK
    simp only [fdet] at hb' hk'
    set mb : ℝ := ((ideleModule F (AdelicGLn.det F 2 b) : {r : ℝ // 0 < r}) : ℝ) with hmb
    set mk : ℝ := ((ideleModule F (AdelicGLn.det F 2 k) : {r : ℝ // 0 < r}) : ℝ) with hmk
    have hmbpos : 0 < mb := (ideleModule F (AdelicGLn.det F 2 b)).2
    have hmkpos : 0 < mk := (ideleModule F (AdelicGLn.det F 2 k)).2
    have hxpos : 0 < r 0 * r 1 := mul_pos (hr 0) (hr 1)
    rw [← hd_def] at hmod
    have hxd : (r 0 * r 1) ^ d = (mb * mk)⁻¹ := by
      refine eq_inv_of_mul_eq_one_left ?_
      rw [mul_pow]
      linear_combination -hmod
    have hxb := mem_bounds_of_pow hd hxpos
      (hxd ▸ inv_anti₀ (mul_pos hmbpos hmkpos) (mul_le_mul hb'.2 hk'.2 hmkpos.le hub.le))
      (hxd ▸ inv_anti₀ (mul_pos hlb hlk) (mul_le_mul hb'.1 hk'.1 hlk.le hmbpos.le))
    set ρ : ℝ := √(r 0 * r 1) with hρdef
    have hρ : 0 < ρ := Real.sqrt_pos.2 hxpos
    have hLρ : L ≤ ρ := Real.sqrt_le_sqrt hxb.1
    have hρU : ρ ≤ U := Real.sqrt_le_sqrt hxb.2
    set s : ℝ := √(r 0 / r 1) with hsdef
    have hs : 0 < s := Real.sqrt_pos.2 (div_pos (hr 0) (hr 1))
    have hs' : 0 < s⁻¹ := inv_pos.2 hs
    have hts : √t ≤ s := Real.sqrt_le_sqrt ((le_div_iff₀ (hr 1)).2 hrt')
    have hρs : ρ * s = r 0 := by
      rw [hρdef, hsdef, ← Real.sqrt_mul hxpos.le, show r 0 * r 1 * (r 0 / r 1) = r 0 ^ 2 by
        field_simp [(hr 1).ne']]
      exact Real.sqrt_sq (hr 0).le
    have hρs' : ρ * s⁻¹ = r 1 := by
      rw [hρdef, hsdef, ← Real.sqrt_inv, ← Real.sqrt_mul hxpos.le, show r 0 * r 1 * (r 0 / r 1)⁻¹ = r 1 ^ 2 by
        field_simp [(hr 1).ne', (hr 0).ne']]
      exact Real.sqrt_sq (hr 1).le
    have e0 : (posIdele (r 0) (hr 0) : IdeleGroup F) = posIdele ρ hρ * posIdele s hs := by
      rw [posIdele_mul]
      exact posIdele_congr _ _ hρs.symm
    have e1 : (posIdele (r 1) (hr 1) : IdeleGroup F) = posIdele ρ hρ * posIdele s⁻¹ hs' := by
      rw [posIdele_mul]
      exact posIdele_congr _ _ hρs'.symm
    have e2 : (posIdele s hs : IdeleGroup F) * posIdele s⁻¹ hs' = 1 := by
      rw [posIdele_mul, ← posIdele_one]
      exact posIdele_congr _ _ (mul_inv_cancel₀ hs.ne')
    set B : Matrix (Fin 2) (Fin 2) 𝔸[F] := (b : Matrix (Fin 2) (Fin 2) 𝔸[F]) with hBdef
    set Bi : Matrix (Fin 2) (Fin 2) 𝔸[F] := ((b⁻¹ : AdelicGLn.AdelicGL F 2) : Matrix (Fin 2) (Fin 2) 𝔸[F])
      with hBidef
    have hb10 : B 1 0 = 0 := (hωB hbω : (b : Matrix (Fin 2) (Fin 2) 𝔸[F]).IsUpperTriangular)
      (show (0 : Fin 2) < 1 by decide)
    have hbinv : Bi 0 0 * B 0 0 = 1 := by
      have h := congrArg (fun h : AdelicGLn.AdelicGL F 2 => (h : Matrix (Fin 2) (Fin 2) 𝔸[F]) 0 0)
        (inv_mul_cancel b)
      simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, Units.val_one,
        Matrix.one_apply_eq] at h
      rw [← hBdef, ← hBidef, hb10, mul_zero, add_zero] at h
      exact h
    set z : 𝔸[F] := ((posIdele ρ hρ : IdeleGroup F) : 𝔸[F]) with hzdef
    set zi : 𝔸[F] := (((posIdele ρ hρ)⁻¹ : IdeleGroup F) : 𝔸[F]) with hzidef
    have hz : z * zi = 1 := Units.mul_inv _
    set σ : 𝔸[F] := ((posIdele s hs : IdeleGroup F) : 𝔸[F]) with hσdef
    set σ' : 𝔸[F] := ((posIdele s⁻¹ hs' : IdeleGroup F) : 𝔸[F]) with hσ'def
    have hσ : σ * σ' = 1 := by rw [hσdef, hσ'def, ← Units.val_mul, e2, Units.val_one]
    set κ : 𝔸[F] := ((AdelicGLn.det F 2 k : IdeleGroup F) : 𝔸[F]) with hκdef
    set κi : 𝔸[F] := (((AdelicGLn.det F 2 k)⁻¹ : IdeleGroup F) : 𝔸[F]) with hκidef
    have hκ : κ * κi = 1 := Units.mul_inv _
    set δ : F := (γ : Matrix (Fin 2) (Fin 2) F).det with hδdef
    have hδ : δ ≠ 0 := by
      rw [hδdef, ← Matrix.GeneralLinearGroup.val_det_apply]
      exact Units.ne_zero _
    have hdetA : algebraMap F 𝔸[F] δ = B 0 0 * B 1 1 * (z * σ * (z * σ')) * κ := by
      have h := congrArg Units.val hdetGL
      rw [e0, e1, Units.val_mul, Units.val_mul, Units.val_mul, Units.val_mul, Units.val_mul,
        IdeleGroup.coe_diagonal, AdelicGLn.coe_det, Matrix.det_fin_two, Matrix.GeneralLinearGroup.val_det_apply] at h
      rw [← hBdef, hb10, mul_zero, sub_zero] at h
      exact h
    have heqM : (γ : Matrix (Fin 2) (Fin 2) F).map (algebraMap F 𝔸[F]) * (g : Matrix (Fin 2) (Fin 2) 𝔸[F]) =
        B * Matrix.diagonal ![z * σ, z * σ'] * (k : Matrix (Fin 2) (Fin 2) 𝔸[F]) := by
      have h := congrArg (fun h : AdelicGLn.AdelicGL F 2 => (h : Matrix (Fin 2) (Fin 2) 𝔸[F])) heq
      simp only [Units.val_mul, coe_diagUnits] at h
      have hd2 : (fun i => ((posIdele (r i) (hr i) : IdeleGroup F) : 𝔸[F])) = ![z * σ, z * σ'] := by
        funext i
        fin_cases i
        · simp [e0, hzdef, hσdef]
        · simp [e1, hzdef, hσ'def]
      rw [hd2] at h
      exact h
    have he : algebraMap F 𝔸[F] δ⁻¹ * algebraMap F 𝔸[F] δ = 1 := by
      rw [← map_mul, inv_mul_cancel₀ hδ, map_one]
    have hX : Matrix.diagonal ![1, algebraMap F 𝔸[F] δ⁻¹] * (B * Matrix.diagonal ![z * σ, z * σ']) =
        !![B 0 0 * z, B 0 1 * z * κ; 0, Bi 0 0 * zi] * !![σ, 0; 0, σ'] * !![1, 0; 0, κi] := by
      ext i j
      fin_cases i <;> fin_cases j
      · simp [Matrix.mul_apply, Fin.sum_univ_two]
        ring
      · simp [Matrix.mul_apply, Fin.sum_univ_two]
        linear_combination (-(B 0 1 * z * σ')) * hκ
      · simp [Matrix.mul_apply, Fin.sum_univ_two, hb10]
      · simp [Matrix.mul_apply, Fin.sum_univ_two]
        have h1 : algebraMap F 𝔸[F] δ⁻¹ * B 1 1 * z * σ' * (B 0 0 * z * σ * κ) = 1 := by
          linear_combination (-(algebraMap F 𝔸[F] δ⁻¹)) * hdetA + he
        have h2 : Bi 0 0 * zi * σ' * κi * (B 0 0 * z * σ * κ) = 1 := by
          linear_combination (z * zi * (σ * σ') * (κ * κi)) * hbinv + (σ * σ' * (κ * κi)) * hz +
            (κ * κi) * hσ + hκ
        linear_combination (Bi 0 0 * zi * σ' * κi) * h1 -
          (algebraMap F 𝔸[F] δ⁻¹ * B 1 1 * z * σ') * h2
    let γ' : Matrix.SpecialLinearGroup (Fin 2) F :=
      ⟨Matrix.diagonal ![1, δ⁻¹] * (γ : Matrix (Fin 2) (Fin 2) F), by
        rw [Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_two, ← hδdef]
        simp [hδ]⟩
    have hdetP : (Φ (b, ⟨ρ, hρ⟩, k)).det = 1 := by
      show (!![B 0 0 * z, B 0 1 * z * κ; 0, Bi 0 0 * zi] : Matrix (Fin 2) (Fin 2) 𝔸[F]).det = 1
      rw [Matrix.det_fin_two_of]
      linear_combination (z * zi) * hbinv + hz
    have hdetK : (Ψ k).det = 1 := by
      show (!![1, 0; 0, κi] * (k : Matrix (Fin 2) (Fin 2) 𝔸[F])).det = 1
      rw [Matrix.det_mul, Matrix.det_fin_two_of, ← AdelicGLn.coe_det]
      linear_combination hκ
    refine ⟨Matrix.SpecialLinearGroup.map (algebraMap F 𝔸[F]) γ', ⟨γ', rfl⟩,
      ⟨Φ (b, ⟨ρ, hρ⟩, k), hdetP⟩, ⟨(b, ⟨ρ, hρ⟩, k), ⟨hbω, ⟨hLρ, hρU⟩, hkK⟩, rfl⟩, s, hts,
      ((posIdele s hs : IdeleGroup F) : 𝔸[F]).1, ((posIdele s⁻¹ hs' : IdeleGroup F) : 𝔸[F]).1,
      fun w => ⟨congrArg (fun x : 𝔸[F] => x.1 w) hσ, extensionEmbedding_posIdele s hs w⟩,
      ⟨Ψ k, hdetK⟩, ⟨k, hkK, rfl⟩, ?_⟩
    rw [adeleOfParts_posIdele, adeleOfParts_posIdele, ← hσdef, ← hσ'def,
      Matrix.SpecialLinearGroup.coe_mul]
    show ((Matrix.diagonal ![1, δ⁻¹] * (γ : Matrix (Fin 2) (Fin 2) F)).map (algebraMap F 𝔸[F])) *
        (g : Matrix (Fin 2) (Fin 2) 𝔸[F]) =
      !![B 0 0 * z, B 0 1 * z * κ; 0, Bi 0 0 * zi] * !![σ, 0; 0, σ'] *
        (!![1, 0; 0, κi] * (k : Matrix (Fin 2) (Fin 2) 𝔸[F]))
    rw [Matrix.map_mul, Matrix.mul_assoc, heqM, Matrix.diagonal_map (map_zero _), ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    have hdiag : (Matrix.diagonal fun m => algebraMap F 𝔸[F] (![1, δ⁻¹] m)) =
        Matrix.diagonal ![1, algebraMap F 𝔸[F] δ⁻¹] := by
      congr 1
      funext m
      fin_cases m <;> simp
    rw [hdiag, Matrix.mul_assoc (Matrix.diagonal ![1, algebraMap F 𝔸[F] δ⁻¹]) B, hX]
end GroundTheory.BlockD
