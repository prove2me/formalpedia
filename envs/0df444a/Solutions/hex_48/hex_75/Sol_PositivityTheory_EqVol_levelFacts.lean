-- Prove2me | solution 1 for PositivityTheory.EqVol.levelFacts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:46:16.224977+00:00
-- url     : https://prove2.me/submissions/9e41048a-72c5-49f9-89f1-d7bf7b0b168e

import Definitions.hex_42.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PowEqOneOfIsIntegralOfMulComplexConjEqOneAlt
import Definitions.hex_63.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_RootOfUnityEqOneOfSubOneMemSpan
import Definitions.hex_f2.hex_07.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MemIdealSmulTopIffForallDual
import Definitions.hex_87.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IdealInfSmulTopOfProjective
import Definitions.hex_20.hex_d0.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_DiagMulVecTmul
import Definitions.hex_4d.hex_bc.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_InfSpanNeBot
import Definitions.hex_24.hex_fc.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_RmulScalOne
import Theorems.hex_73.hex_41.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_DetMod_mem_of_smul_le
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_bc.hex_05.Thm_GroundTheory_Automorphic_conj_conj
import Theorems.hex_00.hex_9b.Thm_GroundTheory_Global_IdeleGroup_coe_finiteEmbedding
import Theorems.hex_16.hex_4a.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj
import Theorems.hex_04.hex_92.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj_diagonal
import Theorems.hex_4e.hex_63.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteEmbedding
import Theorems.hex_f3.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj
import Theorems.hex_cb.hex_99.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj_diagonal
import Theorems.hex_a4.hex_30.Thm_GroundTheory_Global_IdeleGroup_finiteAdeleSingle_apply_self
import Theorems.hex_01.hex_52.Thm_GroundTheory_Global_IdeleGroup_finiteProj_finiteEmbedding
import Theorems.hex_75.hex_53.Thm_GroundTheory_Global_IdeleGroup_finiteUnitsEquiv_apply
import Theorems.hex_c6.hex_e8.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_infiniteEmbedding
import Theorems.hex_df.hex_db.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_fst
import Theorems.hex_13.hex_87.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_snd
import Theorems.hex_58.hex_1c.Thm_GroundTheory_Global_RestrictedProduct_continuousUnitsEquiv_apply
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
import Theorems.hex_5a.hex_99.Thm_PositivityTheory_EqVol_conj_congGrp
import Theorems.hex_3d.hex_33.Thm_PositivityTheory_EqVol_exists_smul_mem
import Theorems.hex_1a.hex_e2.Thm_PositivityTheory_EqVol_mem_conjBy
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_c8.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_exists_smul_mem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] GroundTheory.Automorphic.conj_conj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteAdeleSingle_apply_self
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_snd
attribute [local simp] GroundTheory.Global.RestrictedProduct.continuousUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero



set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.EqVol
open Matrix NumberField MeasureTheory GlobalTheory.CompanionTheory.Ar.Cmp ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up
  ReciprocityTheory.L2DbarEstimates
namespace PositivityTheory.EqVol
theorem _root_.solution : LevelFacts := by
  intro F E _ _ _ _ _ N c J Λ 𝔞 hΛ hJ
  refine ⟨fun hN γ hγ ⟨s, hs⟩ => ?_, fun J₀ a Λ₀ ha hm => ?_⟩
  · rcases Nat.eq_zero_or_pos N with rfl | hN0
    · exact Units.ext (Subsingleton.elim _ _)
    · let i : Fin N := ⟨0, hN0⟩
      let p : (Fin N → E) →ₗ[𝓞 E] E := LinearMap.proj i
      have hss : s * c s = 1 := by
        have h : (γ : Matrix (Fin N) (Fin N) E)ᵀ * J * (γ : Matrix (Fin N) (Fin N) E).map c.toRingHom = J := hγ.1
        have e : (s • (1 : Matrix (Fin N) (Fin N) E)).map c.toRingHom = c s • (1 : Matrix (Fin N) (Fin N) E) := by
          ext i j
          by_cases h : i = j <;> simp [h]
        rw [hs, e] at h
        simp only [transpose_smul, transpose_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
          smul_smul] at h
        have h2 := congrArg (fun M => (M * J⁻¹) i i) h
        simp only [Matrix.smul_mul, Matrix.mul_nonsing_inv J hJ, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
          mul_one] at h2
        rw [mul_comm, h2]
      obtain ⟨m, hm, hm'⟩ := exists_smul_mem hΛ (Pi.single i 1)
      obtain ⟨a, ha, e⟩ := GlobalTheory.CompanionTheory.Ar.Cmp.DetMod.mem_of_smul_le (Λ.map p)
        (FractionalIdeal.isFractional_of_fg (hΛ.1.map p))
        (fun h0 => by
          have : p ((m : E) • Pi.single i 1) ∈ Λ.map p := Submodule.mem_map_of_mem hm'
          rw [h0] at this
          simp [p, hm] at this) 𝔞 (s - 1) (by
          rintro _ ⟨x, hx, rfl⟩
          have h := Submodule.mem_map_of_mem (f := p) (show _ ∈ 𝔞 • Λ from hγ.2.2 x hx)
          rw [Submodule.map_smul'', hs] at h
          simpa [p, sub_mul, smul_mulVec] using h)
      have e' : ((1 + a : 𝓞 E) : E) = s := by
        have : algebraMap (𝓞 E) E a = s - 1 := by first | exact e | exact e.symm
        show algebraMap (𝓞 E) E (1 + a) = s
        rw [map_add, map_one, this]
        ring
      have h5 := hN (1 + a) (by rw [e']; exact hss) (by simpa using ha)
      refine Units.ext ?_
      rw [hs, ← e', h5]
      simp
  · have hmap : Λ₀ = Λ.map ((Matrix.mulVecLin (a : Matrix (Fin N) (Fin N) E)).restrictScalars (𝓞 E)) := by
      ext y
      refine ⟨fun hy => ⟨((a⁻¹ : GL (Fin N) E) : Matrix (Fin N) (Fin N) E) *ᵥ y, (hm _).2 ?_, ?_⟩, ?_⟩
      · rwa [mulVec_mulVec, Units.mul_inv, one_mulVec]
      · show (a : Matrix (Fin N) (Fin N) E) *ᵥ (((a⁻¹ : GL (Fin N) E) : Matrix (Fin N) (Fin N) E) *ᵥ y) = y
        rw [mulVec_mulVec, Units.mul_inv, one_mulVec]
      · rintro ⟨x, hx, rfl⟩
        exact (hm x).1 hx
    have h2 : ∀ x, x ∈ (𝔞 • Λ).toAddSubgroup ↔ (a : Matrix (Fin N) (Fin N) E) *ᵥ x ∈ (𝔞 • Λ₀).toAddSubgroup := by
      intro x
      rw [hmap, ← Submodule.map_smul'']
      refine ⟨fun h => ⟨x, h, rfl⟩, ?_⟩
      rintro ⟨y, hy, e⟩
      have e' : (a : Matrix (Fin N) (Fin N) E) *ᵥ y = (a : Matrix (Fin N) (Fin N) E) *ᵥ x := e
      have := congrArg (fun v => ((a⁻¹ : GL (Fin N) E) : Matrix (Fin N) (Fin N) E) *ᵥ v) e'
      simp only [mulVec_mulVec, Units.inv_mul, one_mulVec] at this
      exact this ▸ hy
    ext k
    rw [mem_conjBy]
    refine and_congr ?_ (conj_congGrp a hm h2 k)
    have hk : (a : Matrix (Fin N) (Fin N) E) * ((a⁻¹ * k * a : GL (Fin N) E) : Matrix (Fin N) (Fin N) E) = k * a := by
      rw [← Units.val_mul, ← Units.val_mul, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
    have e1 : ((a⁻¹ * k * a : GL (Fin N) E) : Matrix (Fin N) (Fin N) E)ᵀ * J *
        ((a⁻¹ * k * a : GL (Fin N) E) : Matrix (Fin N) (Fin N) E).map c.toRingHom =
        (a : Matrix (Fin N) (Fin N) E)ᵀ * ((k : Matrix (Fin N) (Fin N) E)ᵀ * J₀ *
          (k : Matrix (Fin N) (Fin N) E).map c.toRingHom) * (a : Matrix (Fin N) (Fin N) E).map c.toRingHom := by
      rw [← ha]
      calc _ = ((a : Matrix (Fin N) (Fin N) E) * ((a⁻¹ * k * a : GL (Fin N) E) : Matrix (Fin N) (Fin N) E))ᵀ * J₀ *
          ((a : Matrix (Fin N) (Fin N) E) * ((a⁻¹ * k * a : GL (Fin N) E) : Matrix (Fin N) (Fin N) E)).map
            c.toRingHom := by simp only [transpose_mul, Matrix.map_mul, Matrix.mul_assoc]
        _ = _ := by rw [hk]; simp only [transpose_mul, Matrix.map_mul, Matrix.mul_assoc]
    show _ * J * _ = J ↔ _ * J₀ * _ = J₀
    rw [e1]
    conv_lhs => rw [← ha]
    refine ⟨fun h => ?_, fun h => by rw [h]⟩
    have u1 : IsUnit (a : Matrix (Fin N) (Fin N) E)ᵀ := (Matrix.isUnit_transpose _).2 a.isUnit
    have u2 : IsUnit ((a : Matrix (Fin N) (Fin N) E).map c.toRingHom) := a.isUnit.map c.toRingHom.mapMatrix
    exact u1.mul_left_cancel (u2.mul_right_cancel h)
end PositivityTheory.EqVol
