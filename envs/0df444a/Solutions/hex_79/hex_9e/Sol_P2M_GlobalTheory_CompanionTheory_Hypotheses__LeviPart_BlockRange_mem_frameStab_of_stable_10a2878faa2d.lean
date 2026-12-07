-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_BlockRange_mem_frameStab_of_stable_10a2878faa2d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:34:51.120477+00:00
-- url     : https://prove2.me/submissions/53dbeb59-321a-46ca-822e-34736220922f

import Mathlib
import Definitions.hex_9d.hex_87.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FiniteDimensionalOfSlices
import Definitions.hex_a2.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBlockEmb
import Definitions.hex_f0.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LeviEqISupParts
import Definitions.hex_26.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockEmbNormalises
import Definitions.hex_e6.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_UnitaryAdelicUnipotentLift
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_58.hex_09.Thm_GlobalTheory_StdPar_mem_colSpan_iff
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_mul
attribute [local simp] GlobalTheory.LFun.val_one



set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Published GlobalTheory.Published.AutFin GlobalTheory.StdPar GlobalTheory.ThK.SmoothLev GlobalTheory.CompanionTheory.Hypotheses₂.ConstFin GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart
open GlobalTheory.UAut GlobalTheory.AdelicU GlobalTheory.SiegelSet
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.BlockRange
open GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.Comm
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {r : ℕ}
namespace GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.BlockRange
theorem _root_.solution {Z : Matrix (Fin n) (Fin r) E} {k : Fin r} {L : Matrix (Fin (k.val + 1)) (Fin n) E}
    (hL : L * initCols Z k = 1) {g : GAd σ J}
    (h1 : ∀ y ∈ colSpan F Z {i | i ≤ k}, (GlobalTheory.AdelicU.matHom (AF F) σ J g).1 *ᵥ y ∈ colSpan F Z {i | i ≤ k})
    (h2 : ∀ y ∈ colSpan F Z {i | i ≤ k}, (GlobalTheory.AdelicU.matHom (AF F) σ J g⁻¹).1 *ᵥ y ∈ colSpan F Z {i | i ≤ k}) :
    g ∈ frameStab σ J (initCols Z k) ⊤ := by
  have hL' : adMat F L * adMat F (initCols Z k) = 1 := by
    rw [← Matrix.map_mul, hL, Matrix.map_one _ (map_zero _) (map_one _)]
  have key : ∀ u : GAd σ J, (∀ y ∈ colSpan F Z {i | i ≤ k}, (GlobalTheory.AdelicU.matHom (AF F) σ J u).1 *ᵥ y ∈ colSpan F Z {i | i ≤ k}) →
      ∃ B : Matrix (Fin (k.val + 1)) (Fin (k.val + 1)) (AF F ⊗[F] E),
        (GlobalTheory.AdelicU.matHom (AF F) σ J u).1 * adMat F (initCols Z k) = adMat F (initCols Z k) * B := fun u hu => by
    refine ⟨adMat F L * ((GlobalTheory.AdelicU.matHom (AF F) σ J u).1 * adMat F (initCols Z k)), ?_⟩
    ext p i
    have hc : adMat F (initCols Z k) *ᵥ Pi.single i 1 ∈ colSpan F Z {i | i ≤ k} := mem_colSpan_iff.2 ⟨_, rfl⟩
    obtain ⟨a, ha⟩ := mem_colSpan_iff.1 (hu _ hc)
    have e1 : ((GlobalTheory.AdelicU.matHom (AF F) σ J u).1 * adMat F (initCols Z k)) *ᵥ Pi.single i 1 = adMat F (initCols Z k) *ᵥ a := by
      rw [ha, mulVec_mulVec]
    have e2 : (adMat F (initCols Z k) * (adMat F L * ((GlobalTheory.AdelicU.matHom (AF F) σ J u).1 * adMat F (initCols Z k)))) *ᵥ Pi.single i 1 =
        adMat F (initCols Z k) *ᵥ a := by
      rw [← mulVec_mulVec, ← mulVec_mulVec, e1, mulVec_mulVec a (adMat F L), hL', one_mulVec]
    have := congrFun (e1.trans e2.symm) p
    rwa [mulVec_single_one, mulVec_single_one] at this
  obtain ⟨B, a1⟩ := key g h1
  obtain ⟨B', a2⟩ := key g⁻¹ h2
  have e3 : (GlobalTheory.AdelicU.matHom (AF F) σ J g⁻¹).1 * (GlobalTheory.AdelicU.matHom (AF F) σ J g).1 = 1 := by
    rw [← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one]
  have e4 : (GlobalTheory.AdelicU.matHom (AF F) σ J g).1 * (GlobalTheory.AdelicU.matHom (AF F) σ J g⁻¹).1 = 1 := by
    rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
  have canc : ∀ D : Matrix (Fin (k.val + 1)) (Fin (k.val + 1)) (AF F ⊗[F] E),
      adMat F (initCols Z k) * D = adMat F (initCols Z k) → D = 1 := fun D e => by
    have : adMat F L * (adMat F (initCols Z k) * D) = adMat F L * adMat F (initCols Z k) := by rw [e]
    rwa [← Matrix.mul_assoc, hL', Matrix.one_mul] at this
  have hB'B : B' * B = 1 := canc _ (by
    rw [← Matrix.mul_assoc, ← a2, Matrix.mul_assoc, ← a1, ← Matrix.mul_assoc, e3, Matrix.one_mul])
  have hBB' : B * B' = 1 := canc _ (by
    rw [← Matrix.mul_assoc, ← a1, Matrix.mul_assoc, ← a2, ← Matrix.mul_assoc, e4, Matrix.one_mul])
  exact ⟨⟨B, B', hBB', hB'B⟩, trivial, a1⟩
end GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.BlockRange
