-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_BlockRange_glPart_eq_range_8dca072b6f74
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:46:04.353514+00:00
-- url     : https://prove2.me/submissions/69ecba6a-a792-4d7c-8972-c20f79e3b1dd

import Mathlib
import Definitions.hex_9d.hex_87.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FiniteDimensionalOfSlices
import Definitions.hex_a2.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBlockEmb
import Definitions.hex_f0.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LeviEqISupParts
import Definitions.hex_26.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockEmbNormalises
import Definitions.hex_e6.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_UnitaryAdelicUnipotentLift
import Theorems.hex_d2.hex_64.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_BlockRange_block_eq_5f4f4e03a74d
import Theorems.hex_ee.hex_1e.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_BlockRange_mem_glPart_6b9de2cb7d74
import Theorems.hex_b4.hex_bf.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_BlockRange_exists_of_mem_aee99fc10e37
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_5f.hex_f0.Thm_GlobalTheory_AdelicU_matHom_injective
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Published GlobalTheory.Published.AutFin GlobalTheory.StdPar GlobalTheory.ThK.SmoothLev GlobalTheory.CompanionTheory.Hypotheses₂.ConstFin GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart
open GlobalTheory.UAut GlobalTheory.AdelicU GlobalTheory.SiegelSet
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.BlockRange
open GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.Comm
namespace GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.BlockRange
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [IsTotallyComplex E] [Algebra F E]
    (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (n : ℕ) (J : Matrix (Fin n) (Fin n) E), IsHermND σ J →
    ∀ (r : ℕ) (X Y : Matrix (Fin n) (Fin r) E), IsWittFrame σ J X Y →
    ∀ (T : Finset (Fin r)) (k : Fin r), k ∈ T → ∀ (l d : ℕ) (h : l + d ≤ r) (ι : GlobalTheory.CuspRep.GA E d →* GAd σ J),
      GlobalTheory.BlockForms.IsBlockEmb σ J X Y h ι → k.val + 1 = l + d → 1 ≤ d →
      (∀ j : Fin r, l ≤ j.val → j.val + 1 < l + d → j ∉ T) → (l = 0 ∨ ∃ p ∈ T, p.val + 1 = l) →
      glPart σ J X Y T k = ι.range := by
  intro F E _ _ _ _ _ _ σ hCM n J hJ r X Y hW T k hkT l d h ι hemb hk hd hT hl
  obtain ⟨Φ, jj, _, _, _, _, hι⟩ := hemb
  have hB : block T k = Set.range (bIdx h) := block_eq h hk hd hT hl
  have hT1 : ∀ k' ∈ T, k'.val + 1 ≤ l ∨ l + d ≤ k'.val + 1 := fun k' hk' => by
    by_contra c
    push_neg at c
    exact hT k' (by omega) (by omega) hk'
  have hblk : ∀ g, IsBlockPoint σ J X Y h (ι g) := fun g => ⟨_, _, hι g⟩
  refine le_antisymm (fun m hm => ?_) ?_
  · obtain ⟨A, hA⟩ := exists_of_mem hCM hJ hW hkT hk hB hm
    have hmap : ∀ C : GL (Fin d) (AF F ⊗[F] E),
        (Matrix.GeneralLinearGroup.map (Φ : AF F ⊗[F] E →+* _) C).1.map Φ.symm = C.1 := fun C =>
      Matrix.ext fun i j => Φ.symm_apply_apply _
    refine ⟨Matrix.GeneralLinearGroup.map (Φ : AF F ⊗[F] E →+* _) A, ?_⟩
    refine GlobalTheory.AdelicU.matHom_injective (AF F) σ J (Units.ext ?_)
    rw [hι, hA, ← map_inv, hmap, hmap]
  · rintro _ ⟨g, rfl⟩
    exact mem_glPart hCM hJ hW hB hT1 (hblk g) (map_inv ι g ▸ hblk g⁻¹)
end GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.BlockRange
