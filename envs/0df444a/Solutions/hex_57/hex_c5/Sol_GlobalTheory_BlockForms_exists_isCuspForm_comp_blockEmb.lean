-- Prove2me | solution 1 for GlobalTheory.BlockForms.exists_isCuspForm_comp_blockEmb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:31:55.640548+00:00
-- url     : https://prove2.me/submissions/789558b9-413d-4664-92d7-97fa0fceb87f

import Mathlib
import Definitions.hex_1a.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaxCompactBlockLeviSecondStatement
import Definitions.hex_0c.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspFormBlockEmbLeftInvariant
import Definitions.hex_12.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousOfIsBlockEmb
import Definitions.hex_c6.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KinfFinite
import Definitions.hex_b4.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZfinOfKnownTheorems
import Definitions.hex_6b.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspBlockConstantTermVanishingStatement
import Definitions.hex_02.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspBlockConstantTermFormulaStatement
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_99.hex_b9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsGenericIffIsGenericFor_8a4406ca3ef79c9c
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_a6.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviBlockSizesSum
import Definitions.hex_52.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittRankLeSkewSignature
import Definitions.hex_3b.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsSplitChartSplitChart
import Definitions.hex_ca.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasureFundDomLtTop
import Definitions.hex_77.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripSizesSum
import Definitions.hex_a2.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBlockEmb
import Definitions.hex_16.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaxCompactCuspRepBlockEmbedding
import Theorems.hex_c7.hex_ee.Thm_Formalism_L2_DIV_CoF_val_injective
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_da.hex_cc.Thm_GlobalTheory_BlockLevel_isOpen_rightInv_finGL
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_88.hex_8b.Thm_GlobalTheory_CuspBlockLeft_cuspForm_blockEmb_left_invariant
import Theorems.hex_49.hex_94.Thm_GlobalTheory_CuspBlockZfin_zfin_of_classicalTheorems
import Theorems.hex_67.hex_f1.Thm_GlobalTheory_CuspKinfFin_kinf_finite
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_fb.hex_5d.Thm_GlobalTheory_T_cusp_block_constant_term_formula
import Theorems.hex_39.hex_40.Thm_GlobalTheory_T_cusp_block_constant_term_vanishing
import Theorems.hex_74.hex_98.Thm_GlobalTheory_T_isCuspOn_translate_mem_sm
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
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.LeviBlockExponent GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
  GlobalTheory.UAut GlobalTheory.SiegelSet GlobalTheory.ThK.SquareIntegrability GlobalTheory.CuspBlock GlobalTheory.LFun.SplitTie
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.BlockForms
namespace GlobalTheory.BlockForms
theorem _root_.solution : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [IsTotallyComplex E] [Algebra F E]
    (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (n : ℕ) (J : Matrix (Fin n) (Fin n) E), IsHermND σ J →
    ∀ (r : ℕ) (Xf Yf : Matrix (Fin n) (Fin r) E), IsWittFrame σ J Xf Yf → ∀ (K : Subgroup (GAd σ J)), IsMaxCpt σ J K →
    ∀ (S : Finset (Fin r)) (l d : ℕ) (h : l + d ≤ r) (ι : GlobalTheory.CuspRep.GA E d →* GAd σ J), GlobalTheory.BlockForms.IsBlockEmb σ J Xf Yf h ι →
      1 ≤ d → (∀ j : Fin r, l ≤ j.val → j.val + 1 < l + d → j ∉ S) → (∃ k ∈ S, k.val + 1 = l + d) →
      (l = 0 ∨ ∃ p ∈ S, p.val + 1 = l) →
      ∀ (ψ : GAd σ J → ℂ), GlobalTheory.StdPar.IsCuspOn σ J Xf Yf S K ψ → ∀ g₀ : GAd σ J,
        (∀ k : GlobalTheory.CuspRep.Kinf E d, g₀⁻¹ * ι (GlobalTheory.CuspRep.infGL E d (Unitary.toUnits k)) * g₀ ∈ K) →
        ∃ f : GlobalTheory.CuspRep.Sm E d, (∀ x, f.1 x = ψ (ι x * g₀)) ∧ GlobalTheory.CuspRep.IsCuspForm f := by
  intro hP F E _ _ _ _ _ _ σ hσ n J hJ r Xf Yf hW K hK S l d h ι hι hd h1 h2 h3 ψ hψ g₀ hg₀
  let f : GlobalTheory.CuspRep.Sm E d := ⟨fun x => ψ (ι x * g₀), GlobalTheory.T.isCuspOn_translate_mem_sm F E σ hσ n J hJ r Xf Yf hW K hK S l d h ι hι hd h1 h2 h3 ψ hψ g₀ hg₀⟩
  refine ⟨f, fun _ => rfl, ⟨⟨GlobalTheory.CuspBlockLeft.cuspForm_blockEmb_left_invariant F E σ hσ n J hJ r Xf Yf hW K hK S l d h ι hι hd h1 h2 h3 ψ hψ g₀ hg₀, ?_, ?_, GlobalTheory.CuspBlockZfin.zfin_of_classicalTheorems hP F E σ hσ n J hJ r Xf Yf hW K hK S l d h ι hι hd h1 h2 h3 ψ hψ g₀ hg₀ f (fun _ => rfl), GlobalTheory.T.cusp_block_constant_term_vanishing F E σ hσ n J hJ r Xf Yf hW K hK S l d h ι hι hd h1 h2 h3 ψ hψ g₀ hg₀⟩, GlobalTheory.T.cusp_block_constant_term_formula F E σ hσ n J hJ r Xf Yf hW K hK S l d h ι hι hd h1 h2 h3 ψ hψ g₀ hg₀⟩⟩
  · have e : {k | GlobalTheory.CuspRep.finRep E d k f = f} = {k : GL (Fin d) (GlobalTheory.CuspRep.Af E) | ∀ g, ψ (ι (g * GlobalTheory.CuspRep.finGL E d k) * g₀) = ψ (ι g * g₀)} :=
      Set.ext fun k => ⟨fun e g => congrFun (congrArg Subtype.val e) g, fun e => Subtype.ext (funext e)⟩
    rw [e]
    exact GlobalTheory.BlockLevel.isOpen_rightInv_finGL F E σ hσ n J hJ r Xf Yf hW K hK S l d h ι hι hd h1 h2 h3 ψ hψ g₀ hg₀
  · have e : (Submodule.span ℂ (Set.range fun k => GlobalTheory.CuspRep.cptRep E d k f)).map (GlobalTheory.CuspRep.Sm E d).subtype =
        Submodule.span ℂ (Set.range fun k : GlobalTheory.CuspRep.Kinf E d => fun g : GlobalTheory.CuspRep.GA E d => ψ (ι (g * GlobalTheory.CuspRep.infGL E d (Unitary.toUnits k)) * g₀)) := by
      rw [Submodule.map_span, ← Set.range_comp]
      rfl
    have := GlobalTheory.CuspKinfFin.kinf_finite F E σ hσ n J hJ r Xf Yf hW K hK S l d h ι hι hd h1 h2 h3 ψ hψ g₀ hg₀
    rw [← e] at this
    exact LinearEquiv.finiteDimensional (Submodule.equivMapOfInjective (GlobalTheory.CuspRep.Sm E d).subtype Subtype.val_injective
      (Submodule.span ℂ (Set.range fun k => GlobalTheory.CuspRep.cptRep E d k f))).symm
end GlobalTheory.BlockForms
