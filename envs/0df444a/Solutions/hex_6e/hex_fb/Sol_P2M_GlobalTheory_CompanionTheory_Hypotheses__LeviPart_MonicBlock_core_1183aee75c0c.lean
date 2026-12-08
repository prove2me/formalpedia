-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_MonicBlock_core_1183aee75c0c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T01:35:29.595486+00:00
-- url     : https://prove2.me/submissions/f11f6a4e-d552-4e44-943f-6145a1267df8

import Mathlib
import Definitions.hex_9d.hex_87.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FiniteDimensionalOfSlices
import Definitions.hex_a2.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBlockEmb
import Definitions.hex_02.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSmoothAutomorphicFunctionTranslateAtRealPlace
import Definitions.hex_5b.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RightTranslateCommutesCenterAction
import Definitions.hex_b3.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_GodementSectionSmoothBounded
import Definitions.hex_7b.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DiscreteSpectrumOfResidual
import Definitions.hex_b0.hex_65.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCI
import Definitions.hex_d0.hex_45.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CapelliConstantTermVanishing
import Definitions.hex_26.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockEmbNormalises
import Definitions.hex_3d.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_GlRelationsDerivativePreservedStatement
import Definitions.hex_8b.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_GelfandEigenvalueCasimirScalarStatement
import Definitions.hex_96.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AutomorphicFunctionRestrictBlockStatement
import Definitions.hex_15.hex_18.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_BlockEmbeddingAdaptedBasisStatement
import Definitions.hex_fe.hex_51.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AdaptedBasisBlockEntriesStatement
import Definitions.hex_ab.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AdaptedBasisConjugateZeroEntriesStatement
import Definitions.hex_9d.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ConjugatedMatrixUnitEntriesStatement
import Definitions.hex_88.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_OrthogonalSubspaceWittFrameExtensionStatement
import Definitions.hex_80.hex_82.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_DerEndMemLeftInv
import Theorems.hex_d9.hex_64.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_MonicBlock_qdet_intertwine_174b6167e7d3
import Theorems.hex_82.hex_97.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_MonicBlock_aeval_intertwine_94d705ec4fde
import Theorems.hex_29.hex_9c.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_MonicBlock_sum_sizes_3715660dd9a8
import Theorems.hex_3e.hex_ec.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_MonicBlock_std_val_b6b938dcdcd6
import Theorems.hex_5c.hex_f0.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_MonicBlock_cut_of_blk_5661683b6572
import Theorems.hex_36.hex_e5.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_MonicBlock_derEnd_mem_leftInv_bfbbb8591db2
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_42.hex_f6.Thm_GlobalTheory_BlockCap_qdet_intertwine
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_0a.hex_11.Thm_GlobalTheory_Eis_EisCoeffAt_leftInv
import Theorems.hex_35.hex_72.Thm_GlobalTheory_Eis_EisValueAt_leftInv
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_63.hex_9e.Thm_GlobalTheory_T_gelfand_eigenvalue_casimir_scalar
import Theorems.hex_7b.hex_a4.Thm_GlobalTheory_T_gl_relations_derivative_preserved
import Theorems.hex_cd.hex_c0.Thm_GlobalTheory_T_gl_relations_triangular_annihilation
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_a4.hex_a9.Thm_GlobalTheory_UAut_IsConstTermOn_leftInv
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_cb.hex_e4.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_ck
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Published GlobalTheory.Published.AutFin GlobalTheory.StdPar GlobalTheory.ThK.SmoothLev GlobalTheory.CompanionTheory.Hypotheses₂.ConstFin GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart
open GlobalTheory.UAut GlobalTheory.AdelicU GlobalTheory.SiegelSet
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.MonicBlock
variable {D : D7} {θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)} {V : HSp D}
open GlobalTheory.CuspRep
namespace GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.MonicBlock
theorem _root_.solution [IsTotallyComplex D.host.E] (hθ : IsInfFam θ) {m : ℕ} {X : Matrix (Fin V.rank) (Fin m) D.host.E} (T : Finset (Fin m))
    {l d : ℕ} (ι : GlobalTheory.CuspRep.GA D.host.E d →* GA D V) (hN : 2 * (l + d) ≤ V.rank)
    (hsm : ∀ F : GlobalTheory.Mem.AutSpace.SmFun θ V, (fun x => F.1 (ι x)) ∈ Sm D.host.E d)
    (τ' : D.what₂.Tau) (τ : D.host.E →+* ℂ) (ck : ℕ → ℂ)
    (M : Fin V.rank → Fin V.rank → Matrix (Fin V.rank) (Fin V.rank) ℂ) (hM : Formalism.REAL.GlRel M)
    (hsp : Submodule.span ℂ (Set.range fun p : Fin V.rank × Fin V.rank => M p.1 p.2) = ⊤)
    (hvan : ∀ p q : Fin V.rank, (∃ e : ℕ, (e = l ∨ e = l + d ∨ e + l + d = V.rank ∨ e + l = V.rank) ∧ p.val < e ∧ e ≤ q.val) →
      ∀ H : GlobalTheory.Mem.AutSpace.SmFun θ V, (∀ u ∈ unip D.sp.cm.sig V.gram X T, ∀ g, H.1 (u * g) = H.1 g) → ∀ x,
        (GlobalTheory.Mem.RealTranslate.derEnd hθ τ' (M p q) H).1 (ι x) = 0)
    (hres : ∀ (F : GlobalTheory.Mem.AutSpace.SmFun θ V) (f : Sm D.host.E d), (∀ x, f.1 x = F.1 (ι x)) →
      ∀ (i j : Fin d) (p q : Fin V.rank), p.val = l + i.val → q.val = l + j.val → ∀ x,
        (Eop τ i j f).1 x = (GlobalTheory.Mem.RealTranslate.derEnd hθ τ' (M p q) F).1 (ι x)) (u : ℂ) :
    ∃ q : Polynomial ℂ, q.Monic ∧
      ∀ ψ : GlobalTheory.Mem.AutSpace.SmFun θ V, (∀ u ∈ unip D.sp.cm.sig V.gram X T, ∀ g, ψ.1 (u * g) = ψ.1 g) →
        (∀ k, gelf θ V τ' k ψ.1 = ck k • ψ.1) → ∀ f : Sm D.host.E d, (∀ x, f.1 x = ψ.1 (ι x)) →
          Polynomial.aeval (cap (a := d) τ u) q f = 0 := by
  classical
  have hS := sum_sizes hN
  let Xf : Fin V.rank → Fin V.rank → Module.End ℂ (GlobalTheory.Mem.AutSpace.SmFun θ V) :=
    fun p q => GlobalTheory.Mem.RealTranslate.derEnd hθ τ' (M p q)
  let L : GlobalTheory.Mem.AutSpace.SmFun θ V →ₗ[ℂ] Sm D.host.E d :=
    { toFun := fun F => ⟨fun x => F.1 (ι x), hsm F⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let U : Subgroup (GA D V) := unip D.sp.cm.sig V.gram X T
  let W₀ : Set (GlobalTheory.Mem.AutSpace.SmFun θ V) := {F | F ∈ leftInv θ U ∧ ∀ k, gelf θ V τ' k F.1 = ck k • F.1}
  obtain ⟨q, hq, hq0⟩ := GlobalTheory.T.gl_relations_triangular_annihilation _ _ 5 V.rank (sizes l d V.rank) hS Xf (GlobalTheory.T.gl_relations_derivative_preserved D θ hθ V τ' M hM) (leftInv θ U)
    (fun p q F hF => derEnd_mem_leftInv hθ U τ' _ F hF) L
    (fun p q hpq F hF => Subtype.ext (funext fun x => hvan p q (cut_of_blk hN hS p q hpq) F hF x)) W₀ (fun F hF => hF.1)
    (fun v => by
      obtain ⟨s, hs⟩ := GlobalTheory.T.gelfand_eigenvalue_casimir_scalar D θ hθ V τ' M hM hsp ck v
      exact ⟨s, fun F hF => hs F hF.2⟩) 1 (u + ((d : ℂ) - 1) / 2)
  refine ⟨q, hq, fun ψ hψ hg f hf => ?_⟩
  have e0 : f = L ψ := Subtype.ext (funext hf)
  have hB : ∀ (i j : Fin d) (F : GlobalTheory.Mem.AutSpace.SmFun θ V),
      L (Xf (GlobalTheory.SmGL.stdBlocks (sizes l d V.rank) hS ⟨1, i⟩) (GlobalTheory.SmGL.stdBlocks (sizes l d V.rank) hS ⟨1, j⟩) F) =
        Eop τ i j (L F) := fun i j F => Subtype.ext (funext fun x =>
    (hres F (L F) (fun _ => rfl) i j _ _ (std_val hN hS 1 i) (std_val hN hS 1 j) x).symm)
  have h1 := aeval_intertwine L _ (cap (a := d) τ u) (fun F => qdet_intertwine L _ (Eop τ) hB (u + ((d : ℂ) - 1) / 2) F) q ψ
  rw [e0, ← h1]
  exact hq0 ψ ⟨hψ, hg⟩
end GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.MonicBlock
