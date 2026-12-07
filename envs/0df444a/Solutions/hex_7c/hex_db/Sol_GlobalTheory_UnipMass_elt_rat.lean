-- Prove2me | solution 1 for GlobalTheory.UnipMass.elt_rat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:47:06.591046+00:00
-- url     : https://prove2.me/submissions/0b2eb403-3efc-4294-a5ad-47a2ada79715

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_13.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NmatMulVec
import Definitions.hex_ab.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CocompactLatticeUnitCovolumeStatement
import Definitions.hex_ec.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiscreteRationalPointsSubgroupStatement
import Definitions.hex_c7.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentRadicalClosedNonzeroStatement
import Definitions.hex_ff.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdeleQuotientCompactFundamentalSetStatement
import Definitions.hex_bb.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergMatrixPreservesFormStatement
import Definitions.hex_ef.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergMatrixMulStatement
import Definitions.hex_e4.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPairDecompositionStatement
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_dc.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnipotentFundamentalDomain
import Theorems.hex_89.hex_7a.Thm_GlobalTheory_UnipMass_hA_incV
import Theorems.hex_ce.hex_ad.Thm_GlobalTheory_UnipMass_incM_mulVec_incV
import Theorems.hex_3f.hex_5c.Thm_GlobalTheory_UnipMass_nmat_rat
import Theorems.hex_a8.hex_80.Thm_GlobalTheory_UnipMass_mem_range_of
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.UnipMass
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.UnipMass
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} {d d₁ : ℕ} {W : Spc F E d} {H' : Plane E d d₁}
namespace GlobalTheory.UnipMass
theorem _root_.solution (h : Hyp σ W H') (b₀ : Fin d₁ → E) (c₀ : E) (hc) :
    ((elt h (incV F b₀) (inclR (F := F) (AF F) c₀) hc : unip σ W H') : UA σ W.J) ∈ ratU σ W.J := by
  refine Subgroup.mem_subgroupOf.2 (mem_range_of _ (nE σ W.J H'.x (H'.ι *ᵥ b₀) c₀)
    (nE σ W.J H'.x (H'.ι *ᵥ -b₀) (-c₀ - form σ W.J (H'.ι *ᵥ b₀) (H'.ι *ᵥ b₀))) ?_ ?_)
  · exact (congrArg (fun u => nmat σ W.J (incV F H'.x) u _) (incM_mulVec_incV _ _)).trans (nmat_rat σ W.J _ _ c₀)
  · show nmat σ W.J (incV F H'.x) (incM F H'.ι *ᵥ -incV F b₀) (-inclR (F := F) (AF F) c₀ -
      hA σ W.J (incM F H'.ι *ᵥ incV F b₀) (incM F H'.ι *ᵥ incV F b₀)) = _
    rw [show -incV F b₀ = incV F (-b₀) from funext fun i => (map_neg (inclR (F := F) (AF F)) (b₀ i)).symm, incM_mulVec_incV, incM_mulVec_incV,
      hA_incV, ← map_neg, ← map_sub]
    exact nmat_rat σ W.J _ _ _
end GlobalTheory.UnipMass
