-- Prove2me | solution 1 for GlobalTheory.ConeMajorant.local_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T17:30:35.238478+00:00
-- url     : https://prove2.me/submissions/40fc343f-aa60-47db-950f-0b902948d51c

import Mathlib
import Definitions.hex_ff.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeIntZero
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_8d.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TmulMemLocId
import Definitions.hex_10.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaStabilizerExists
import Definitions.hex_cd.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExists
import Definitions.hex_ec.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdemSmulUnitary
import Definitions.hex_c3.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PairsOfSquareTriple
import Definitions.hex_e4.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentActionFiniteSetSchwartzInvariant
import Definitions.hex_91.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompMemOfIsStab
import Definitions.hex_0b.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyCompFinMemIntLocAdele
import Definitions.hex_e5.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchOperatorCompactUnitaryW
import Definitions.hex_2e.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepIntertwinesAction
import Definitions.hex_bd.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilActionRestrictedProductStatement
import Definitions.hex_7f.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalOperatorFixesIntegralIndicatorStatement
import Definitions.hex_80.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedVacuumFixedByStabilizerStatement
import Definitions.hex_73.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBEvaluationInfinitePart
import Definitions.hex_cd.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalStabilizerLocallyConstantStatement
import Definitions.hex_a4.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBLocalPartPlace
import Definitions.hex_31.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalOperatorIdeleConstant
import Definitions.hex_78.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBStabilizerGlobalEval
import Definitions.hex_65.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableIdelesPowerDecay
import Definitions.hex_16.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousUnitaryOneParameterRealPlaceComponent
import Definitions.hex_a7.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawTypeBStabilizerEvaluation
import Theorems.hex_2d.hex_f9.Thm_GlobalTheory_ConeMajorant_exists_subset_locId
import Theorems.hex_ba.hex_4a.Thm_GlobalTheory_ConeMajorant_shift_bound
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_9e.hex_0b.Thm_Formalism_H_PoissonPeriodization_shift_bound
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_37.hex_99.Thm_Formalism_L2_SG_Pf_unitaryCongruence_SB
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_32.hex_ac.Thm_GlobalTheory_EX_Scales_mem_univ
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_0a.hex_42.Thm_GlobalTheory_SplitCentral_hfin
import Theorems.hex_ef.hex_5f.Thm_GlobalTheory_T_local_stabilizer_locally_constant
import Theorems.hex_35.hex_27.Thm_GlobalTheory_ThK_locOp_mem
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ConeSoB
open scoped Classical nonZeroDivisors TensorProduct
open GlobalTheory.Doubling (absE)
open GlobalTheory.LocIdeal (locId tmul_mem_locId)
open GlobalTheory.ThK.ConeEuler
open GlobalTheory.TruncFix (truncU)
noncomputable section
open GlobalTheory GlobalTheory.ConeMajorant
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {B : Base F E} {a b : ℕ} {G : Geo σ a (b + 2)} {G₁ : Geo σ a b} {H : Plane E (b + 2) b}
  {H' : Plane E (a + (b + 2)) (a + b)} {e' : Fn F (b + 2) (a + (b + 2)) →ₗ[ℂ] Fn F b (a + b)}
  {K : Subgroup (UA σ G.V'.J)} {X : Chars F E} {om : Rep σ G.V G.W} {om' : Rep σ G.V' G.W}
  {ei : SInf F (Fin (b + 2) × Fin (a + (b + 2))) →L[ℂ] SInf F (Fin b × Fin (a + b))}
  {ev : ∀ v : Pl F, ((Fin (b + 2) × Fin (a + (b + 2)) → Fv F v) → ℂ) →ₗ[ℂ] (Fin b × Fin (a + b) → Fv F v) → ℂ}
namespace GlobalTheory.ConeMajorant
theorem _root_.solution (hP : GlobalTheory.FunPr.Hypotheses₂) (hC : CfgB B G G₁ H H') (he : IsEv B G.M' G₁.M' H.ι H'.ι (isoB H H') e')
    (hL : LemF.IsLocPart G.M' G₁.M' e' ei ev) (hT : IsTriple B G X om om') (hK : IsStab B K) (v : Pl F)
    (y : Fin b × Fin (a + b) → Fv F v)
    (φ : (Fin (b + 2) × Fin (a + (b + 2)) → Fv F v) → ℂ) (hφ : φ ∈ SB (Fin (b + 2) × Fin (a + (b + 2)) → Fv F v)) :
    ∃ (c : ℝ) (𝔞 : FractionalIdeal (𝓞 E)⁰ E), 0 ≤ c ∧ ∀ k ∈ KAt K (evFin F v), ∀ l : (AE F E)ˣ,
      ‖ev v (locOp v (G.M'.co.rho B.ψ (partFin v (shiftB σ H H' l))) (locOp v (om' (k, 1)) φ)) y‖ ≤ c ∧
      (compFin F E v (l : AE F E) ∉ locId v 𝔞 →
        ev v (locOp v (G.M'.co.rho B.ψ (partFin v (shiftB σ H H' l))) (locOp v (om' (k, 1)) φ)) y = 0) := by
  obtain ⟨hc, hlc⟩ := GlobalTheory.T.local_stabilizer_locally_constant hP F E σ B a (b + 2) G X om om' hT K hK v
  have hfin := (hlc φ hφ).range_finite
  haveI := hfin.to_subtype
  haveI := Fintype.ofFinite (Set.range fun k : KAt K (evFin F v) => locOp v (om' (k.1, 1)) φ)
  choose c C hc0 hCc hb using fun ψ : Set.range fun k : KAt K (evFin F v) => locOp v (om' (k.1, 1)) φ =>
    shift_bound hP hC he hL hT v y ψ.1 (by obtain ⟨_, k, rfl⟩ := ψ; exact locOp_mem _ _ _)
  obtain ⟨𝔞, h𝔞⟩ := exists_subset_locId v (isCompact_iUnion hCc)
  refine ⟨∑ ψ, c ψ, 𝔞, Finset.sum_nonneg fun ψ _ => hc0 ψ, fun k hk l => ⟨?_, fun hl => ?_⟩⟩
  · exact (hb ⟨_, ⟨k, hk⟩, rfl⟩ l).1.trans (Finset.single_le_sum (fun ψ _ => hc0 ψ) (Finset.mem_univ _))
  · exact (hb ⟨_, ⟨k, hk⟩, rfl⟩ l).2 fun h => hl (h𝔞 _ (Set.mem_iUnion.2 ⟨_, h⟩))
end GlobalTheory.ConeMajorant
