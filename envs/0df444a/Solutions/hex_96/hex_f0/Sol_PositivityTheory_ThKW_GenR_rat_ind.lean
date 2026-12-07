-- Prove2me | solution 1 for PositivityTheory.ThKW.GenR.rat_ind
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:57:22.070238+00:00
-- url     : https://prove2.me/submissions/cf526f0f-019a-4440-81cb-49906dbbb6c4

import Definitions.hex_bc.hex_88.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_AutDef
import Definitions.hex_6a.hex_04.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_AutGenA
import Definitions.hex_5a.hex_8c.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InfiniteNormOne
import Definitions.hex_5c.hex_a3.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_AutGen
import Theorems.hex_22.hex_41.Thm_PositivityTheory_ThKW_exists_isRatF
import Theorems.hex_74.hex_0a.Thm_PositivityTheory_ThKW_IsRatF_mem
import Theorems.hex_c5.hex_4b.Thm_PositivityTheory_ThKW_IsRatF_unitary
import Theorems.hex_be.hex_8c.Thm_PositivityTheory_ThKW_IsRatF_mul
import Theorems.hex_9d.hex_94.Thm_PositivityTheory_ThKW_isRatF_one
import Theorems.hex_5f.hex_64.Thm_PositivityTheory_ThKW_exists_of_unitary
import Theorems.hex_25.hex_1c.Thm_PositivityTheory_ThKW_GenR_isRat_ext
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_0d.hex_2f.Thm_Formalism_L2_Host_IsDelta_unitary
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_b4.hex_9d.Thm_GlobalTheory_HeckeParts_CentralRel_key
import Theorems.hex_8a.hex_8d.Thm_GlobalTheory_IdemModTwo_SplitAt_mem
import Theorems.hex_14.hex_7a.Thm_GlobalTheory_InertParity_Ev_mul
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_InertTrivial_Gen_mul
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_b5.hex_55.Thm_GlobalTheory_LFun_UnrAt_mul
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_02.hex_54.Thm_GlobalTheory_NormSign_EvenSq_mul
import Theorems.hex_e6.hex_57.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_mul
import Theorems.hex_1c.hex_bd.Thm_GlobalTheory_RatAut_IsRat_mem
import Theorems.hex_cd.hex_c4.Thm_GlobalTheory_RatAut_IsRat_mul
import Theorems.hex_f0.hex_91.Thm_GlobalTheory_RatAut_IsRat_unitary
import Theorems.hex_c8.hex_8c.Thm_GlobalTheory_RatAut_IsScalar_mul
import Theorems.hex_22.hex_84.Thm_GlobalTheory_RatAut_exists_of_unitary
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl
import Theorems.hex_f3.hex_ff.Thm_GlobalTheory_SplitDetCharF_sig_invol
import Theorems.hex_91.hex_80.Thm_GlobalTheory_SplitDetCharF_sig_ne
import Theorems.hex_24.hex_f8.Thm_GlobalTheory_SplitFlip_CondLE_mul
import Theorems.hex_55.hex_56.Thm_GlobalTheory_SplitHecke_GInt_mul
import Theorems.hex_ac.hex_8d.Thm_GlobalTheory_SplitHecke_IntM_mul
import Theorems.hex_9e.hex_f8.Thm_GlobalTheory_UnRep_ReflGen_isUnE_prod
import Theorems.hex_56.hex_21.Thm_GlobalTheory_UnRep_ReflLaws_refl_laws
import Theorems.hex_22.hex_7c.Thm_GlobalTheory_UnRep_isUnE_eq_prod_refl
import Theorems.hex_e2.hex_b0.Thm_PositivityTheory_ThKW_GenA_isUnE_iff
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix Topology Kronecker ComplexOrder Classical
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Matrix
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF MeasureTheory GlobalTheory.FinWeil GlobalTheory.FinLatF GlobalTheory.RealWeilF GlobalTheory.WeilPartsF
open PositivityTheory PositivityTheory.ThKW
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} {B : Base F E} {nS nT : ℕ} {JS : Matrix (Fin nS) (Fin nS) E} {JT : Matrix (Fin nT) (Fin nT) E}
  {ξ₀ : E} {θ : InfinitePlace F → (Ainf F ⊗[F] E →+* ℂ)} {ι : (InfinitePlace F → ℂ) →+ AEF F E}
  {Λ : Submodule (𝓞 E) (Matrix (Fin nT) (Fin nS) E)} {hc : HeisClosedF σ JS JT ξ₀ B.ψ} {w : 𝓞 E} {lam : ℕ →* ℂ}
  {Om : GAF σ JS × GAF σ JT →* Module.End ℂ (thetaSubF σ JS JT ξ₀ B.ψ)}
  {s : Matrix (IxF F nS nT) (IxF F nS nT) ℂ}
open PositivityTheory.ThKW.GenR
namespace PositivityTheory.ThKW.GenR
theorem _root_.solution (c : E ≃ₐ[F] E) (hcm : IsCMExt F E (c : E →ₐ[F] E)) {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
    (hJ : IsHermND (c : E →ₐ[F] E) J) (R : GAF (c : E →ₐ[F] E) J → Prop) (h1 : R 1)
    (hm : ∀ g ∈ GQF (c : E →ₐ[F] E) J, ∀ g' ∈ GQF (c : E →ₐ[F] E) J, R g → R g' → R (g * g'))
    (hr : ∀ g x u, GlobalTheory.UnRep.hermE c Jᵀ x x ≠ 0 → IsRatF (c : E →ₐ[F] E) J g (GlobalTheory.UnRep.refl c Jᵀ x u) → R g) :
    ∀ g ∈ GQF (c : E →ₐ[F] E) J, R g := by
  have hH : GlobalTheory.UnRep.IsHermForm c Jᵀ := ⟨GlobalTheory.SplitDetCharF.sig_invol hcm, fun h => by
      obtain ⟨x, hx⟩ := GlobalTheory.SplitDetCharF.sig_ne hcm
      exact hx (by subst h; rfl), fun a b => hJ.1 a b, by rw [Matrix.det_transpose]; exact hJ.2⟩
  have key : ∀ l : List ((Fin n → E) × E), (∀ p ∈ l, GlobalTheory.UnRep.hermE c Jᵀ p.1 p.1 ≠ 0 ∧ p.2 * c p.2 = 1) →
      ∀ g, IsRatF (c : E →ₐ[F] E) J g (l.map fun p => GlobalTheory.UnRep.refl c Jᵀ p.1 p.2).prod → R g := by
    intro l
    induction l with
    | nil =>
      intro _ g hg
      rw [List.map_nil, List.prod_nil] at hg
      rw [isRat_ext hg (isRatF_one J)]
      exact h1
    | cons p l ih =>
      intro hl g hg
      obtain ⟨p1, p2⟩ := hl p List.mem_cons_self
      have hl' : ∀ q ∈ l, GlobalTheory.UnRep.hermE c Jᵀ q.1 q.1 ≠ 0 ∧ q.2 * c q.2 = 1 :=
        fun q hq => hl q (List.mem_cons_of_mem _ hq)
      obtain ⟨g₁, r1⟩ := exists_of_unitary hJ ((GenA.isUnE_iff c J _).1
        ((GlobalTheory.UnRep.ReflLaws.refl_laws _ _ c n Jᵀ hH p.1 p1).2.2.2 p.2 p2))
      obtain ⟨g₂, r2⟩ := exists_of_unitary hJ ((GenA.isUnE_iff c J _).1 (GlobalTheory.UnRep.ReflGen.isUnE_prod hH l hl'))
      rw [List.map_cons, List.prod_cons] at hg
      rw [isRat_ext hg (r1.mul r2)]
      exact hm _ r1.mem _ r2.mem (hr g₁ p.1 p.2 p1 r1) (ih hl' g₂ r2)
  intro g hg
  obtain ⟨a, ha⟩ := exists_isRatF hg
  obtain ⟨l, hl, e⟩ := GlobalTheory.UnRep.isUnE_eq_prod_refl _ _ c n Jᵀ hH a ((GenA.isUnE_iff c J a).2 ha.unitary)
  subst e
  exact key l hl g ha
end PositivityTheory.ThKW.GenR
