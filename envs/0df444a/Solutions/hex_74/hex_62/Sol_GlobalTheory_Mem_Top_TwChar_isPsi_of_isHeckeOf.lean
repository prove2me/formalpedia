-- Prove2me | solution 1 for GlobalTheory.Mem.Top.TwChar.isPsi_of_isHeckeOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T13:03:01.664506+00:00
-- url     : https://prove2.me/submissions/b0f239cb-2927-4448-96b7-eab92cd2fd6f

import Mathlib
import Definitions.hex_4f.hex_44.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AmbientBaseHeq
import Definitions.hex_86.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RationalRootsDef
import Definitions.hex_ff.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ToMapSurj
import Definitions.hex_e3.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TupTiedOfMuIs
import Definitions.hex_74.hex_38.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistedPlaceIndexMemFirstPairOfCompatibleChoice
import Definitions.hex_6e.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TupTiedOfMuIsW
import Definitions.hex_cd.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostCmEmbeddingProperties
import Definitions.hex_a7.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AbsNormPrimeIffInertiaDegEqOneAndFiniteRamified
import Definitions.hex_f2.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuationPowSubPowLt
import Definitions.hex_0e.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NotMemSqOfRamificationIdx
import Theorems.hex_1b.hex_8b.Thm_GlobalTheory_Mem_Top_TwChar_not_mem_sq_of_ramificationIdx
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_d5.hex_4e.Thm_Formalism_FrobeniusOrbits_conjE_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d1.hex_09.Thm_Formalism_HC_HostAx_conjE_apply
import Theorems.hex_f5.hex_7f.Thm_Formalism_HC_HostRaw_conj_conj
import Theorems.hex_d4.hex_ce.Thm_Formalism_L2_Pj_conj_conj
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_c4.hex_9d.Thm_Formalism_MainNotions_UnusedSlot33_HK_conj_conj
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_f9.hex_d0.Thm_GlobalTheory_EX_WinLow_host_cm
import Theorems.hex_60.hex_23.Thm_GlobalTheory_GalToHecke_IsHeckeOf_loc_eq_one
import Theorems.hex_63.hex_6a.Thm_GlobalTheory_GalToHecke_IsHeckeOf_orderDvd
import Theorems.hex_c1.hex_41.Thm_GlobalTheory_GalToHecke_IsHeckeOf_trivOn
import Theorems.hex_45.hex_fa.Thm_GlobalTheory_GalToHecke_IsHeckeOf_unr_iff
import Theorems.hex_34.hex_d7.Thm_GlobalTheory_GalToHecke_tameAt_of_orderDvd
import Theorems.hex_ee.hex_b1.Thm_GlobalTheory_HeckeGal_IsLAdicOf_unr_iff
import Theorems.hex_b7.hex_b6.Thm_GlobalTheory_IndefiniteRowSideFullHecke_IsotypicSignedParameters_IsFdegPar_pos
import Theorems.hex_65.hex_45.Thm_GlobalTheory_IndefiniteRowSideFullHecke_TameGeneratorWindow_TameDistinct_injective
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_KuennethOne_loc
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_dc.hex_2c.Thm_GlobalTheory_Mem_Chr_AntiExist_conj_conj
import Theorems.hex_c5.hex_d8.Thm_GlobalTheory_Mem_Chr_Determ_loc_eq_one
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_96.hex_0d.Thm_GlobalTheory_Mem_Col2_Reads_orderDvd
import Theorems.hex_13.hex_f1.Thm_GlobalTheory_Mem_EtaExt_conj_conj
import Theorems.hex_86.hex_93.Thm_GlobalTheory_Mem_HostCM_host_cm
import Theorems.hex_7c.hex_bf.Thm_GlobalTheory_Mem_PsiExist_loc_eq_one
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_50.hex_ca.Thm_GlobalTheory_absNorm_prime_iff_inertiaDeg_eq_one_and_finite_ramified
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_a3.hex_17.Thm_ReciprocityTheory_Gal_exists_isPlaceOver


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top NumberField IsDedekindDomain
open Neutral.B1 Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.HeckeGal GlobalTheory.GalToHecke
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.TwChar
attribute [local instance 10000] torsionFree_field
namespace GlobalTheory.Mem.Top.TwChar
theorem _root_.solution {R : Ranks} {H : Formalism.BasicNotions.Host R} {Ω : Type} [Field Ω] [Algebra H.E Ω] [IsAlgClosure H.E Ω]
    {cc : Ω ≃+* Ω} (hcc : IsCMConjOm H.E Ω cc) {art : Ideles H.E →* Gab H.E Ω} (ha : IsGlobalArtin art)
    {r : G H.E Ω →* ℂˣ} {χ : HChar H.E} (h : IsHeckeOf art r χ) {l k : ℕ} (hl : l.Prime) {Q : Finset (PlE H)} {S : Set ℕ}
    (hanti : AntiHom cc r) (hord : ∀ g, r g ^ l ^ k = 1) (hram : RamExactly r (↑Q : Set (PlE H)))
    (hdec : ∀ v ∈ placesOver H.E l, ∀ A : ValuationSubring Ω, IsPlaceOver A v → ∀ σ ∈ Dec (F := H.E) A, r σ = 1)
    (hQ : ∀ P ∈ Q, IsSplitPl H P ∧ P.asIdeal.inertiaDeg ℤ = 1 ∧ eWL H.E P = 1)
    (hS : ∀ P ∈ Q, ∀ p ∈ S, p.Prime → P ∉ placesOver H.E p) :
    IsPsi (H := H) l Q χ ∧ χ.OrderDvd (l ^ k) ∧ Chr.IsTwist H S χ := by
  have ho := h.orderDvd hord
  have hatl : ∀ v, OverP H l v → ∀ x, χ.loc v x = 1 := fun v hv x =>
    let ⟨A, hA⟩ := exists_isPlaceOver Ω v
    h.loc_eq_one ha hA (hdec v hv A hA) x
  have htame : ∀ v, χ.TameAt v := fun v => by
    by_cases hv : OverP H l v
    · exact fun x _ _ => hatl v hv x
    · exact tameAt_of_orderDvd hl ho hv
  have hunr : ∀ v, χ.UnrAt v ↔ v ∉ Q := fun v => by
    obtain ⟨A, hA⟩ := exists_isPlaceOver Ω v
    rw [h.unr_iff ha hA, ← Finset.mem_coe, ← hram v A hA]
    push Not
    rfl
  have htriv : χ.TrivOn H.F := by
    obtain ⟨c, hc1, hcm, hr, -⟩ := GlobalTheory.Mem.HostCM.host_cm R H
    obtain ⟨j, hj⟩ := hcc.1
    have h1 : ∀ x : H.E, cc (algebraMap H.E Ω x) = algebraMap H.E Ω (c x) := fun x => by
      apply j.injective
      rw [hj, hc1]
      exact (H.conjE_apply (j.comp (algebraMap H.E Ω)) x).symm
    have h2 : ∀ x, cc (cc x) = x := fun x => j.injective (by rw [hj, hj, Complex.conj_conj])
    have := hcm.cplx
    exact h.trivOn c hcm.rank hcm.ne (fun x => (algebraMap H.E Ω).injective (by rw [← h1, ← h1, h2])) hr cc h1 h2 ha hanti
      (pow_pos hl.pos k) ho htame
  refine ⟨⟨⟨k, ho⟩, htriv, htame, hunr, hatl, fun v hv => (hQ v hv).1⟩, ho, ⟨_, pow_pos hl.pos k, ho⟩, htriv, htame,
    fun v hv => ?_⟩
  have hvQ : v ∈ Q := by_contra fun hn => hv ((hunr v).2 hn)
  obtain ⟨h1, h2, h3⟩ := hQ v hvQ
  have hp := ((GlobalTheory.absNorm_prime_iff_inertiaDeg_eq_one_and_finite_ramified H.E).1 v).2 h2
  exact ⟨h1, hp, not_mem_sq_of_ramificationIdx hp v (Ideal.absNorm_mem _) h3,
    fun hm => hS v hvQ _ hm hp (Ideal.absNorm_mem _)⟩
end GlobalTheory.Mem.Top.TwChar
