-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SuppFinTw.finite_cover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-07T21:47:03.314889+00:00
-- url     : https://prove2.me/submissions/3e6d623f-c5c0-4a91-9902-19ca3a51b670

import Mathlib
import Definitions.hex_ed.hex_08.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralOfTwistConjugatePlace
import Definitions.hex_aa.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasSatakeGLOfIsSatVecGL
import Definitions.hex_5b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalTwistContinuousInvolutionIntegralProperties
import Definitions.hex_bf.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteSupportOfTwist
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_fa.hex_aa.Thm_GlobalTheory_CompanionTheory_SuppFinTw_integral_of_twist_conjugate_place
import Theorems.hex_03.hex_c0.Thm_GlobalTheory_CompanionTheory_SuppFinTw_mem_KK_iff
import Theorems.hex_d5.hex_97.Thm_GlobalTheory_CompanionTheory_SuppFinTw_mem_or_conj
import Theorems.hex_b4.hex_9d.Thm_GlobalTheory_HeckeParts_CentralRel_key
import Theorems.hex_3f.hex_bd.Thm_GlobalTheory_LFun_SatCompare_isOpen_isCompact_KGL
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_0a.hex_42.Thm_GlobalTheory_SplitCentral_hfin
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host
open GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SuppFinTw
open PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcB.G8.Fin
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ}
open scoped Pointwise
namespace GlobalTheory.CompanionTheory.SuppFinTw
theorem _root_.solution {S : Set (Pl E)} (hS : IsSection S) (R : Finset (Pl E)) (hR : ∀ w ∈ R, w ∈ S)
    (B B' : ∀ w : Pl E, Set (GLw a w × GLw b w)) (hB : ∀ w ∈ S, IsCompact (B w)) (hB' : ∀ w ∈ S, IsCompact (B' w))
    (hK : ∀ w ∈ S, w ∉ R → B w ⊆ K2 a b w) (hK' : ∀ w ∈ S, w ∉ R → B' w ⊆ K2 a b w) :
    ∃ F : Set (Gf E a b), F.Finite ∧ ∀ x, (∀ w ∈ S, atH a b w x ∈ B w ∧ atH a b w (thP E a b x) ∈ B' w) →
      ∃ f ∈ F, ∃ k ∈ KK E a b, x = f * k := by
  let P : Set (Gf E a b) := {x | ∀ w ∈ S, atH a b w x ∈ B w ∧ atH a b w (thP E a b x) ∈ B' w}
  let Φ : Gf E a b → ∀ w : R, ((GLw a w.1 × GLw b w.1) ⧸ K2 (E := E) a b w.1) × ((GLw a w.1 × GLw b w.1) ⧸ K2 (E := E) a b w.1) :=
    fun x w => (QuotientGroup.mk (atH a b w.1 x), QuotientGroup.mk (atH a b w.1 (thP E a b x)))
  have hopen : ∀ w : Pl E, IsOpen (K2 (E := E) a b w : Set (GLw a w × GLw b w)) := fun w => by
    rw [Subgroup.coe_prod]
    exact (GlobalTheory.LFun.SatCompare.isOpen_isCompact_KGL w a).1.prod (GlobalTheory.LFun.SatCompare.isOpen_isCompact_KGL w b).1
  have hq : ∀ (w : Pl E) (C : Set (GLw a w × GLw b w)), IsCompact C →
      (QuotientGroup.mk '' C : Set ((GLw a w × GLw b w) ⧸ K2 (E := E) a b w)).Finite := fun w C hC => by
    haveI := QuotientGroup.discreteTopology (hopen w)
    exact (hC.image continuous_quotient_mk').finite_of_discrete
  have hfin : (Φ '' P).Finite := by
    refine (Set.Finite.pi (t := fun w : R => (QuotientGroup.mk '' B w.1) ×ˢ (QuotientGroup.mk '' B' w.1))
      fun w => (hq _ _ (hB _ (hR _ w.2))).prod (hq _ _ (hB' _ (hR _ w.2)))).subset ?_
    rintro _ ⟨x, hx, rfl⟩ w -
    exact ⟨⟨_, (hx _ (hR _ w.2)).1, rfl⟩, ⟨_, (hx _ (hR _ w.2)).2, rfl⟩⟩
  refine ⟨Function.invFunOn Φ P '' (Φ '' P), hfin.image _, fun x hx => ?_⟩
  have hex : ∃ y ∈ P, Φ y = Φ x := ⟨x, hx, rfl⟩
  set f := Function.invFunOn Φ P (Φ x) with hf
  have hfP : f ∈ P := Function.invFunOn_mem hex
  have hΦ : Φ f = Φ x := Function.invFunOn_eq hex
  refine ⟨f, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, f⁻¹ * x, ?_, by group⟩
  have key : ∀ v ∈ S, atH a b v (f⁻¹ * x) ∈ K2 a b v ∧ atH a b v (thP E a b (f⁻¹ * x)) ∈ K2 a b v := by
    intro v hv
    rw [map_mul, map_mul, map_inv, map_inv, map_mul, map_inv]
    by_cases hvR : v ∈ R
    · have h := congrFun hΦ ⟨v, hvR⟩
      exact ⟨QuotientGroup.eq.1 (congrArg Prod.fst h), QuotientGroup.eq.1 (congrArg Prod.snd h)⟩
    · exact ⟨mul_mem (inv_mem (hK v hv hvR (hfP v hv).1)) (hK v hv hvR (hx v hv).1),
        mul_mem (inv_mem (hK' v hv hvR (hfP v hv).2)) (hK' v hv hvR (hx v hv).2)⟩
  rw [mem_KK_iff]
  intro u
  rcases mem_or_conj hS u with hu | ⟨v, hv, rfl⟩
  · exact (key u hu).1
  · exact integral_of_twist_conjugate_place v (key v hv).2
end GlobalTheory.CompanionTheory.SuppFinTw
