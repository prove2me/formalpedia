-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SplitTwo.splitAt2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T16:37:33.606977+00:00
-- url     : https://prove2.me/submissions/a2be5ac1-955a-431f-84c2-e827c5d0bec4

import Mathlib
import Definitions.hex_0a.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_NonEllFlag
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_47.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_T2SpaceFiniteAdeleRingCmField
import Theorems.hex_c3.hex_ec.Thm_GlobalTheory_CompanionTheory_SplitTwo_glQ_apply
import Theorems.hex_20.hex_34.Thm_GlobalTheory_CompanionTheory_SplitTwo_glQ_thetaR
import Theorems.hex_61.hex_a6.Thm_GlobalTheory_CompanionTheory_SplitTwo_map_twCent
import Theorems.hex_e2.hex_ee.Thm_GlobalTheory_CompanionTheory_SplitTwo_gl_lc
import Theorems.hex_84.hex_fd.Thm_GlobalTheory_CompanionTheory_SplitTwo_gl_sc
import Theorems.hex_79.hex_63.Thm_GlobalTheory_CompanionTheory_SplitTwo_haar_split
import Theorems.hex_65.hex_c0.Thm_GlobalTheory_CompanionTheory_SplitTwo_continuous_qAd
import Theorems.hex_4f.hex_7f.Thm_GlobalTheory_CompanionTheory_SplitTwo_continuous_qAd_symm
import Theorems.hex_64.hex_89.Thm_GlobalTheory_CompanionTheory_SplitTwo_cV_conjAd
import Theorems.hex_04.hex_05.Thm_P2M_GlobalTheory_CompanionTheory_SplitTwo_q__conjAd_761783dda56f
import Theorems.hex_f3.hex_17.Thm_GlobalTheory_CompanionTheory_SplitTwo_map_cV_embInf
import Theorems.hex_52.hex_f7.Thm_GlobalTheory_CompanionTheory_SplitTwo_map_cV_ratGL
import Theorems.hex_be.hex_8f.Thm_P2M_GlobalTheory_CompanionTheory_SplitTwo_q__qAd_c2d469bead18
import Theorems.hex_a4.hex_7f.Thm_P2M_GlobalTheory_CompanionTheory_SplitTwo_q__qAd_71899da128c7
import Theorems.hex_18.hex_54.Thm_P2M_GlobalTheory_CompanionTheory_SplitTwo_q__embInf_a858c99abc63
import Theorems.hex_3b.hex_af.Thm_GlobalTheory_CompanionTheory_SplitTwo_t2Space_finiteAdeleRing_cmField
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_41.hex_fa.Thm_GlobalTheory_AdelicUnitaryTop_locallyCompact_finiteAdele
import Theorems.hex_f6.hex_d1.Thm_GlobalTheory_AdelicUnitaryTop_secondCountable_finiteAdele


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SplitTwo
open Classical
namespace GlobalTheory.CompanionTheory.SplitTwo
theorem _root_.solution : SplitAt2 := by
  intro E _ _ _ n v₁ v₂ hne _ _ μ _
  haveI : T2Space (Af E) := t2Space_finiteAdeleRing_cmField
  haveI : LocallyCompactSpace (Af E) := GlobalTheory.AdelicUnitaryTop.locallyCompact_finiteAdele E
  haveI : SecondCountableTopology (Af E) := GlobalTheory.AdelicUnitaryTop.secondCountable_finiteAdele E
  haveI lc₁ : LocallyCompactSpace (GL (Fin n) ℂ) := gl_lc
  haveI sc₁ : SecondCountableTopology (GL (Fin n) ℂ) := gl_sc
  haveI lc₂ : LocallyCompactSpace (GL (Fin n) (Rest v₁ v₂)) := gl_lc
  haveI sc₂ : SecondCountableTopology (GL (Fin n) (Rest v₁ v₂)) := gl_sc
  letI m₁ : MeasurableSpace (GL (Fin n) ℂ) := borel _
  haveI b₁ : BorelSpace (GL (Fin n) ℂ) := ⟨rfl⟩
  letI m₂ : MeasurableSpace (GL (Fin n) (Rest v₁ v₂)) := borel _
  haveI b₂ : BorelSpace (GL (Fin n) (Rest v₁ v₂)) := ⟨rfl⟩
  obtain ⟨μ₁, μ₂, h₁, h₂, h₃⟩ := haar_split (glQ (n := n) (qAd hne) (continuous_qAd hne) (continuous_qAd_symm hne)) μ
  have t₁ : ∀ x, q₁ (qAd hne) (conjAd E x) = starRingEnd ℂ (q₁ (qAd hne) x) := fun x => by
    rw [q₁_qAd]; exact cV_conjAd v₁ x
  have t₂ : ∀ x, q₂ (qAd hne) (conjAd E x) = starRingEnd ℂ (q₂ (qAd hne) x) := fun x => by
    rw [q₂_qAd]; exact cV_conjAd v₂ x
  have t₃ := q₃_conjAd (E := E) hne
  refine ⟨GL (Fin n) (Rest v₁ v₂), inferInstance, inferInstance, inferInstance, lc₂, sc₂, m₂, b₂, m₁, b₁,
    glQ (n := n) (qAd hne) (continuous_qAd hne) (continuous_qAd_symm hne), μ₁, μ₂, thetaR (conjRest v₁ v₂) n,
    h₁, h₂, h₃, ?_, ?_, ?_, ?_, ?_⟩
  · intro g
    rw [glQ_apply, q₁_qAd, q₂_qAd]
  · intro y
    rw [glQ_apply, q₁_qAd, q₂_qAd, q₃_embInf hne (Or.inl rfl), map_cV_embInf, map_cV_embInf,
      Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne hne.symm]
  · intro y
    rw [glQ_apply, q₁_qAd, q₂_qAd, q₃_embInf hne (Or.inr rfl), map_cV_embInf, map_cV_embInf,
      Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne hne]
  · intro g
    exact glQ_thetaR _ _ _ _ _ _ t₁ t₂ t₃ g
  · intro d
    have key := map_twCent (n := n) (qAd hne) (continuous_qAd hne) (continuous_qAd_symm hne) (conjAd E)
      (starRingEnd ℂ) (conjRest v₁ v₂) t₁ t₂ t₃ (ratGL E n d)
    have a₁ : (glQ (n := n) (qAd hne) (continuous_qAd hne) (continuous_qAd_symm hne) (ratGL E n d)).1.1 =
        PositivityTheory.Rg.BcB.D4.locGL v₁ d := by
      rw [glQ_apply, q₁_qAd, map_cV_ratGL]
    have a₂ : (glQ (n := n) (qAd hne) (continuous_qAd hne) (continuous_qAd_symm hne) (ratGL E n d)).1.2 =
        PositivityTheory.Rg.BcB.D4.locGL v₂ d := by
      rw [glQ_apply, q₂_qAd, map_cV_ratGL]
    rw [a₁, a₂] at key
    exact key
end GlobalTheory.CompanionTheory.SplitTwo
