-- Prove2me | solution 1 for GlobalTheory.PlaneSplit.eq_span_fixed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T03:30:18.304361+00:00
-- url     : https://prove2.me/submissions/2fbb593b-00d5-4849-8bb7-938c6783c84f

import Mathlib
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_71.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DefiniteUnimodularPlaneSplitAlongVector
import Theorems.hex_53.hex_10.Thm_GlobalTheory_PlaneSplit_int_star
import Theorems.hex_cb.hex_5c.Thm_GlobalTheory_PlaneSplit_exists_good
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
open GlobalTheory GlobalTheory.PlaneSplit
variable {E : Type} [Field E] [NumberField E] [StarRing E]
namespace GlobalTheory.PlaneSplit
theorem _root_.solution (P N : Submodule (𝓞 E) E) (β : E) (hβ : star β = β) (hβ0 : β ≠ 0) (hfg : P.FG)
    (hne : P ≠ ⊥) (hN : ∀ t, t ∈ N ↔ ∀ a ∈ P, IsIntegral ℤ (star a * β * t)) (𝔫 : Ideal (𝓞 E))
    (h𝔫 : Submodule.span (𝓞 E) {t | ∃ x ∈ N, ∃ y ∈ N, t = star x * β * y} =
      Submodule.map (Algebra.linearMap (𝓞 E) E) 𝔫) :
    𝔫 = Ideal.span {t | t ∈ 𝔫 ∧ star (t : E) = t} := by
  set 𝔟 : Ideal (𝓞 E) := Ideal.span {t | t ∈ 𝔫 ∧ star (t : E) = t} with h𝔟
  refine le_antisymm ?_ (Ideal.span_le.2 fun t ht => ht.1)
  have inj := IsFractionRing.injective (𝓞 E) E
  have htop : Submodule.colon 𝔟 (𝔫 : Set (𝓞 E)) = ⊤ := by
    by_contra hne'
    obtain ⟨𝔭, h𝔭, hle⟩ := Ideal.exists_le_maximal _ hne'
    obtain ⟨x, hx, a, ha, b, hb, h1, h2⟩ := exists_good P N β hβ hβ0 hfg hne hN 𝔭 h𝔭.ne_top
    have e1 : ∀ z c, star z * β * c = star (star c * β * z) := fun z c => by
      simp only [star_mul, star_star, hβ]; ring
    have i1 : IsIntegral ℤ (star x * β * a) := by rw [e1]; exact int_star ((hN x).1 hx a ha)
    have i2 : IsIntegral ℤ (star b * β * x) := (hN x).1 hx b hb
    let s : 𝓞 E := ⟨_, i1⟩
    let s' : 𝓞 E := ⟨_, i2⟩
    have hs : s ∉ 𝔭 := fun h => h1 ⟨s, h, rfl⟩
    have hs' : s' ∉ 𝔭 := fun h => h2 ⟨s', h, rfl⟩
    have hss : s * s' ∈ Submodule.colon 𝔟 (𝔫 : Set (𝓞 E)) := by
      rw [Submodule.mem_colon]
      intro t ht
      have hx𝔫 : star x * β * x ∈ Submodule.map (Algebra.linearMap (𝓞 E) E) 𝔫 := by
        rw [← h𝔫]; exact Submodule.subset_span ⟨x, hx, x, hx, rfl⟩
      obtain ⟨n, hn, hnx⟩ := hx𝔫
      have hnx' : (n : E) = star x * β * x := hnx
      have hn𝔟 : n ∈ 𝔟 := Ideal.subset_span ⟨hn, by rw [hnx', ← e1]⟩
      have key : ∀ e ∈ Submodule.span (𝓞 E) {t | ∃ x ∈ N, ∃ y ∈ N, t = star x * β * y},
          (s * s') • e ∈ Submodule.map (Algebra.linearMap (𝓞 E) E) 𝔟 := by
        intro e he
        induction he using Submodule.span_induction with
        | mem e he =>
          obtain ⟨y, hy, z, hz, rfl⟩ := he
          have j1 : IsIntegral ℤ (star y * β * a) := by rw [e1]; exact int_star ((hN y).1 hy a ha)
          have j2 : IsIntegral ℤ (star b * β * z) := (hN z).1 hz b hb
          let r : 𝓞 E := ⟨_, j1.mul j2⟩
          refine ⟨r * n, 𝔟.mul_mem_left _ hn𝔟, ?_⟩
          change (star y * β * a) * (star b * β * z) * (n : E) =
            (star x * β * a) * (star b * β * x) * (star y * β * z)
          rw [hnx']; ring
        | zero => simp
        | add a b _ _ ha hb => rw [smul_add]; exact Submodule.add_mem _ ha hb
        | smul r e _ he => rw [smul_comm]; exact Submodule.smul_mem _ r he
      obtain ⟨m, hm, hme⟩ := key (t : E) (by rw [h𝔫]; exact ⟨t, ht, rfl⟩)
      have : m = (s * s') • t := inj (by
        change _ = ((s * s' * t : 𝓞 E) : E)
        exact hme)
      exact this ▸ hm
    rcases h𝔭.isPrime.mem_or_mem (hle hss) with h | h
    exacts [hs h, hs' h]
  intro t ht
  have h1 : (1 : 𝓞 E) ∈ Submodule.colon 𝔟 (𝔫 : Set (𝓞 E)) := htop ▸ Submodule.mem_top
  simpa using Submodule.mem_colon.1 h1 t ht
end GlobalTheory.PlaneSplit
