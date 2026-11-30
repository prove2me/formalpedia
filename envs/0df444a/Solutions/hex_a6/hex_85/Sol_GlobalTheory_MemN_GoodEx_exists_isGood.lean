-- Prove2me | solution 1 for GlobalTheory.MemN.GoodEx.exists_isGood
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T03:29:31.616825+00:00
-- url     : https://prove2.me/submissions/8ce58e86-5f85-4bff-8ab0-f845a3e52b2c

import Mathlib
import Definitions.hex_e6.hex_50.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GoodChi
import Definitions.hex_d9.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_FrobeniusTorusMinpolyDegreeRootPowerSum
import Definitions.hex_c5.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CentralBinomLePowCardPrimesBetween
import Definitions.hex_78.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPrimeWindow
import Theorems.hex_4d.hex_c8.Thm_GlobalTheory_MemN_GoodEx_exists_prime_window
import Theorems.hex_59.hex_f1.Thm_GlobalTheory_MemN_GoodEx_exists_gen
import Theorems.hex_10.hex_48.Thm_GlobalTheory_MemN_GoodEx_Gen_avoid
import Theorems.hex_11.hex_f8.Thm_GlobalTheory_MemN_GoodEx_Gen_apart
import Theorems.hex_59.hex_58.Thm_GlobalTheory_MemN_GoodEx_Gen_cross
import Theorems.hex_37.hex_72.Thm_GlobalTheory_MemN_GoodEx_mem_rootsBar_mul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
attribute [local simp] Formalism.H.dualEquiv_apply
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
noncomputable section
open Polynomial Formalism.CyclotomicNorms
open GlobalTheory GlobalTheory.MemN GlobalTheory.MemN.GoodEx
variable {g : ℕ} [Fact g.Prime]
namespace GlobalTheory.MemN.GoodEx
theorem _root_.solution (hg4 : g % 4 = 1) {N : ℕ} (hN : 8 ≤ N) {PP : Type} [Nontrivial PP] (T : PP → Finset (ZMod g)ˣ)
    (hT : ∀ v, (T v).card + 1 < g) :
    ∃ f : PP → (ZMod g)[X], ∀ (J : Type) (χ : PP → J → (ZMod g)ˣ), (∀ v j, χ v j ∈ T v) → IsGood N g f χ := by
  classical
  obtain ⟨p, hp, hp1, hp2⟩ := exists_prime_window N hN
  obtain ⟨v₀, v₁, hv⟩ := exists_pair_ne PP
  choose a ha using fun v => exists_gen hg4 (d := N) (by omega) (T v) (hT v)
  choose b hb using fun v => exists_gen hg4 (d := p) (by omega) (T v) (hT v)
  choose c hc using fun v => exists_gen hg4 (d := N - p) (by omega) (T v) (hT v)
  have hi : ∀ x : Fbar g, IsIntegral (ZMod g) x := fun x => Algebra.IsIntegral.isIntegral x
  have hm : ∀ x : Fbar g, (minpoly (ZMod g) x).Monic := fun x => minpoly.monic (hi x)
  have hirr : ∀ x : Fbar g, Irreducible (minpoly (ZMod g) x) := fun x => minpoly.irreducible (hi x)
  refine ⟨fun v => if v = v₀ then minpoly (ZMod g) (a v) else minpoly (ZMod g) (b v) * minpoly (ZMod g) (c v),
    fun J χ hχ => ⟨fun v => ?_, fun v => ?_, fun l hl hB v => ?_, fun l hl _ v j => ?_, fun k hk1 hk2 => ⟨v₀, ?_⟩,
      v₁, minpoly (ZMod g) (b v₁), hirr _, ?_, ?_⟩⟩
  · beta_reduce
    split_ifs
    · exact ⟨hm _, (ha v).2.1, minpoly.coeff_zero_ne_zero (hi _) (ha v).1⟩
    · refine ⟨(hm _).mul (hm _), ?_, ?_⟩
      · rw [(hm _).natDegree_mul (hm _), (hb v).2.1, (hc v).2.1]; omega
      · rw [mul_coeff_zero]
        exact mul_ne_zero (minpoly.coeff_zero_ne_zero (hi _) (hb v).1) (minpoly.coeff_zero_ne_zero (hi _) (hc v).1)
  · beta_reduce
    split_ifs
    · exact (hirr _).squarefree
    · refine squarefree_mul_iff.2 ⟨?_, (hirr _).squarefree, (hirr _).squarefree⟩
      refine (hirr _).isRelPrime_iff_not_dvd.2 fun h => ?_
      have := natDegree_le_of_dvd h (hm _).ne_zero
      rw [(hb v).2.1, (hc v).2.1] at this
      omega
  · have hE : ∀ d, 1 ≤ d → d ≤ N → ¬ Exc g d l := fun d h1 h2 h => hB (Or.inr ⟨d, h1, h2, h⟩)
    beta_reduce
    split_ifs
    · exact fun x hx y hy h => (ha v).apart hl (hE N (by omega) le_rfl) hx hy h
    · intro x hx y hy h
      rcases mem_rootsBar_mul (hm _) (hm _) hx with hx | hx <;> rcases mem_rootsBar_mul (hm _) (hm _) hy with hy | hy
      · exact (hb v).apart hl (hE p (by omega) (by omega)) hx hy h
      · exact absurd h ((hb v).cross (hc v) (by omega) (by omega) hl (hE p (by omega) (by omega)) hx hy)
      · exact absurd h.symm ((hb v).cross (hc v) (by omega) (by omega) hl (hE p (by omega) (by omega)) hy hx)
      · exact (hc v).apart hl (hE (N - p) (by omega) (by omega)) hx hy h
  · beta_reduce
    split_ifs
    · exact fun x hx => (ha v).avoid hl hx (hχ v j)
    · intro x hx
      rcases mem_rootsBar_mul (hm _) (hm _) hx with hx | hx
      · exact (hb v).avoid hl hx (hχ v j)
      · exact (hc v).avoid hl hx (hχ v j)
  · simp only [if_true]
    rintro ⟨q, ⟨r, hr⟩, hq⟩
    rcases (hirr (a v₀)).isUnit_or_isUnit hr with h | h
    · have := natDegree_eq_zero_of_isUnit h
      omega
    · have h0 := (hm (a v₀)).ne_zero
      have h1 := (ha v₀).2.1
      rw [hr] at h0 h1
      rw [natDegree_mul (left_ne_zero_of_mul h0) (right_ne_zero_of_mul h0), natDegree_eq_zero_of_isUnit h] at h1
      omega
  · simp only [if_neg hv.symm]
    exact dvd_mul_right _ _
  · rw [(hb v₁).2.1]
    exact ⟨hp, hp1, hp2⟩
end GlobalTheory.MemN.GoodEx
