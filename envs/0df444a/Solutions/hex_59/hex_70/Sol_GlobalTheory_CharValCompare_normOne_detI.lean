-- Prove2me | solution 1 for GlobalTheory.CharValCompare.normOne_detI
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T15:31:45.213223+00:00
-- url     : https://prove2.me/submissions/cf38ca33-b395-4fff-8806-f2744e9fde83

import Mathlib
import Definitions.hex_27.hex_89.Def_Formalism_LocalToGlobal_Columns_ScaledRamifiedLattice
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_5f.hex_d1.Def_Development_AbelianVarietyTheory_Counterexamples_PlaceInjectivity_StandardDeterminantUnits
import Definitions.hex_4b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StandardRankOneLatticeOfLocal
import Theorems.hex_3c.hex_da.Thm_GlobalTheory_CharValCompare_intAt_iff
import Theorems.hex_05.hex_41.Thm_GlobalTheory_CharValCompare_conjP_conjP
import Theorems.hex_b0.hex_03.Thm_GlobalTheory_CharValCompare_intAt_star
import Theorems.hex_71.hex_f1.Thm_GlobalTheory_CharValCompare_exists_isFr
import Theorems.hex_5e.hex_5f.Thm_GlobalTheory_CharValCompare_dt_ne
import Theorems.hex_32.hex_17.Thm_GlobalTheory_CharValCompare_val_dual
import Theorems.hex_9c.hex_3b.Thm_GlobalTheory_CharValCompare_val_of_notMem
import Theorems.hex_ea.hex_8e.Thm_GlobalTheory_CharValCompare_gen_detI
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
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
open NumberField IsDedekindDomain Matrix
noncomputable section
open GlobalTheory GlobalTheory.CharValCompare
open Formalism.L2.Col Formalism.HermitianLatticesTheory Formalism.L2.Ker GlobalTheory.Survey.StandardDeterminantUnits
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
namespace GlobalTheory.CharValCompare
theorem _root_.solution {N : Submodule (𝓞 E) (Sp E n)} (hN : IsSdLat N) : NormOne (detI N) := by
  refine ⟨barI (detI N), fun _ => Iff.rfl, ?_⟩
  choose f hf using fun P => exists_isFr P hN.1
  have hg := fun P => gen_detI (hf P)
  have hd : ∀ P : HeightOneSpectrum (𝓞 E), P.valuation E (star (dt (f (conjPrime₂ P))) * dt (f P)) = 1 := fun P => by
    have := val_dual hN (hf (conjPrime₂ P)) (f' := f P) (by rw [conjP_conjP]; exact hf P)
    rwa [conjP_conjP] at this
  have hle : detI N * barI (detI N) ≤ 1 := by
    rw [Submodule.mul_le]
    intro x hx y hy
    obtain ⟨r, hr⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 E) E (x * y) fun P => by
      have h1 := ((hg P).2 x).1 (le_locP P _ hx)
      have h2 := ((hg (conjPrime₂ P)).2 (star y)).1 (le_locP _ _ hy)
      have h3 : IntAt (conjPrime₂ P) (star y / dt (f (conjPrime₂ P))) := by
        rw [intAt_iff, map_div₀]
        exact div_le_one_of_le₀ h2 zero_le
      have h4 := intAt_iff.1 (intAt_star h3)
      rw [conjP_conjP, star_div₀, star_star] at h4
      have h5 : x * y = (x * star (dt (f (conjPrime₂ P)))) * (y / star (dt (f (conjPrime₂ P)))) := by
        have : star (dt (f (conjPrime₂ P))) ≠ 0 := star_ne_zero.2 (dt_ne _)
        field_simp
      rw [h5, map_mul]
      refine mul_le_one' ?_ h4
      rw [← hd P, map_mul, map_mul, mul_comm]
      exact mul_le_mul_right h1 _
    exact Submodule.mem_one.2 ⟨r, hr⟩
  refine le_antisymm hle ?_
  rw [Submodule.one_le]
  by_contra h1
  have hne : (detI N * barI (detI N)).comap (Algebra.linearMap (𝓞 E) E) ≠ ⊤ := fun h => h1 (by
    have : (1 : 𝓞 E) ∈ (detI N * barI (detI N)).comap (Algebra.linearMap (𝓞 E) E) := h ▸ Submodule.mem_top
    simpa using this)
  obtain ⟨M, hM, hle'⟩ := Ideal.exists_le_maximal _ hne
  let P : HeightOneSpectrum (𝓞 E) := ⟨M, hM.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hM (RingOfIntegers.not_isField E)⟩
  obtain ⟨s, hs, h2⟩ := (mem_locP _ _ _).1 (((hg P).2 _).2 le_rfl)
  obtain ⟨t, ht, h3⟩ := (mem_locP _ _ _).1 (((hg (conjPrime₂ P)).2 _).2 le_rfl)
  have h4 : star (t • dt (f (conjPrime₂ P))) ∈ barI (detI N) := by
    show star (star _) ∈ detI N
    rwa [star_star]
  have h5 := Submodule.mul_mem_mul h2 h4
  obtain ⟨r, hr⟩ := Submodule.mem_one.1 (hle h5)
  have h6 : r ∈ P.asIdeal := hle' (by
    rw [Submodule.mem_comap, Algebra.linearMap_apply]
    rwa [hr])
  have h7 : P.valuation E (algebraMap (𝓞 E) E r) = 1 := by
    rw [hr, Algebra.smul_def, Algebra.smul_def, star_mul', ← algebraMap_cO, mul_mul_mul_comm, map_mul, map_mul,
      val_of_notMem hs, val_of_notMem (s := cO E t) ht, mul_comm (dt _), hd P]
    simp
  rw [HeightOneSpectrum.valuation_of_algebraMap] at h7
  exact (HeightOneSpectrum.intValuation_eq_one_iff).1 h7 h6
end GlobalTheory.CharValCompare
