-- Prove2me | solution 1 for MassDataIdxEmb.two_primes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:55:38.728543+00:00
-- url     : https://prove2.me/submissions/ba1ee40b-2b93-4bfd-b28d-30dbe22bd87c

import Mathlib
import Definitions.hex_68.hex_cb.Def_ReciprocityTheory_GaloisValuations_ArithOfA
import Definitions.hex_8f.hex_88.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_SplitTransport
import Definitions.hex_66.hex_c2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_GenOfTwo
import Definitions.hex_53.hex_2b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_PhiBijective
import Definitions.hex_7e.hex_44.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_TwoPrimes
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_11.hex_fb.Thm_MassDataIdxRes_locDeg_one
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
noncomputable section
open MassDataIdxEmb
open NumberField IsDedekindDomain
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace MassDataIdxEmb
theorem _root_.solution (h2 : Module.finrank F E = 2) (l : ℕ) [hl : Fact l.Prime]
    (hsplit : {w : HeightOneSpectrum (𝓞 E) | ((l : ℕ) : 𝓞 E) ∈ w.asIdeal}.ncard = Module.finrank ℚ E)
    (p : HeightOneSpectrum (𝓞 F)) (hp : ((l : ℕ) : 𝓞 F) ∈ p.asIdeal) :
    ∃ Q Q' : Ideal (𝓞 E), Q.IsMaximal ∧ Q'.IsMaximal ∧ Q ≠ Q' ∧ Q.LiesOver p.asIdeal ∧
      Q'.LiesOver p.asIdeal := by
  have := p.isMaximal
  have : Fintype (p.asIdeal.primesOver (𝓞 E)) := Fintype.ofFinite _
  have hsum := Ideal.sum_ramification_inertia_eq_finrank p.asIdeal (𝓞 E)
  have hrk : Module.finrank (𝓞 F) (𝓞 E) = 2 := (IsFractionRing.finrank_eq (𝓞 F) F (𝓞 E) E).symm.trans h2
  rw [hrk] at hsum
  have hterm : ∀ q : p.asIdeal.primesOver (𝓞 E),
      (q : Ideal (𝓞 E)).ramificationIdx (𝓞 F) * (q : Ideal (𝓞 E)).inertiaDeg (𝓞 F) ≤ 1 := by
    intro q
    have hqp : (q : Ideal (𝓞 E)).IsPrime := q.2.1
    have hqo : (q : Ideal (𝓞 E)).LiesOver p.asIdeal := q.2.2
    have hq0 : (q : Ideal (𝓞 E)) ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot p.ne_bot _
    let w : HeightOneSpectrum (𝓞 E) := ⟨q, hqp, hq0⟩
    have hw : ((l : ℕ) : 𝓞 E) ∈ w.asIdeal := by
      have := (Ideal.mem_of_liesOver (q : Ideal (𝓞 E)) p.asIdeal ((l : ℕ) : 𝓞 F)).1 hp
      simpa using this
    obtain ⟨he, hf⟩ := MassDataIdxRes.locDeg_one l hsplit w hw
    change (q : Ideal (𝓞 E)).ramificationIdx ℤ = 1 at he
    change (q : Ideal (𝓞 E)).inertiaDeg ℤ = 1 at hf
    have h1 := Ideal.ramificationIdx_above_le (R := ℤ) p.asIdeal (q : Ideal (𝓞 E))
    have h2 := Ideal.inertiaDeg_above_le (R := ℤ) p.asIdeal (q : Ideal (𝓞 E))
    rw [he] at h1
    rw [hf] at h2
    calc _ ≤ 1 * 1 := Nat.mul_le_mul h1 h2
      _ = 1 := rfl
  have hcard : 2 ≤ Fintype.card (p.asIdeal.primesOver (𝓞 E)) := by
    calc 2 = ∑ q : p.asIdeal.primesOver (𝓞 E),
          (q : Ideal (𝓞 E)).ramificationIdx (𝓞 F) * (q : Ideal (𝓞 E)).inertiaDeg (𝓞 F) := hsum.symm
      _ ≤ ∑ _q : p.asIdeal.primesOver (𝓞 E), 1 := Finset.sum_le_sum fun q _ => hterm q
      _ = _ := by simp
  obtain ⟨q, q', hqq⟩ := Fintype.one_lt_card_iff.1
    (show 1 < Fintype.card (p.asIdeal.primesOver (𝓞 E)) by omega)
  have hqp : (q : Ideal (𝓞 E)).IsPrime := q.2.1
  have hqp' : (q' : Ideal (𝓞 E)).IsPrime := q'.2.1
  have hqo : (q : Ideal (𝓞 E)).LiesOver p.asIdeal := q.2.2
  have hqo' : (q' : Ideal (𝓞 E)).LiesOver p.asIdeal := q'.2.2
  refine ⟨q, q', hqp.isMaximal (Ideal.ne_bot_of_liesOver_of_ne_bot p.ne_bot _),
    hqp'.isMaximal (Ideal.ne_bot_of_liesOver_of_ne_bot p.ne_bot _), fun h => hqq (Subtype.ext h), hqo, hqo'⟩
end MassDataIdxEmb
