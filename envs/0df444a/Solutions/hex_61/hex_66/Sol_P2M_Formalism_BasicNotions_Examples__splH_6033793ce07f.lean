-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__splH_6033793ce07f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T08:09:00.998568+00:00
-- url     : https://prove2.me/submissions/54546f61-7696-44c9-b5e3-9e10b1f3eda1

import Definitions.hex_6e.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PsiEDef
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_e0.hex_ad.Def_Formalism_LocalRingCardinality_SpanPowerMembership_LocAtA
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_ca.hex_55.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Places
import Definitions.hex_10.hex_d5.Def_Formalism_LocalRingCardinality_SpanPowerMembership_LocAtB
import Theorems.hex_37.hex_6d.Thm_P2M_Formalism_BasicNotions_Examples__splitAt_nonempty_7f9708a18f90
import Theorems.hex_32.hex_f8.Thm_P2M_Formalism_BasicNotions_Examples__exists_emb_a48223395d4c
import Theorems.hex_d5.hex_75.Thm_P2M_Formalism_BasicNotions_Examples__exists_sqrt_e3a299d3e49c
import Theorems.hex_1e.hex_1b.Thm_P2M_Formalism_BasicNotions_Examples__val_eq_of_split_db5577d61dae
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c



set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂
open NumberField IsDedekindDomain HeightOneSpectrum WithZero ValuativeRel Formalism.MainNotions.S.Loc
open scoped TensorProduct
variable {R : Ranks} (H : Host R)
namespace Formalism.BasicNotions.Examples₂
theorem _root_.solution (hg : ∀ k, (placesOver H.E (H.g k)).ncard = Module.finrank ℚ H.E)
    (hj : ∀ k, H.g k ≠ 2 ∧ jacobiSym (-(H.d : ℤ)) (H.g k) = 1) (v : HeightOneSpectrum (𝓞 H.F))
    (hv : resChar v ∈ ({H.g 0, H.g 1} : Finset ℕ)) :
    Nonempty (SplitAt (slocH H v).Fp (slocH H v).Ep (slocH H v).cj (resChar v)) := by
  obtain ⟨k, hk⟩ : ∃ k, resChar v = H.g k := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
  have hp : (resChar v).Prime := resChar_prime v
  have hmem : ((resChar v : ℕ) : 𝓞 H.F) ∈ v.asIdeal := resChar_mem v
  have hspl : (placesOver H.E (resChar v)).ncard = Module.finrank ℚ H.E := by
    rw [hk]; exact hg k
  have hval : v.valuation H.F ((resChar v : ℕ) : H.F) = exp (-1 : ℤ) :=
    val_eq_of_split H (resChar v) hp hspl v hmem
  have hj2 : resChar v ≠ 2 := by rw [hk]; exact (hj k).1
  have hjac : jacobiSym (-(H.d : ℤ)) (resChar v) = 1 := by rw [hk]; exact (hj k).2
  obtain ⟨r, hr⟩ := exists_sqrt v (resChar v) H.d hp hj2 hmem hjac
  have hdpos : 0 < H.d := lt_of_le_of_lt (Nat.zero_le _) H.qd_big.2
  have hb0 : H.sqd ≠ 0 := by
    intro h0
    have h1 := H.sqd_sq
    rw [h0] at h1
    have h3 : (H.d : H.E) = 0 := by linear_combination h1
    exact hdpos.ne' (by exact_mod_cast h3)
  have hb : conjF H H.sqd = -H.sqd := by
    show H.conj H.sqd = -H.sqd
    have h1 := H.gal_sqd H.conj
    have hg1 : H.gal H.conj = R.toFrame.cc := H.gal.apply_symm_apply _
    rw [hg1] at h1
    have hc : (((R.toFrame.cc.1.2 : ℤˣ) : ℤ)) = -1 := by
      first
      | rfl
      | decide
      | simp [Formalism.HC.Frame.cc]
    rw [h1, hc]
    simp
  have hfix : ∀ x, conjF H x = x → ∃ a, algebraMap H.F H.E a = x :=
    fun x hx => ⟨⟨x, (conj_eq_self_iff H x).1 hx⟩, rfl⟩
  obtain ⟨φ⟩ := exists_emb (conjF H) (conjF_conjF H) hfix H.sqd hb0 hb H.d H.sqd_sq r hr
  exact splitAt_nonempty (conjF H) (conjF_conjF H) (finrank_FE H) v φ H.sqd hb0 hb hval
end Formalism.BasicNotions.Examples₂
