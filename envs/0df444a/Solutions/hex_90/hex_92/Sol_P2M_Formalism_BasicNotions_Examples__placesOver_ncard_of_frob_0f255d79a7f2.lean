-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__placesOver_ncard_of_frob_0f255d79a7f2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T08:08:35.213154+00:00
-- url     : https://prove2.me/submissions/f91788c9-693b-40a3-b5b6-a43018bc32f3

import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_01.hex_75.Def_Formalism_GaloisCohomology_GaloisCohomologyProofs_LdataNonempty
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_cc.hex_f7.Def_Formalism_LocalRingCardinality_SpanPowerMembership_PlacesOverNcardOfSplitInj
import Theorems.hex_e6.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_frob
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_83.hex_22.Thm_Formalism_FrobeniusOrbits_galE_eq_one_iff
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_f1.hex_a7.Thm_Formalism_FrobeniusOrbits_hostE_isGalois
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_35.hex_32.Thm_Formalism_HC_HostAx_galE_eq_one_iff
import Theorems.hex_61.hex_7d.Thm_Formalism_HC_HostAx_hostE_isGalois
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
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
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
variable {R : Ranks} (H : Host R)
open Ideal Polynomial
namespace Formalism.BasicNotions.Examples₂
theorem _root_.solution (p : ℕ) [hp : Fact p.Prime] (hpN : ¬ p ∣ H.condN)
    (hF : ∀ (P : Ideal (𝓞 H.E)) [P.IsPrime] [P.LiesOver (span {(p : ℤ)})] (σ : H.E ≃ₐ[ℚ] H.E),
      IsArithFrobAt ℤ σ P → H.galE σ = 1) :
    (placesOver H.E p).ncard = Module.finrank ℚ H.E := by
  classical
  have := H.hostE_isGalois
  have : IsGaloisGroup Gal(H.E/ℚ) ℤ (𝓞 H.E) := IsGaloisGroup.of_isFractionRing _ _ _ ℚ H.E
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp.out
  have hpI : (span {(p : ℤ)}).IsPrime := (span_singleton_prime hpZ.ne_zero).2 hpZ
  have hpM : (span {(p : ℤ)}).IsMaximal :=
    hpI.isMaximal (by rw [Ne, span_singleton_eq_bot]; exact hpZ.ne_zero)
  obtain ⟨⟨P, hPp, hPl⟩⟩ : Nonempty ((span {(p : ℤ)}).primesOver (𝓞 H.E)) := inferInstance
  obtain ⟨hex, -, -, hin⟩ := H.der.frob p hpN P

  obtain ⟨σF, hσF⟩ := hex
  have hg1 : H.galE σF = 1 := hF P σF hσF
  have hσ1 : σF = 1 := (H.galE_eq_one_iff σF).1 hg1
  subst hσ1
  have hunder : P.under ℤ = span {(p : ℤ)} := (Ideal.LiesOver.over (P := P) (p := span {(p : ℤ)})).symm
  have hcardZ : Nat.card (ℤ ⧸ span {(p : ℤ)}) = p := by
    rw [Nat.card_congr (Int.quotientSpanNatEquivZMod p).toEquiv, Nat.card_zmod]
  have hfrob : ∀ x : 𝓞 H.E, x - x ^ p ∈ P := by
    intro x
    have := hσF x
    rw [hunder, hcardZ] at this
    simpa using this

  have hne0 : ∀ I : Ideal (𝓞 H.E), I.LiesOver (span {(p : ℤ)}) → I ≠ ⊥ := by
    rintro I hI rfl
    have h0 : span {(p : ℤ)} = ⊥ := by
      rw [hI.over]; exact Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective ℤ (𝓞 H.E))
    exact hpZ.ne_zero (span_singleton_eq_bot.1 h0)
  have hP0 : P ≠ ⊥ := hne0 P hPl
  have hPM : P.IsMaximal := hPp.isMaximal hP0
  let : Field (𝓞 H.E ⧸ P) := Ideal.Quotient.field P
  have : Finite (𝓞 H.E ⧸ P) := Ideal.finiteQuotientOfFreeOfNeBot P hP0
  let : Fintype (𝓞 H.E ⧸ P) := Fintype.ofFinite _
  have hne : (X ^ p - X : (𝓞 H.E ⧸ P)[X]) ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero _ hp.out.one_lt
  have hroot : ∀ y : 𝓞 H.E ⧸ P, y ∈ (X ^ p - X : (𝓞 H.E ⧸ P)[X]).roots := by
    intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [mem_roots hne, IsRoot, eval_sub, eval_pow, eval_X, ← map_pow, ← map_sub,
      Ideal.Quotient.eq_zero_iff_mem, ← neg_mem_iff, neg_sub]
    exact hfrob x
  have hle : Fintype.card (𝓞 H.E ⧸ P) ≤ p := by
    calc Fintype.card (𝓞 H.E ⧸ P) = (Finset.univ : Finset (𝓞 H.E ⧸ P)).card := rfl
      _ ≤ (X ^ p - X : (𝓞 H.E ⧸ P)[X]).roots.toFinset.card :=
          Finset.card_le_card (fun y _ => Multiset.mem_toFinset.2 (hroot y))
      _ ≤ (X ^ p - X : (𝓞 H.E ⧸ P)[X]).roots.card := Multiset.toFinset_card_le _
      _ ≤ (X ^ p - X : (𝓞 H.E ⧸ P)[X]).natDegree := card_roots' _
      _ = p := FiniteField.X_pow_card_sub_X_natDegree_eq _ hp.out.one_lt
  have hnorm : absNorm P = p ^ ((span {(p : ℤ)}).inertiaDeg' P) :=
    absNorm_eq_pow_inertiaDeg' P hp.out
  have hcardk : absNorm P = Fintype.card (𝓞 H.E ⧸ P) := by
    rw [absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
  have hf : P.inertiaDeg ℤ = 1 := by
    rw [← inertiaDeg'_eq_inertiaDeg (span {(p : ℤ)}) P]
    have hpos : 0 < (span {(p : ℤ)}).inertiaDeg' P := by
      rw [inertiaDeg'_eq_inertiaDeg (span {(p : ℤ)}) P]; exact inertiaDeg_pos P ℤ
    have hle' : p ^ (span {(p : ℤ)}).inertiaDeg' P ≤ p ^ 1 := by
      rw [← hnorm, hcardk, pow_one]; exact hle
    have := (Nat.pow_le_pow_iff_right hp.out.one_lt).1 hle'
    omega

  have hinert : Nat.card (P.inertia Gal(H.E/ℚ)) = 1 := by
    have : P.inertia Gal(H.E/ℚ) = ⊥ := by
      ext σ
      rw [AddSubgroup.mem_inertia, Subgroup.mem_bot]
      exact hin σ
    rw [this]; exact Subgroup.card_bot
  have key := ncard_primesOver_mul_card_inertia_mul_finrank (G := Gal(H.E/ℚ)) (span {(p : ℤ)}) P
  rw [hinert, hf, mul_one, mul_one, IsGalois.card_aut_eq_finrank] at key

  rw [← key]
  have himg : (fun v : HeightOneSpectrum (𝓞 H.E) => v.asIdeal) '' placesOver H.E p =
      (span {(p : ℤ)}).primesOver (𝓞 H.E) := by
    ext I
    constructor
    · rintro ⟨v, hv, rfl⟩
      refine ⟨v.isPrime, ⟨?_⟩⟩
      have hle : span {(p : ℤ)} ≤ v.asIdeal.under ℤ := by
        rw [span_le, Set.singleton_subset_iff]
        change algebraMap ℤ (𝓞 H.E) p ∈ v.asIdeal
        have hv' : ((p : ℕ) : 𝓞 H.E) ∈ v.asIdeal := hv
        simpa using hv'
      exact hpM.eq_of_le (Ideal.IsPrime.under ℤ v.asIdeal).ne_top hle
    · rintro ⟨hI, hIl⟩
      refine ⟨⟨I, hI, hne0 I hIl⟩, ?_, rfl⟩
      change ((p : ℕ) : 𝓞 H.E) ∈ I
      have : (p : ℤ) ∈ I.under ℤ := by rw [← hIl.over]; exact mem_span_singleton_self _
      simpa using this
  rw [← himg, Set.ncard_image_of_injective _ (fun v w h => HeightOneSpectrum.ext h)]
end Formalism.BasicNotions.Examples₂
