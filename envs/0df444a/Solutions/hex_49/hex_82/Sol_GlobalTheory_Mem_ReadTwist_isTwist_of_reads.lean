-- Prove2me | solution 1 for GlobalTheory.Mem.ReadTwist.isTwist_of_reads
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:40:36.916228+00:00
-- url     : https://prove2.me/submissions/0196fcab-f9e3-41ce-8cbe-fe3987ac289c

import Mathlib
import Definitions.hex_bf.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TrueColumnChoicesHeckeCharReferenceEqOne
import Definitions.hex_2a.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdeleCharacterTrivialOnLocalUnits
import Definitions.hex_af.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnderEqOfMapEq
import Definitions.hex_7e.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistPowUnitsOfUnderEq
import Definitions.hex_26.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinAfMemIntUIff
import Theorems.hex_94.hex_21.Thm_GlobalTheory_Mem_ReadTwist_trivOn
import Theorems.hex_fe.hex_8c.Thm_GlobalTheory_Mem_ReadTwist_tameAt
import Theorems.hex_3f.hex_9e.Thm_GlobalTheory_Mem_ReadTwist_inert_pow_iff
import Theorems.hex_c7.hex_c4.Thm_GlobalTheory_Mem_ReadTwist_exists_under_eq
import Theorems.hex_a4.hex_1c.Thm_GlobalTheory_Mem_ReadTwist_plc_under_eq_iff
import Theorems.hex_96.hex_0d.Thm_GlobalTheory_Mem_Col2_Reads_orderDvd
import Theorems.hex_8d.hex_d1.Thm_GlobalTheory_Mem_GoodPlace_goodPl_under_iff
import Theorems.hex_16.hex_78.Thm_GlobalTheory_Mem_Chr_twist_pow_units_of_under_eq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2
open scoped TensorProduct
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.ReadTwist
theorem solution : ∀ (R : Ranks) (H : Formalism.BasicNotions.Host R) (K : Type) [Field K] (σ : K →+* ℂ) (S : Set ℕ) (μ : Formalism.L2.DIV.Tup H.F H.E K S) (ξ : HChar H.E), Reads σ (μ.1 : Formalism.L2.DIV.Chr H.F H.E K) ξ → IsTwist H S ξ ∧ (∀ v : HeightOneSpectrum (𝓞 H.F), v ∈ Formalism.L2.DIV.Qprime (μ.1 : Formalism.L2.DIV.Chr H.F H.E K) ↔ ∃ P : HeightOneSpectrum (𝓞 H.E), P.under (𝓞 H.F) = v ∧ ¬ ξ.UnrAt P) ∧ ∀ p : ℕ, p.Prime → (Formalism.L2.DIV.IsBaseChar p (μ.1 : Formalism.L2.DIV.Chr H.F H.E K) ↔ IsDelta (H := H) p ξ) := by
  intro R H K _ σ S μ ξ h
  have ramified (v : HeightOneSpectrum (𝓞 H.F)) :
      v ∈ Formalism.L2.DIV.Qprime (μ.1 : Formalism.L2.DIV.Chr H.F H.E K) ↔
        ∃ P : HeightOneSpectrum (𝓞 H.E), P.under (𝓞 H.F) = v ∧ ¬ ξ.UnrAt P := by
    have h1 := inert_pow_iff h v 1
    simp only [pow_one] at h1
    refine (not_congr h1).trans ?_
    simp only [not_forall, exists_prop, HChar.UnrAt]
  obtain ⟨⟨⟨⟨-, hfin⟩, hF⟩, hw⟩, hg⟩ := μ.2
  have htw : IsTwist H S ξ := by
    refine ⟨?_, trivOn h hF, tameAt h fun v => Subgroup.mem_iInf.1 hw v, fun P hP => ?_⟩
    · obtain ⟨n, hn, e⟩ := isOfFinOrder_iff_pow_eq_one.1 hfin
      exact ⟨n, hn, h.orderDvd e⟩
    · rw [← GlobalTheory.Mem.GoodPlace.goodPl_under_iff]
      by_contra hn
      exact (ramified _).2 ⟨P, rfl, hP⟩ (Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 hg _) hn)
  refine ⟨htw, ramified, fun p hp => ⟨fun hb => ⟨htw.1, htw.2.1, htw.2.2.1, fun P hP => ?_, fun P hP n => ?_⟩,
    fun hd => ⟨hp, fun v => ⟨fun hv n => ?_, fun hv hq => ?_⟩⟩⟩⟩
  · by_contra hn
    exact (hb.2 _).2 (fun e => hP ((plc_under_eq_iff P hp).1 e)) ((ramified _).2 ⟨P, rfl, hn⟩)
  · rw [← (hb.2 _).1 ((plc_under_eq_iff (F := H.F) P hp).2 hP) n, inert_pow_iff h]
    exact ⟨fun hx Q hQ => twist_pow_units_of_under_eq R H S ξ htw Q P hQ n hx, fun hx => hx P rfl⟩
  · rw [inert_pow_iff h]
    obtain ⟨P, rfl⟩ := exists_under_eq (E := H.E) v
    exact ⟨fun hx => (hd.ine P ((plc_under_eq_iff P hp).1 hv) n).1 (hx P rfl),
      fun hn Q hQ => (hd.ine Q ((plc_under_eq_iff (F := H.F) Q hp).1 (hQ ▸ hv)) n).2 hn⟩
  · obtain ⟨P, rfl, hP⟩ := (ramified _).1 hq
    exact hP (hd.unr P fun e => hv ((plc_under_eq_iff P hp).2 e))
