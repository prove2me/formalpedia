-- Prove2me | solution 1 for GlobalTheory.NormSurjMod.normOnto_span_nat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:54:15.106539+00:00
-- url     : https://prove2.me/submissions/eaf578d9-eca1-4ff4-9c41-d54b51e25b1f

import Mathlib
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_4f.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormOntoOfLeRadical
import Definitions.hex_41.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormEquationModN
import Theorems.hex_19.hex_64.Thm_GlobalTheory_NormSurjMod_host_bar_bar
import Theorems.hex_d1.hex_1d.Thm_GlobalTheory_NormSurjMod_host_base_element_add_conj
import Theorems.hex_1d.hex_9e.Thm_GlobalTheory_NormSurjMod_exists_bar_sub_notMem
import Theorems.hex_8a.hex_3f.Thm_GlobalTheory_NormSurjMod_normOnto_finset_inf
import Theorems.hex_fc.hex_84.Thm_GlobalTheory_NormSurjMod_normOnto_inert
import Theorems.hex_3f.hex_b0.Thm_GlobalTheory_NormSurjMod_normOnto_of_le_radical
import Theorems.hex_76.hex_b6.Thm_GlobalTheory_NormSurjMod_normOnto_pow
import Theorems.hex_38.hex_59.Thm_GlobalTheory_NormSurjMod_normOnto_split
import Theorems.hex_6d.hex_1f.Thm_GlobalTheory_NormSurjMod_stable_inf_comap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.NormSurjMod
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.NormSurjMod
theorem _root_.solution (H : Host E) (N : ℕ) (hN : 0 < N) :
    NormOnto (H.bar : 𝓞 E →+* 𝓞 E) (Ideal.span {(N : 𝓞 E)}) := by
  classical
  set σ : 𝓞 E →+* 𝓞 E := (H.bar : 𝓞 E →+* 𝓞 E) with hσdef
  have hσa : ∀ a, σ a = H.bar a := fun a => rfl
  have hσ : ∀ a, σ (σ a) = a := fun a => host_bar_bar H a
  have hw : H.w0 + σ H.w0 = 1 := host_base_element_add_conj H
  set I : Ideal (𝓞 E) := Ideal.span {(N : 𝓞 E)} with hIdef
  have hIstab : ∀ a ∈ I, σ a ∈ I := by
    intro a ha
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    exact Ideal.mem_span_singleton'.2 ⟨σ b, by rw [map_mul, map_natCast]⟩
  have hI0 : I ≠ ⊥ := by
    rw [hIdef, Ne, Ideal.span_singleton_eq_bot]
    exact_mod_cast hN.ne'
  have hfinP := Ideal.finite_minimalPrimes_of_isNoetherianRing (𝓞 E) I
  set s := hfinP.toFinset with hs
  have hPs : ∀ P ∈ s, P.IsPrime ∧ I ≤ P := fun P hP => ((hfinP.mem_toFinset).1 hP).1
  have hmax : ∀ P ∈ s, P.IsMaximal := fun P hP =>
    (hPs P hP).1.isMaximal (fun h0 => hI0 (le_bot_iff.1 (h0 ▸ (hPs P hP).2)))
  have hloc : ∀ P ∈ s, NormOnto σ (P ⊓ P.comap σ) := by
    intro P hP
    have hPm := hmax P hP
    have hsurj : Function.Surjective σ := fun a => ⟨σ a, hσ a⟩
    by_cases hst : P.comap σ = P
    · rw [hst, inf_idem]
      have hPne : P ≠ ⊥ := fun h0 => hI0 (le_bot_iff.1 (h0 ▸ (hPs P hP).2))
      obtain ⟨b, hb⟩ := exists_bar_sub_notMem H P hPm.ne_top
      exact normOnto_inert σ hσ P hPm (Ideal.finiteQuotientOfFreeOfNeBot P hPne) hst ⟨b, hb⟩
    · exact normOnto_split σ hσ P hPm (Ideal.comap_isMaximal_of_surjective σ hsurj) hst
  set K := s.inf fun P => P ⊓ P.comap σ with hK
  have hKn : NormOnto σ K := normOnto_finset_inf σ hσ s hmax hloc
  have hKstab : ∀ a ∈ K, σ a ∈ K := by
    intro a ha
    rw [hK, Submodule.mem_finsetInf] at ha ⊢
    exact fun P hP => stable_inf_comap σ hσ P a (ha P hP)
  have hIK : I ≤ K := by
    intro a ha
    rw [hK, Submodule.mem_finsetInf]
    intro P hP
    exact Ideal.mem_inf.2 ⟨(hPs P hP).2 ha, Ideal.mem_comap.2 ((hPs P hP).2 (hIstab a ha))⟩
  have hKrad : K ≤ I.radical := by
    rw [← Ideal.sInf_minimalPrimes]
    refine le_sInf fun P hP => ?_
    have hP' : P ∈ s := hfinP.mem_toFinset.2 hP
    exact le_trans (Finset.inf_le (f := fun P : Ideal (𝓞 E) => P ⊓ P.comap σ) hP') inf_le_left
  obtain ⟨m, hm⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hKrad (IsNoetherian.noetherian K)
  have hpow := normOnto_pow σ H.w0 hσ hw K hKstab hKn (m + 1) (by omega)
  refine normOnto_of_le_radical σ (K ^ (m + 1)) I
    (le_trans (Ideal.pow_le_pow_right (Nat.le_succ m)) hm) ?_ hpow
  rw [Ideal.radical_pow K (Nat.succ_ne_zero m)]
  exact le_trans hIK Ideal.le_radical
end GlobalTheory.NormSurjMod
