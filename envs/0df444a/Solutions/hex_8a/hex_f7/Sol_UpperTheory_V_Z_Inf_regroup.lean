-- Prove2me | solution 1 for UpperTheory.V.Z.Inf.regroup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:59:33.689584+00:00
-- url     : https://prove2.me/submissions/bde7dd47-53fe-4d19-8ef6-9c6a39dea581

import Mathlib
import Definitions.hex_2e.hex_cb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ArchimedeanSchwartz_ExpIndep
import Definitions.hex_e4.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvOneSubBound
import Definitions.hex_6d.hex_de.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ArchimedeanSchwartz_ArchimedeanDerivatives_Regroup
import Theorems.hex_dd.hex_64.Thm_GlobalTheory_HenQ_Regroup_core
import Theorems.hex_75.hex_4b.Thm_GlobalTheory_HenQ_Regroup_exists_above
import Theorems.hex_44.hex_c0.Thm_GlobalTheory_HenQ_Regroup_fac_inert
import Theorems.hex_e3.hex_71.Thm_GlobalTheory_HenQ_Regroup_fiber_inert
import Theorems.hex_0b.hex_57.Thm_GlobalTheory_HenQ_Regroup_fiber_split
import Theorems.hex_d5.hex_da.Thm_GlobalTheory_HenQ_Regroup_mem_fin
import Theorems.hex_0b.hex_df.Thm_GlobalTheory_HenQ_Regroup_multipliable_E
import Theorems.hex_06.hex_3c.Thm_GlobalTheory_HenQ_Regroup_sum_eq
import Theorems.hex_1d.hex_ef.Thm_GlobalTheory_HenQ_Regroup_term_pos
import Theorems.hex_f9.hex_a9.Thm_GlobalTheory_HenQ_Regroup_two_le_absNorm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open NumberField IsDedekindDomain Polynomial GlobalTheory.HenQ
namespace UpperTheory.V.Z.Inf
namespace ArchimedeanTermRegrouping
private theorem term_pos (K E : Type) [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E] (v : HeightOneSpectrum (𝓞 E)) :
    1 ≤ (v.under (𝓞 K)).asIdeal.ramificationIdx' v.asIdeal * (v.under (𝓞 K)).asIdeal.inertiaDeg' v.asIdeal := by
  haveI := v.isMaximal
  haveI : v.asIdeal.LiesOver (v.under (𝓞 K)).asIdeal := ⟨rfl⟩
  haveI := (v.under (𝓞 K)).isMaximal
  have h1 := Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver v.asIdeal (v.under (𝓞 K)).ne_bot
  have h2 := Ideal.inertiaDeg'_pos (p := (v.under (𝓞 K)).asIdeal) (P := v.asIdeal)
  exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero h1 h2.ne')
private theorem mem_fin (K E : Type) [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E] (v : HeightOneSpectrum (𝓞 E)) :
    v.asIdeal ∈ IsDedekindDomain.primesOverFinset (v.under (𝓞 K)).asIdeal (𝓞 E) := by
  haveI := (v.under (𝓞 K)).isMaximal
  rw [IsDedekindDomain.mem_primesOverFinset_iff (v.under (𝓞 K)).ne_bot]
  exact ⟨v.isPrime, ⟨rfl⟩⟩
private theorem sum_eq (K E : Type) [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E] (hE : Module.finrank K E = 2) (p : HeightOneSpectrum (𝓞 K)) :
    ∑ P ∈ IsDedekindDomain.primesOverFinset p.asIdeal (𝓞 E), p.asIdeal.ramificationIdx' P * p.asIdeal.inertiaDeg' P = 2 := by
  haveI := p.isMaximal
  rw [Ideal.sum_ramification_inertia (𝓞 E) K E p.ne_bot, hE]
private theorem exists_above (K E : Type) [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E]
    (v : HeightOneSpectrum (𝓞 K)) : ∃ w : HeightOneSpectrum (𝓞 E), w.under (𝓞 K) = v := by
  haveI := v.isMaximal
  obtain ⟨P, hPm, hP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 E) v.asIdeal
  have hne : P ≠ ⊥ := by
    intro h
    apply v.ne_bot
    rw [hP.over, h]
    exact Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 E))
  refine ⟨⟨P, hPm.isPrime, hne⟩, ?_⟩
  ext1
  rw [HeightOneSpectrum.under_asIdeal]
  exact hP.over.symm
private theorem fiber_split (K E : Type) [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E] (hE : Module.finrank K E = 2)
    (w w' v : HeightOneSpectrum (𝓞 E)) (hw' : w'.under (𝓞 K) = w.under (𝓞 K))
    (hv : v.under (𝓞 K) = w.under (𝓞 K)) (hne : w' ≠ w) : v = w ∨ v = w' := by
  by_contra h
  push_neg at h
  have hvw : v.asIdeal ≠ w.asIdeal := fun e => h.1 (HeightOneSpectrum.ext e)
  have hvw' : v.asIdeal ≠ w'.asIdeal := fun e => h.2 (HeightOneSpectrum.ext e)
  have hww' : w'.asIdeal ≠ w.asIdeal := fun e => hne (HeightOneSpectrum.ext e)
  set p := w.under (𝓞 K)
  have hsub : ({v.asIdeal, w'.asIdeal, w.asIdeal} : Finset (Ideal (𝓞 E))) ⊆
      IsDedekindDomain.primesOverFinset p.asIdeal (𝓞 E) := by
    intro P hP
    simp only [Finset.mem_insert, Finset.mem_singleton] at hP
    rcases hP with rfl | rfl | rfl
    · have := mem_fin K E v; rwa [hv] at this
    · have := mem_fin K E w'; rwa [hw'] at this
    · exact mem_fin K E w
  have hle := Finset.sum_le_sum_of_subset (f := fun P => p.asIdeal.ramificationIdx' P * p.asIdeal.inertiaDeg' P) hsub
  rw [sum_eq K E hE p] at hle
  rw [Finset.sum_insert (by simp [hvw, hvw']), Finset.sum_insert (by simp [hww']), Finset.sum_singleton] at hle
  have a := term_pos K E v
  have b := term_pos K E w'
  have c : 1 ≤ p.asIdeal.ramificationIdx' w.asIdeal * p.asIdeal.inertiaDeg' w.asIdeal := term_pos K E w
  rw [hv] at a
  rw [hw'] at b
  omega
private theorem fiber_inert (K E : Type) [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E] (hE : Module.finrank K E = 2)
    (w v : HeightOneSpectrum (𝓞 E)) (hN : Ideal.absNorm w.asIdeal = Ideal.absNorm (w.under (𝓞 K)).asIdeal ^ 2)
    (hv : v.under (𝓞 K) = w.under (𝓞 K)) : v = w := by
  by_contra h
  have hvw : v.asIdeal ≠ w.asIdeal := fun e => h (HeightOneSpectrum.ext e)
  set p := w.under (𝓞 K)
  haveI := w.isMaximal
  haveI : w.asIdeal.LiesOver p.asIdeal := ⟨rfl⟩
  have hf := Ideal.absNorm_eq_pow_inertiaDeg'_of_liesOver w.asIdeal p.asIdeal p.isPrime p.ne_bot
  rw [hN] at hf
  have hf2 : p.asIdeal.inertiaDeg' w.asIdeal = 2 :=
    (Nat.pow_right_injective (GlobalTheory.HenQ.Regroup.two_le_absNorm p) hf).symm
  have hsub : ({v.asIdeal, w.asIdeal} : Finset (Ideal (𝓞 E))) ⊆
      IsDedekindDomain.primesOverFinset p.asIdeal (𝓞 E) := by
    intro P hP
    simp only [Finset.mem_insert, Finset.mem_singleton] at hP
    rcases hP with rfl | rfl
    · have := mem_fin K E v; rwa [hv] at this
    · exact mem_fin K E w
  have hle := Finset.sum_le_sum_of_subset (f := fun P => p.asIdeal.ramificationIdx' P * p.asIdeal.inertiaDeg' P) hsub
  rw [sum_eq K E hE p] at hle
  rw [Finset.sum_insert (by simp [hvw]), Finset.sum_singleton, hf2] at hle
  have a := term_pos K E v
  rw [hv] at a
  have he := Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w.asIdeal p.ne_bot
  have : 1 ≤ p.asIdeal.ramificationIdx' w.asIdeal := Nat.one_le_iff_ne_zero.mpr he
  nlinarith
private theorem core (K E : Type) [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E] (hE : Module.finrank K E = 2)
    (MainNotions : Set (HeightOneSpectrum (𝓞 K))) (SE : Set (HeightOneSpectrum (𝓞 E)))
    (BK : HeightOneSpectrum (𝓞 K) → Multiset ℂ) (BE : HeightOneSpectrum (𝓞 E) → Multiset ℂ) (c₀ : ℝ) (r : ℕ)
    (hSE : ∀ w : HeightOneSpectrum (𝓞 E), w ∈ SE ↔ w.under (𝓞 K) ∈ MainNotions)
    (hBE : ∀ w : HeightOneSpectrum (𝓞 E), w ∉ SE → Multiset.card (BE w) ≤ r ∧
      ∀ b ∈ BE w, ‖b‖ ≤ (Ideal.absNorm w.asIdeal : ℝ) ^ c₀)
    (hloc : ∀ w : HeightOneSpectrum (𝓞 E), w ∉ SE →
      (Ideal.absNorm w.asIdeal = Ideal.absNorm (w.under (𝓞 K)).asIdeal ∧ ∃ w' : HeightOneSpectrum (𝓞 E), w' ≠ w ∧
        w'.under (𝓞 K) = w.under (𝓞 K) ∧ BK (w.under (𝓞 K)) = BE w + BE w') ∨
      (Ideal.absNorm w.asIdeal = Ideal.absNorm (w.under (𝓞 K)).asIdeal ^ 2 ∧ ∃ B' : Multiset ℂ,
        BE w = B'.map (· ^ 2) ∧ BK (w.under (𝓞 K)) = B' + B'.map Neg.neg))
    (s : ℂ) (hs : c₀ + 1 < s.re) : eulerL K BK MainNotions s = eulerL E BE SE s := by
  classical
  have hE' := (GlobalTheory.HenQ.Regroup.multipliable_E E SE BE c₀ r hBE s hs).hasProd
  let e : (Σ p : {p : HeightOneSpectrum (𝓞 K) // p ∉ MainNotions},
      {w : HeightOneSpectrum (𝓞 E) // w.under (𝓞 K) = p.1}) ≃ {w : HeightOneSpectrum (𝓞 E) // w ∉ SE} :=
    { toFun := fun x => ⟨x.2.1, by rw [hSE, x.2.2]; exact x.1.2⟩
      invFun := fun w => ⟨⟨w.1.under (𝓞 K), (hSE w.1).not.mp w.2⟩, ⟨w.1, rfl⟩⟩
      left_inv := by rintro ⟨⟨p, hp⟩, ⟨w, hw⟩⟩; simp only at hw; subst hw; rfl
      right_inv := by intro w; rfl }
  have h2 := (e.hasProd_iff).mpr hE'
  refine (h2.sigma (g := fun p : {p : HeightOneSpectrum (𝓞 K) // p ∉ MainNotions} =>
    ((BK p.1).map fun b => (1 - b * ((Ideal.absNorm p.1.asIdeal : ℕ) : ℂ) ^ (-s))⁻¹).prod) ?_).tprod_eq
  rintro ⟨p, hp⟩
  obtain ⟨w, rfl⟩ := exists_above K E p
  have hwS : w ∉ SE := by rw [hSE]; exact hp
  rcases hloc w hwS with ⟨hN, w', hne, hw', hBK⟩ | ⟨hN, B', hBE', hBK⟩
  · have hN' : Ideal.absNorm w'.asIdeal = Ideal.absNorm (w.under (𝓞 K)).asIdeal := by
      rcases hloc w' (by rw [hSE, hw']; exact hp) with ⟨h, -⟩ | ⟨h, -⟩
      · rw [h, hw']
      · exact absurd (fiber_inert K E hE w' w h hw'.symm) (Ne.symm hne)
    let a : {v : HeightOneSpectrum (𝓞 E) // v.under (𝓞 K) = w.under (𝓞 K)} := ⟨w, rfl⟩
    let a' : {v : HeightOneSpectrum (𝓞 E) // v.under (𝓞 K) = w.under (𝓞 K)} := ⟨w', hw'⟩
    have hall : ∀ c : {v : HeightOneSpectrum (𝓞 E) // v.under (𝓞 K) = w.under (𝓞 K)}, c ∈ ({a, a'} : Finset _) := by
      intro c
      rcases fiber_split K E hE w w' c.1 hw' c.2 hne with h | h
      · simp [Subtype.ext_iff, h, a]
      · simp [Subtype.ext_iff, h, a']
    have hne' : a ≠ a' := fun h => hne (congrArg Subtype.val h).symm
    convert hasProd_prod_of_ne_finset_one (L := SummationFilter.unconditional _) (s := ({a, a'} : Finset _)) (fun c hc => absurd (hall c) hc) using 1
    rw [Finset.prod_pair hne']
    dsimp only [e, Equiv.coe_fn_mk, a, a', Function.comp_apply]
    rw [hBK, Multiset.map_add, Multiset.prod_add, hN, hN']
  · let a : {v : HeightOneSpectrum (𝓞 E) // v.under (𝓞 K) = w.under (𝓞 K)} := ⟨w, rfl⟩
    have hall : ∀ c : {v : HeightOneSpectrum (𝓞 E) // v.under (𝓞 K) = w.under (𝓞 K)}, c ∈ ({a} : Finset _) := by
      intro c
      have := fiber_inert K E hE w c.1 hN c.2
      simp [Subtype.ext_iff, this, a]
    convert hasProd_prod_of_ne_finset_one (L := SummationFilter.unconditional _) (s := ({a} : Finset _)) (fun c hc => absurd (hall c) hc) using 1
    rw [Finset.prod_singleton]
    dsimp only [e, Equiv.coe_fn_mk, a, Function.comp_apply]
    have hX : ((Ideal.absNorm w.asIdeal : ℕ) : ℂ) ^ (-s) =
        (((Ideal.absNorm (w.under (𝓞 K)).asIdeal : ℕ) : ℂ) ^ (-s)) ^ 2 := by
      rw [hN, pow_two, Nat.cast_mul, Complex.natCast_mul_natCast_cpow, pow_two]
    rw [hX, hBE', hBK, GlobalTheory.HenQ.Regroup.fac_inert]
end ArchimedeanTermRegrouping
end UpperTheory.V.Z.Inf
end
end

set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Polynomial GlobalTheory.HenQ
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Inf
open ArchimedeanTermRegrouping
namespace UpperTheory.V.Z.Inf
theorem _root_.solution : Regroup := by
  intro K E _ _ _ _ _ hE MainNotions SE BK BE c₀ r hSE _hBK hBE hloc
  refine ⟨c₀ + 1, fun s => ⟨fun hs => core K E hE MainNotions SE BK BE c₀ r hSE
    (fun w hw => ⟨(hBE w hw).1, fun b hb => ((hBE w hw).2 b hb).1⟩) hloc s hs, fun hs => ?_⟩⟩
  unfold eulerLd
  apply core K E hE MainNotions SE (fun p => (BK p).map (·⁻¹)) (fun w => (BE w).map (·⁻¹)) c₀ r hSE
  · intro w hw
    refine ⟨by rw [Multiset.card_map]; exact (hBE w hw).1, fun b hb => ?_⟩
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hb
    exact ((hBE w hw).2 a ha).2
  · intro w hw
    rcases hloc w hw with ⟨hN, w', hne, hw', hBK⟩ | ⟨hN, B', hBE', hBK⟩
    · exact Or.inl ⟨hN, w', hne, hw', by simp only [hBK, Multiset.map_add]⟩
    · refine Or.inr ⟨hN, B'.map (·⁻¹), ?_, ?_⟩
      · simp only [hBE', Multiset.map_map]
        apply Multiset.map_congr rfl
        intro b _
        simp [inv_pow]
      · simp only [hBK, Multiset.map_add, Multiset.map_map]
        congr 1
        apply Multiset.map_congr rfl
        intro b _
        simp [inv_neg]
  · simp only [Complex.sub_re, Complex.one_re]
    linarith
end UpperTheory.V.Z.Inf
