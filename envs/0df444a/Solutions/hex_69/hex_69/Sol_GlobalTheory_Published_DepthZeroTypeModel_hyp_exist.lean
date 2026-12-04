-- Prove2me | solution 1 for GlobalTheory.Published.DepthZeroTypeModel.hyp_exist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T05:49:54.048827+00:00
-- url     : https://prove2.me/submissions/e2871be1-3936-420e-8f0d-7b38a99756b3

import Mathlib
import Definitions.hex_cf.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DepthZeroTypeInertia_4c9c4d72e43f0fb4
import Definitions.hex_13.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__TauOneCharacter_88bac91904664109
import Definitions.hex_80.hex_a0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__RestrictMem_e72bf1a192a29d5e
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_d4.hex_21.Thm_GlobalTheory_Published_DepthZeroModel_exists_char
import Theorems.hex_e3.hex_39.Thm_GlobalTheory_Published_DepthZeroModel_inflates_one
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_b5.hex_96.Thm_GlobalTheory_SplitWeil_HasConductor_continuous
import Theorems.hex_a3.hex_17.Thm_ReciprocityTheory_Gal_exists_isPlaceOver


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial GlobalTheory.WeilDeligne GlobalTheory.LocGL GlobalTheory.LocLanglands GlobalTheory.GLq
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.DepthZeroTypeModel
open GlobalTheory.SerSys.TameGen GlobalTheory.Published.DepthZeroModel
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] {g : ℕ} [Fact g.Prime]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
namespace GlobalTheory.Published.DepthZeroTypeModel
theorem _root_.solution (hL : LocalLanglandsGL) (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (p : Nat.Primes) : haveI : Fact p.1.Prime := ⟨p.2⟩
    ∃ (w : HeightOneSpectrum (𝓞 ℚ)) (A : ValuationSubring Ω) (h : IsPlaceOver (F := ℚ) A w)
      (rc : IrrGL (w.adicCompletion ℚ) → WD h) (i : ℚ_[p.1] ≃+* w.adicCompletion ℚ)
      (a : Weil h →* (w.adicCompletion ℚ)ˣ) (red : 𝓞 ℚ →+* ZMod p.1),
      IsRec h rc ∧ Continuous i ∧ ((p.1 : ℕ) : 𝓞 ℚ) ∉ w.asIdeal ^ 2 ∧ normV w = p.1 ^ 1 ∧ IsLocalArtin h a ∧
      Function.Surjective red ∧ RingHom.ker red = w.asIdeal ∧ ∀ θ : (ZMod p.1)ˣ →* ℂˣ,
      ∃ σ : GlobalTheory.SmGL.IrrRep (GL (Fin 1) (w.adicCompletion ℚ)),
        Inflates (σ.ρ.comp (Matrix.GeneralLinearGroup.map i.toRingHom)) (tauOne θ) := by
  obtain ⟨w, rfl⟩ := (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).surjective p
  have : Fact (Rat.HeightOneSpectrum.primesEquiv w).1.Prime := ⟨(Rat.HeightOneSpectrum.primesEquiv w).2⟩
  obtain ⟨A, hA⟩ := exists_isPlaceOver Ω w
  let e := Rat.HeightOneSpectrum.adicCompletion.padicEquiv w
  obtain ⟨rc, ⟨a, ha, ε, hε, hl⟩, -⟩ := hL.1 ℚ Ω A w hA
  let f := Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)
  have hs := Rat.HeightOneSpectrum.span_natGenerator (R := 𝓞 ℚ) w
  have hmem : ∀ x : 𝓞 ℚ, x ∈ w.asIdeal ↔ ((Rat.HeightOneSpectrum.natGenerator w : ℕ) : ℤ) ∣ f x := fun x => by
    rw [← Ideal.mem_span_singleton, hs, Ideal.apply_mem_of_equiv_iff]
  let red : 𝓞 ℚ →+* ZMod (Rat.HeightOneSpectrum.natGenerator w) := (Int.castRingHom _).comp f.toRingHom
  have hsur : Function.Surjective red := (ZMod.ringHom_surjective _)
  have hker : RingHom.ker red = w.asIdeal := by
    ext x; rw [hmem, RingHom.mem_ker, ← ZMod.intCast_zmod_eq_zero_iff_dvd]; rfl
  refine ⟨w, A, hA, rc, e.symm.toAlgEquiv.toRingEquiv, a, red, ⟨a, ha, ε, hε, hl⟩, e.symm.continuous, ?_, ?_, ha,
    hsur, hker, fun θ => ?_⟩
  · intro hc
    have h1 := Ideal.mem_map_of_mem f hc
    rw [Ideal.map_pow, ← hs, Ideal.span_singleton_pow, Ideal.mem_span_singleton, map_natCast] at h1
    have hp := Rat.HeightOneSpectrum.prime_natGenerator w
    change ((Rat.HeightOneSpectrum.natGenerator w : ℕ) : ℤ) ^ 2 ∣ ((Rat.HeightOneSpectrum.natGenerator w : ℕ) : ℤ) at h1
    have h2 : (Rat.HeightOneSpectrum.natGenerator w) ^ 2 ∣ Rat.HeightOneSpectrum.natGenerator w := by exact_mod_cast h1
    have := Nat.le_of_dvd hp.pos h2
    nlinarith [hp.two_le]
  · have := Nat.card_congr (RingHom.quotientKerEquivOfSurjective hsur).toEquiv
    rw [hker, Nat.card_zmod] at this
    rw [pow_one]; exact this
  · obtain ⟨χ, hχ, hθ⟩ := exists_char e.symm.toAlgEquiv.toRingEquiv e.continuous θ
    exact ⟨_, inflates_one _ θ χ hχ hθ⟩
end GlobalTheory.Published.DepthZeroTypeModel
