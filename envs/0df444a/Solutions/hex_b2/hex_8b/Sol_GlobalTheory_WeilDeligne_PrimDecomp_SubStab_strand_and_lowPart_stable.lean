-- Prove2me | solution 1 for GlobalTheory.WeilDeligne.PrimDecomp.SubStab.strand_and_lowPart_stable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T06:37:04.947126+00:00
-- url     : https://prove2.me/submissions/9c48787b-bf21-4180-823d-a4e2a6fbb92e

import Mathlib
import Definitions.hex_62.hex_17.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RestrictHomApply
import Definitions.hex_36.hex_f0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__LocalLanglandsGL_80fadadd04823059
import Definitions.hex_c7.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeightFiltrationStrandDecomposition
import Theorems.hex_fc.hex_ed.Thm_GlobalTheory_WeilDeligne_PrimDecomp_SubStab_rho_pow_N_apply
import Theorems.hex_40.hex_15.Thm_GlobalTheory_WeilDeligne_PrimDecomp_SubStab_rho_mem_ker_pow
import Theorems.hex_be.hex_ad.Thm_GlobalTheory_WeilDeligne_PrimDecomp_SubStab_pow_N_mem_wtSpace

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.WeilDeligne GlobalTheory.WeilDeligne.PrimDecomp GlobalTheory.LocLanglands
open GlobalTheory GlobalTheory.WeilDeligne GlobalTheory.WeilDeligne.PrimDecomp GlobalTheory.WeilDeligne.PrimDecomp.SubStab
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
namespace GlobalTheory.WeilDeligne.PrimDecomp.SubStab
theorem _root_.solution : ∀ (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (A : ValuationSubring Ω) (w : HeightOneSpectrum (𝓞 E)) (h : IsPlaceOver A w) (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (a : WDRep h V) (m : ℕ), (∀ (k : ℤ) (σ : Weil h), ∀ v ∈ wtSpace a k, a.ρ σ v ∈ wtSpace a k) → (∀ (k : ℤ), ∀ v ∈ wtSpace a k, a.N v ∈ wtSpace a (k + 2)) → (∀ k : ℤ, (m : ℤ) < k → wtSpace a k = ⊥) → IsSubWD a (strand a.N (wtSpace a (-(m : ℤ))) m) ∧ IsSubWD a (lowPart (wtSpace a) a.N m) := by
  intro E Ω _ _ _ _ _ A w h V _ _ _ a m hρ hN htop
  refine ⟨⟨fun σ => ?_, ?_⟩, ⟨fun σ => ?_, ?_⟩⟩
  ·
    show strand a.N (wtSpace a (-(m : ℤ))) m ≤ (strand a.N (wtSpace a (-(m : ℤ))) m).comap (a.ρ σ)
    refine iSup_le fun j => ?_
    rintro _ ⟨s, hs, rfl⟩
    rw [Submodule.mem_comap]
    rw [rho_pow_N_apply]
    refine Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem j ⟨a.ρ σ s, hρ _ σ s hs, rfl⟩)
  ·
    show strand a.N (wtSpace a (-(m : ℤ))) m ≤ (strand a.N (wtSpace a (-(m : ℤ))) m).comap a.N
    refine iSup_le fun j => ?_
    rintro _ ⟨s, hs, rfl⟩
    rw [Submodule.mem_comap]
    rw [← Module.End.mul_apply, ← pow_succ']
    by_cases hj : (j : ℕ) < m
    · exact Submodule.mem_iSup_of_mem (⟨(j : ℕ) + 1, by omega⟩ : Fin (m + 1)) ⟨s, hs, rfl⟩
    · have hjm : (j : ℕ) = m := by have := j.isLt; omega
      have hmem := pow_N_mem_wtSpace a hN ((j : ℕ) + 1) _ s hs
      rw [htop _ (by push_cast; omega), Submodule.mem_bot] at hmem
      rw [hmem]
      exact Submodule.zero_mem _
  ·
    show lowPart (wtSpace a) a.N m ≤ (lowPart (wtSpace a) a.N m).comap (a.ρ σ)
    refine iSup_le fun k => ?_
    rintro v ⟨hv1, hv2⟩
    exact Submodule.mem_iSup_of_mem k ⟨hρ k σ v hv1, rho_mem_ker_pow a σ _ v hv2⟩
  ·
    show lowPart (wtSpace a) a.N m ≤ (lowPart (wtSpace a) a.N m).comap a.N
    refine iSup_le fun k => ?_
    rintro v ⟨hv1, hv2⟩
    refine Submodule.mem_iSup_of_mem (k + 2) ⟨hN k v hv1, ?_⟩
    show (a.N ^ (((m : ℤ) - (k + 2) + 1) / 2).toNat) (a.N v) = 0
    have hv2' : (a.N ^ (((m : ℤ) - k + 1) / 2).toNat) v = 0 := hv2
    have hle : (((m : ℤ) - k + 1) / 2).toNat ≤ (((m : ℤ) - (k + 2) + 1) / 2).toNat + 1 := by omega
    rw [← Module.End.mul_apply, ← pow_succ, ← Nat.sub_add_cancel hle, pow_add,
      Module.End.mul_apply, hv2', map_zero]
end GlobalTheory.WeilDeligne.PrimDecomp.SubStab
