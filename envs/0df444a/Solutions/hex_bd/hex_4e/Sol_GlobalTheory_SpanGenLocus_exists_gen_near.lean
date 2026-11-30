-- Prove2me | solution 1 for GlobalTheory.SpanGenLocus.exists_gen_near
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:26:18.423136+00:00
-- url     : https://prove2.me/submissions/54508257-bdce-47f8-98b0-e2ce873cd05a

import Mathlib
import Definitions.hex_ab.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SupportOfQuotientFlatModule
import Theorems.hex_29.hex_f8.Thm_GlobalTheory_SpanGenLocus_notMem_support_quotient_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open PrimeSpectrum
open GlobalTheory.SpanGenLocus
namespace GlobalTheory.SpanGenLocus
theorem _root_.solution {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.Flat R M] (p : PrimeSpectrum R) {r : ℕ}
    (hr : Module.rankAtStalk M p = r) :
    ∃ m : Fin r → M, ∃ f ∉ p.asIdeal, ∀ x : M, f • x ∈ Submodule.span R (Set.range m) := by
  let Rp := Localization.AtPrime p.asIdeal
  let Mp := LocalizedModule p.asIdeal.primeCompl M
  haveI : Module.Free Rp Mp := Module.mem_freeLocus.1 (by rw [Module.freeLocus_eq_univ]; trivial)
  have hrk : Module.finrank Rp Mp = r := hr
  let b := Module.finBasisOfFinrankEq Rp Mp hrk
  have hmk : ∀ y : Mp, ∃ (x : M) (u : p.asIdeal.primeCompl), LocalizedModule.mk x u = y :=
    fun y => LocalizedModule.induction_on (fun x u => ⟨x, u, rfl⟩) y
  choose m u hmu using fun i => hmk (b i)
  let N := Submodule.span R (Set.range m)
  have htop : Submodule.span Rp (Set.range fun i => (LocalizedModule.mk (m i) 1 : Mp)) = ⊤ := by
    rw [eq_top_iff, ← b.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have : b i = (Localization.mk (1 : R) (u i) : Rp) • LocalizedModule.mk (m i) 1 := by
      rw [LocalizedModule.mk_smul_mk, one_smul, mul_one, hmu]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hgen : ∀ x : M, ∃ t ∉ p.asIdeal, t • x ∈ N := by
    intro x
    have hx : (LocalizedModule.mk x 1 : Mp) ∈
        N.localized' Rp p.asIdeal.primeCompl (LocalizedModule.mkLinearMap p.asIdeal.primeCompl M) := by
      rw [Submodule.localized'_span, ← Set.range_comp]
      rw [show ((LocalizedModule.mkLinearMap p.asIdeal.primeCompl M) ∘ m) =
        fun i => (LocalizedModule.mk (m i) 1 : Mp) from rfl, htop]
      trivial
    obtain ⟨y, hy, s, hs⟩ := (Submodule.mem_localized' _ _ _ _ _).1 hx
    have h2 : IsLocalizedModule.mk' (LocalizedModule.mkLinearMap p.asIdeal.primeCompl M) y s =
        IsLocalizedModule.mk' (LocalizedModule.mkLinearMap p.asIdeal.primeCompl M) x (1 : p.asIdeal.primeCompl) := by
      rw [IsLocalizedModule.mk'_one, LocalizedModule.mkLinearMap_apply]; exact hs
    rw [IsLocalizedModule.mk'_eq_mk'_iff] at h2
    obtain ⟨c, hc⟩ := h2
    refine ⟨(c : R) * s, p.asIdeal.primeCompl.mul_mem c.2 s.2, ?_⟩
    have e : ((c : R) * s) • x = (c : R) • y := by
      simpa [Submonoid.smul_def, mul_smul] using hc
    rw [e]; exact N.smul_mem _ hy
  have hq : p ∉ Module.support R (M ⧸ N) := (notMem_support_quotient_iff p N).2 hgen
  rw [Module.mem_support_iff_of_finite, SetLike.not_le_iff_exists] at hq
  obtain ⟨f, hf, hfp⟩ := hq
  refine ⟨m, f, hfp, fun x => ?_⟩
  have := Module.mem_annihilator.1 hf (Submodule.Quotient.mk x)
  rwa [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at this
end GlobalTheory.SpanGenLocus
