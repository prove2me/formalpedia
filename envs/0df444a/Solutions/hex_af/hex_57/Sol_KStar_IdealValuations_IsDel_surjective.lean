-- Prove2me | solution 1 for KStar.IdealValuations.IsDel.surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T17:30:31.431604+00:00
-- url     : https://prove2.me/submissions/8c79937d-303b-4edb-b548-189b3ae60875

import Definitions.hex_50.hex_81.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_IdealValuations_ExistsUnitOfIsDecomp
import Definitions.hex_bb.hex_ed.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_IdealValuations_DelRay
import Theorems.hex_8e.hex_73.Thm_KStar_IdealValuations_IsDel_apply_of_congr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.IsCMField NumberField.Units IsDedekindDomain
open scoped nonZeroDivisors
open KStar KStar.IdealValuations
variable {K : Type*} [Field K] [NumberField K] [IsCMField K]
namespace KStar.IdealValuations
namespace IsDel
theorem _root_.solution {l M : ℕ} (hl : l.Prime) {ι : Type*} [Fintype ι]
    {B : MinusBasis K l ι} {v : HeightOneSpectrum (𝓞 K)} (hv : conjPrime v ≠ v)
    {om : (𝓞 K ⧸ v.asIdeal)ˣ →* Multiplicative (ZMod (l ^ M))} (hom : Function.Surjective om)
    {del : primeTo v →* Multiplicative (ZMod (l ^ M))} (hdel : IsDel B v om del) :
    Function.Surjective del := by
  intro t
  obtain ⟨r, rfl⟩ := hom t
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (r : 𝓞 K ⧸ v.asIdeal)
  have hco : v.asIdeal ⊔ (conjPrime v).asIdeal = ⊤ :=
    Ideal.IsMaximal.coprime_of_ne v.isMaximal (conjPrime v).isMaximal
      (fun h => hv (HeightOneSpectrum.ext h.symm))
  have h1 : (1 : 𝓞 K) ∈ v.asIdeal ⊔ (conjPrime v).asIdeal := by rw [hco]; trivial
  obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp h1
  have hr : Ideal.Quotient.mk v.asIdeal (x + s * y) = r := by
    rw [← hs]
    refine Ideal.Quotient.eq.mpr ?_
    have e : x + s * y - s = (1 - s) * x := by linear_combination s * hxy
    rw [e]
    exact v.asIdeal.mul_mem_left _ hx
  have ha1 : x + s * y - 1 ∈ (conjPrime v).asIdeal := by
    have e : x + s * y - 1 = (s - 1) * y := by linear_combination hxy
    rw [e]
    exact (conjPrime v).asIdeal.mul_mem_left _ hy
  have ha0 : ((x + s * y : 𝓞 K) : K) ≠ 0 := by
    intro h
    rw [RingOfIntegers.coe_eq_zero_iff.mp h, map_zero] at hr
    exact r.ne_zero hr.symm
  obtain ⟨h, hh⟩ := hdel.apply_of_congr hl (x + s * y) (Units.mk0 _ ha0) rfl r hr ha1
  exact ⟨_, hh⟩
end IsDel
end KStar.IdealValuations
