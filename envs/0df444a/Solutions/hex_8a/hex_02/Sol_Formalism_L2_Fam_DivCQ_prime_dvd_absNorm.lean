-- Prove2me | solution 1 for Formalism.L2.Fam.DivCQ.prime_dvd_absNorm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T11:49:12.094413+00:00
-- url     : https://prove2.me/submissions/e6a8960e-f4e3-4edc-a1aa-a3b8e91d8657

import Definitions.hex_6b.hex_1b.Def_Formalism_LocalToGlobal_UnitaryNorms_CharDiv
import Definitions.hex_70.hex_16.Def_Formalism_LocalToGlobal_UnitaryNorms_UnrAEPf
import Definitions.hex_29.hex_8e.Def_Formalism_LocalToGlobal_NumberFieldFamilies_RamifiedPrimesTrivialTuple

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.Fam Formalism.L2.Fam.DivCQ
open Formalism.BasicNotions Formalism.L2.Host
variable {D : D7} {C : CharFrame D} {nch : NChoice D}
namespace Formalism.L2.Fam.DivCQ
theorem _root_.solution {p : ℕ} (hp : p.Prime) {P : HeightOneSpectrum (𝓞 D.host.E)} (h : ((p : ℕ) : 𝓞 D.host.E) ∈ P.asIdeal) :
    p ∣ Ideal.absNorm P.asIdeal := by
  by_contra hn
  have hc : IsCoprime (p : ℤ) (Ideal.absNorm P.asIdeal : ℤ) := Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hp).2 hn)
  obtain ⟨a, b, hab⟩ := hc
  have h1 : (1 : 𝓞 D.host.E) ∈ P.asIdeal := by
    have e : ((a : ℤ) : 𝓞 D.host.E) * ((p : ℕ) : 𝓞 D.host.E) +
        ((b : ℤ) : 𝓞 D.host.E) * ((Ideal.absNorm P.asIdeal : ℕ) : 𝓞 D.host.E) = 1 := by
      have := congrArg (Int.cast : ℤ → 𝓞 D.host.E) hab
      push_cast at this
      exact this
    rw [← e]
    exact P.asIdeal.add_mem (P.asIdeal.mul_mem_left _ h) (P.asIdeal.mul_mem_left _ (Ideal.absNorm_mem _))
  exact P.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1)
end Formalism.L2.Fam.DivCQ
