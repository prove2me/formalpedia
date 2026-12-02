-- Prove2me | solution 1 for Formalism.L2.Fam.DivCQ.vddOf_unram
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T18:10:24.506293+00:00
-- url     : https://prove2.me/submissions/d97d6242-e288-4c72-b6c9-74dbfb9ad32c

import Definitions.hex_6b.hex_1b.Def_Formalism_LocalToGlobal_UnitaryNorms_CharDiv
import Definitions.hex_70.hex_16.Def_Formalism_LocalToGlobal_UnitaryNorms_UnrAEPf
import Definitions.hex_29.hex_8e.Def_Formalism_LocalToGlobal_NumberFieldFamilies_RamifiedPrimesTrivialTuple
import Theorems.hex_f1.hex_76.Thm_Formalism_L2_Fam_DivCQ_dvd_of_mult_ne
import Theorems.hex_8a.hex_02.Thm_Formalism_L2_Fam_DivCQ_prime_dvd_absNorm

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
theorem _root_.solution (pr : ℕ → D.what₂.Tau → HeightOneSpectrum (𝓞 D.host.E)) (p τ) (hu : DV.UnramE D p) : vddOf pr p τ = 0 := by
  unfold vddOf
  split_ifs with hp
  · by_cases h2 : mult (pr p τ) (Ideal.span {((p : ℕ) : 𝓞 D.host.E)}) = 0
    · rw [h2, Nat.cast_zero, div_zero]
    · by_cases h1 : mult (pr p τ) (differentIdeal ℤ (𝓞 D.host.E)) = 0
      · rw [h1, Nat.cast_zero, zero_div]
      · exfalso
        apply hu
        have hin : ((p : ℕ) : 𝓞 D.host.E) ∈ (pr p τ).asIdeal := Ideal.dvd_span_singleton.1 (dvd_of_mult_ne h2)
        have hd : Ideal.absNorm (pr p τ).asIdeal ∣ Ideal.absNorm (differentIdeal ℤ (𝓞 D.host.E)) :=
          Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd (dvd_of_mult_ne h1))
        rw [NumberField.absNorm_differentIdeal D.host.E (𝓞 D.host.E)] at hd
        exact (prime_dvd_absNorm hp hin).trans hd
  · rfl
end Formalism.L2.Fam.DivCQ
