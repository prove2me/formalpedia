-- Prove2me | solution 1 for Formalism.L2.Fam.DivCQ.xiRamFin_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T18:06:11.873817+00:00
-- url     : https://prove2.me/submissions/8b6611b2-7ac2-4c01-a351-915ee7adf36c

import Definitions.hex_6b.hex_1b.Def_Formalism_LocalToGlobal_UnitaryNorms_CharDiv
import Definitions.hex_70.hex_16.Def_Formalism_LocalToGlobal_UnitaryNorms_UnrAEPf
import Definitions.hex_29.hex_8e.Def_Formalism_LocalToGlobal_NumberFieldFamilies_RamifiedPrimesTrivialTuple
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
theorem _root_.solution (Tp : TupTied D C nch) (h : XiRamFinE Tp) : XiRamFin Tp := fun μ => by
  constructor
  · refine ((h μ).biUnion fun w _ => (Finset.finite_toSet (Ideal.absNorm w.asIdeal).divisors)).subset ?_
    rintro p ⟨hp, w, hw, hnu⟩
    refine Set.mem_iUnion₂.2 ⟨w, hnu, ?_⟩
    have hn : Ideal.absNorm w.asIdeal ≠ 0 := fun h0 => w.ne_bot (Ideal.absNorm_eq_zero_iff.1 h0)
    exact Finset.mem_coe.2 (Nat.mem_divisors.2 ⟨prime_dvd_absNorm hp hw, hn⟩)
  · refine ((h μ).image fun w => w.under (𝓞 D.host.F)).subset ?_
    rintro v ⟨w, hw, hnu⟩
    have hw' : w ∈ {P : HeightOneSpectrum (𝓞 D.host.E) | P.under (𝓞 D.host.F) = v} :=
      (Set.Finite.mem_toFinset (finite_aboveF _ v)).1 hw
    exact ⟨w, hnu, hw'⟩
end Formalism.L2.Fam.DivCQ
