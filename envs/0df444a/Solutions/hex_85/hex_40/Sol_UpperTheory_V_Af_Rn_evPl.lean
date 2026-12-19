-- Prove2me | solution 1 for UpperTheory.V.Af.Rn.evPl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T19:11:50.714392+00:00
-- url     : https://prove2.me/submissions/db2478b5-db79-43f0-8690-44bb0b298c0e

import Definitions.hex_70.hex_70.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_HermitianTwists_RepNewformOf
import Definitions.hex_4e.hex_54.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_CrystallineBaseChange_CharEq
import Definitions.hex_36.hex_2d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_HermitianTwists_EvPl
import Theorems.hex_b0.hex_2e.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_subset
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_9c.hex_91.Thm_GlobalTheory_HeightCounting_OverSet_subset
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_f8.hex_13.Thm_GlobalTheory_ProjModelDim_IsHolFamily_eventually
import Theorems.hex_d4.hex_54.Thm_GlobalTheory_RelExp_HolAt_eventually
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_6b.hex_88.Thm_ReciprocityTheory_AnForm_R_WData_image
import Theorems.hex_c2.hex_df.Thm_UpperTheory_V_Af_Nf_places


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
attribute [local instance] UpperTheory.V.QbarInst.charZero UpperTheory.V.QbarInst.torsionFree UpperTheory.V.QbarInst.algClosure

open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial UpperTheory.V.Af UpperTheory.V.Af.Nf UpperTheory.V.Sd

noncomputable section

namespace UpperTheory.V.Br.CharacterEquality

private theorem normV_inj : Function.Injective fun w : Pl ℚ => normV w := fun v w h =>
  HeightOneSpectrum.ext (by rw [(places v).2.1, (places w).2.1, show normV v = normV w from h])

private theorem normV_surj {p : ℕ} (hp : p.Prime) : ∃ w : Pl ℚ, normV w = p := by
  have h0 : Prime ((p : ℕ) : 𝓞 ℚ) := by
    have h : Prime ((p : ℕ) : ℤ) := Nat.prime_iff_prime_int.mp hp
    have e : ((p : ℕ) : 𝓞 ℚ) = Rat.ringOfIntegersEquiv.symm ((p : ℕ) : ℤ) := by simp
    rw [e]
    exact (MulEquiv.prime_iff Rat.ringOfIntegersEquiv.symm.toMulEquiv).mpr h
  let w : Pl ℚ := ⟨Ideal.span {((p : ℕ) : 𝓞 ℚ)}, (Ideal.span_singleton_prime h0.ne_zero).mpr h0,
    by rw [Ne, Ideal.span_singleton_eq_bot]; exact h0.ne_zero⟩
  refine ⟨w, (places w).2.2.1.symm.trans ?_⟩
  change Ideal.absNorm (Ideal.span {((p : ℕ) : 𝓞 ℚ)}) = p
  rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank]
  simp

end UpperTheory.V.Br.CharacterEquality
end
end

set_option autoImplicit false
open Formalism.ConjugateSelfDual UpperTheory.V.Af UpperTheory.V.Af.Nf UpperTheory.V.Sd UpperTheory.V.Br.CharacterEquality
namespace UpperTheory.V.Af.Rn
theorem _root_.solution :
    UpperTheory.V.Af.Rn.EvPl := by
  refine ⟨fun P => ⟨fun h => ?_, fun h => ?_⟩, fun M hM => ?_⟩
  · refine Filter.eventually_cofinite.2
      (((Filter.eventually_cofinite.1 h).image fun w => normV w).subset fun p hp => ?_)
    obtain ⟨hp, hne⟩ := Classical.not_imp.1 hp
    obtain ⟨w, rfl⟩ := normV_surj hp
    exact ⟨w, hne, rfl⟩
  · filter_upwards [normV_inj.tendsto_cofinite.eventually h] with w hw
    exact hw (places w).1
  · filter_upwards [normV_inj.tendsto_cofinite.eventually (Set.finite_le_nat M).eventually_cofinite_notMem] with w hw
    exact fun h => hw (Nat.le_of_dvd hM h)
end UpperTheory.V.Af.Rn
