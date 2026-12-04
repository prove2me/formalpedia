-- Prove2me | solution 1 for GlobalTheory.ToricDistribution.isValChar_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T22:30:38.244432+00:00
-- url     : https://prove2.me/submissions/527171b5-1e7a-45c7-b49a-fc63f0317ab0

import Mathlib
import Definitions.hex_11.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ResFinEqOneOfAway
import Definitions.hex_ee.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PlacesBelowSplitCoprimeConductorOfAdmissible
import Definitions.hex_b2.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedEqOneOfLe
import Definitions.hex_61.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_AddCharTrivialIntegralFiniteAdeleMul
import Definitions.hex_7f.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitaryRationalInfTypeSubgroupAndInfTypeUnique
import Definitions.hex_ea.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsHeckeLOfHasInf
import Theorems.hex_3d.hex_65.Thm_GlobalTheory_ToricDistribution_exists_exponent
import Theorems.hex_37.hex_70.Thm_GlobalTheory_ToricDistribution_unrAt_of_corr
import Theorems.hex_ca.hex_9e.Thm_GlobalTheory_ToricDistribution_trivOnF_of_corr
import Theorems.hex_f5.hex_c8.Thm_Formalism_FrobeniusOrbits_isCMField_hostE
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_d1.hex_56.Thm_Formalism_HC_HostAx_isCMField_hostE
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_3c.hex_27.Thm_GlobalTheory_CMVal_expAt_zero_iff
import Theorems.hex_4b.hex_08.Thm_GlobalTheory_HeckeGal_IsLAdicOf_mul
import Theorems.hex_f4.hex_54.Thm_GlobalTheory_ToricDenom_placesBelow_splitCoprimeConductor_of_admissible
import Theorems.hex_88.hex_7f.Thm_GlobalTheory_ToricDistribution_Corr_pow
import Theorems.hex_43.hex_78.Thm_GlobalTheory_ToricDistribution_inf_of_pow
import Theorems.hex_0f.hex_b2.Thm_GlobalTheory_ToricDistribution_isUnitary_of_pow
import Theorems.hex_42.hex_84.Thm_GlobalTheory_ToricDistribution_levelLe_one_of_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ReciprocityTheory.Gal Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.MainNotions GlobalTheory.CMVal GlobalTheory.HeckeGal GlobalTheory.ToricDenom
open GlobalTheory GlobalTheory.ToricDistribution
variable {D : D7} {N : NData D.R D.host D.what₂} (X : NTw D.R D.host D.what₂ D.LL0 N)
variable {X} {i : X.Tw} {Q : Finset (HeightOneSpectrum (𝓞 D.host.E))}
  {art : Ideles D.host.E →* Gab D.host.E N.Om} {r : X.RCG i Q →* ℂˣ} {ξ : HChar D.host.E}
namespace GlobalTheory.ToricDistribution
theorem _root_.solution (ha : IsGlobalArtin art) (h : Corr art (r.comp (X.art i Q)) ξ) (hQ : BlochKatoReduction.Gen.QOk X i Q)
    {I : Type} [Fintype I] {φ : I → D.host.E →+* ℂ} {s : ℕ} {κ : I → ℕ} {𝔣 : Ideal (OF D.host.E)} {χ : HChar D.host.E}
    (h𝔣 : ∀ P, (below P).asIdeal ∣ 𝔣 → P ∈ X.S0 i) (hχ : IsValChar φ s κ 𝔣 ∅ χ) :
    IsValChar φ s κ 𝔣 (belowSet Q) (χ * ξ) := by
  classical
  have : IsCMField D.host.E := D.host.isCMField_hostE
  obtain ⟨n, hn⟩ := exists_exponent X i Q
  have hp := h.pow (m := X.l i ^ n) fun σ => by rw [MonoidHom.comp_apply, ← map_pow, hn, map_one]
  have hl := pow_ne_zero n (X.lPrime i).out.ne_zero
  obtain ⟨h1, h2⟩ := placesBelow_splitCoprimeConductor_of_admissible hQ h𝔣
  refine ⟨hχ.1.mul (isUnitary_of_pow hl hp), hχ.2.1.mul (trivOnF_of_corr ha h), fun k => ?_, fun v P hP => ⟨fun hv => ?_,
    fun hv m => ?_⟩⟩
  · rw [Formalism.L2.Host.HChar.inf_mul, inf_of_pow hl hp, mul_one]
    exact hχ.2.2.1 k
  · have e := (hχ.2.2.2 v P hP).2 (Finset.notMem_empty v)
    rw [expIn, multiplicity_eq_zero.2 (h1 v hv).2, expAt_zero_iff] at e
    have hPl : ((X.l i : ℕ) : 𝓞 D.host.E) ∉ P.asIdeal := fun hm => h2 v hv (by
      rw [← hP, Ideal.mem_comap, map_natCast]
      exact hm)
    intro x hx hx1
    rw [Formalism.L2.Host.HChar.loc_mul, e x hx, levelLe_one_of_pow (X.lPrime i).out hp hPl x hx hx1, one_mul]
  · have hu : ξ.UnrAt P := unrAt_of_corr ha h fun hm =>
      hv (Finset.mem_image.2 ⟨P, hm, HeightOneSpectrum.ext hP⟩)
    rw [← (hχ.2.2.2 v P hP).2 (Finset.notMem_empty v) m]
    refine forall_congr' fun x => forall_congr' fun hx => ?_
    rw [Formalism.L2.Host.HChar.loc_mul, hu x hx, mul_one]
end GlobalTheory.ToricDistribution
