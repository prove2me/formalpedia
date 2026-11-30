-- Prove2me | solution 1 for GlobalTheory.HeckeGal.Model.lPow_diag_rat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T01:39:24.414404+00:00
-- url     : https://prove2.me/submissions/f268d29d-e4c7-4dc9-b552-9dd64bc6a2e0

import Mathlib
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_41.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AbsCharNotUnitary
import Definitions.hex_de.hex_03.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__AbsPowOneNotIsAlgRat_164ae9f77981016f
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_46.hex_06.Thm_GlobalTheory_HeckeGal_locPow_of_notMem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host
open GlobalTheory GlobalTheory.HeckeGal GlobalTheory.HeckeGal.Model
variable (E : Type) [Field E] [NumberField E]
namespace GlobalTheory.HeckeGal.Model
theorem _root_.solution {l : ℕ} [hl : Fact l.Prime] (ι : Qbar l ≃+* ℂ) (n : (ℚ →+* ℂ) → ℤ) (k : ℚˣ) :
    lPow ι n (diagUnits ℚ k) = ((k : ℚ) : Qbar l) ^ n (Rat.castHom ℂ) := by
  unfold lPow
  let p : Nat.Primes := ⟨l, hl.out⟩
  let v : HeightOneSpectrum (𝓞 ℚ) := (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p
  rw [finprod_eq_single _ v]
  · have hs : Subsingleton {j : v.adicCompletion ℚ →+* Qbar l // Continuous j} := by
      refine ⟨fun a b => Subtype.ext (DFunLike.coe_injective ?_)⟩
      refine (HeightOneSpectrum.denseRange_algebraMap ℚ v).equalizer a.2 b.2 ?_
      funext x
      exact DFunLike.congr_fun (Subsingleton.elim (a.1.comp (algebraMap ℚ _)) (b.1.comp (algebraMap ℚ _))) x
    let e : ℚ_[l] ≃A[ℚ] v.adicCompletion ℚ := Padic.adicCompletionEquiv (𝓞 ℚ) p
    let j0 : {j : v.adicCompletion ℚ →+* Qbar l // Continuous j} :=
      ⟨(algebraMap ℚ_[l] (Qbar l)).comp e.symm.toAlgEquiv.toRingEquiv.toRingHom,
        (continuous_algebraMap ℚ_[l] (Qbar l)).comp e.symm.continuous⟩
    unfold locPow
    rw [finprod_eq_single _ j0 fun j hj => absurd (Subsingleton.elim j j0) hj,
      Subsingleton.elim ((ι.toRingHom.comp j0.1).comp (algebraMap ℚ (v.adicCompletion ℚ))) (Rat.castHom ℂ)]
    congr 1
    exact eq_ratCast (j0.1.comp (algebraMap ℚ (v.adicCompletion ℚ))) (k : ℚ)
  · intro u hu
    refine locPow_of_notMem ι n (fun hm => hu ?_) _
    have h1 : Rat.HeightOneSpectrum.natGenerator u ∣ l := by
      rw [Rat.HeightOneSpectrum.natGenerator_dvd_iff, ← map_natCast (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ))]
      exact Ideal.mem_map_of_mem _ hm
    have h2 := (Nat.prime_dvd_prime_iff_eq (Rat.HeightOneSpectrum.prime_natGenerator u) hl.out).1 h1
    rw [Equiv.eq_symm_apply]
    exact Subtype.ext h2
end GlobalTheory.HeckeGal.Model
