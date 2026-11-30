-- Prove2me | solution 1 for UpperTheory.V.Alg.M.qi_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:55:52.071057+00:00
-- url     : https://prove2.me/submissions/f19d5e89-8c1d-4d12-a3aa-f8f8c195e511

import Definitions.hex_dc.hex_72.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_GradedModulesLength_ToDegInjective
import Definitions.hex_58.hex_49.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_GradedModulesLength_GradedQuotientIsomorphism
import Theorems.hex_b7.hex_3a.Thm_Formalism_MainNotions_V_Pf_V2_Calc_GMod_ker_quotsMk
import Theorems.hex_dc.hex_3b.Thm_Formalism_MainNotions_V_Pf_V2_Calc_GMod_quotsMk_surjective
import Theorems.hex_10.hex_fa.Thm_Formalism_MainNotions_V_Pf_V2_Calc_GMod_quots_gr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open IsLocalRing Filter Formalism.MainNotions.V.Pf.V2.Calc UpperTheory.V.Alg UpperTheory.V.Alg.M
private theorem UpperTheory.V.Alg.M.graded_quotient_isomorphism {k : ℕ} {B R : Type} [CommRing B] [CommRing R] [Algebra B R]
    (F G : GMod B R k) (f : F.M →ₗ[R] G.M) (hf : Function.Surjective f)
    (hg : ∀ m, G.gr m = (F.gr m).map (f.restrictScalars B)) (N : Submodule R F.M)
    (hN : N = LinearMap.ker f) : Nonempty (GIso G (F.quo N)) := by
  subst hN
  refine ⟨⟨(f.quotKerEquivOfSurjective hf).symm, fun m => ?_⟩⟩
  rw [hg m, ← Submodule.map_comp]
  show _ = (F.gr m).map ((LinearMap.ker f).mkQ.restrictScalars B)
  congr 1
  ext x
  exact (f.quotKerEquivOfSurjective hf).symm_apply_eq.2 rfl
end

set_option autoImplicit false
open IsLocalRing Filter Formalism.MainNotions.V.Pf.V2.Calc UpperTheory.V.Alg UpperTheory.V.Alg.M
namespace UpperTheory.V.Alg.M
theorem _root_.solution :
    ∀ (k : ℕ) (B R : Type) [CommRing B] [CommRing R] [Algebra B R] (𝒜 : Deg k → Submodule B R) (J : Ideal R)
      (us : List (Deg k × R)), Nonempty (GIso (((GMod.self 𝒜).quo J).quots us) ((GMod.self 𝒜).quo (J ⊔ secs us))) := by
  intro k B R _ _ _ 𝒜 J us
  let q : (GMod.self 𝒜).M →ₗ[R] ((GMod.self 𝒜).quo J).M := Submodule.mkQ J
  refine UpperTheory.V.Alg.M.graded_quotient_isomorphism (GMod.self 𝒜) _ ((GMod.quotsMk us ((GMod.self 𝒜).quo J)).comp q)
    ((GMod.quotsMk_surjective us _).comp (Submodule.mkQ_surjective J)) (fun m => ?_) _ ?_
  · rw [GMod.quots_gr]
    exact (Submodule.map_comp (q.restrictScalars B)
      ((GMod.quotsMk us ((GMod.self 𝒜).quo J)).restrictScalars B) ((GMod.self 𝒜).gr m)).symm
  · rw [LinearMap.ker_comp, GMod.ker_quotsMk]
    have h2 : (secs us • (⊤ : Submodule R (R ⧸ J))) =
        (secs us • (⊤ : Submodule R R)).map (Submodule.mkQ J) := by
      rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_mkQ]
    have h3 : J ⊔ secs us = (secs us • (⊤ : Submodule R (R ⧸ J))).comap (Submodule.mkQ J) := by
      rw [h2, Submodule.comap_map_mkQ, smul_eq_mul, Ideal.mul_top]
    exact h3
end UpperTheory.V.Alg.M
