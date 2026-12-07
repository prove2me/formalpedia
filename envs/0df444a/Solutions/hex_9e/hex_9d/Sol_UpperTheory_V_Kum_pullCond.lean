-- Prove2me | solution 1 for UpperTheory.V.Kum.pullCond
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:10:53.726297+00:00
-- url     : https://prove2.me/submissions/e4e52492-166b-4545-bbd8-ba9d1d80c747

import Definitions.hex_c2.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_ClPullApply
import Definitions.hex_d6.hex_64.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_ArtConj
import Definitions.hex_b9.hex_c2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_ArtSurj
import Definitions.hex_dc.hex_a8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_PullCond
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_c9.hex_20.Thm_UpperTheory_V_Kum_artConj
import Theorems.hex_d8.hex_d9.Thm_UpperTheory_V_Kum_artSurj
import Theorems.hex_26.hex_2e.Thm_UpperTheory_V_Kum_clPull_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.LDataCardLeFinrank UpperTheory.V.Base UpperTheory.V.Kum
namespace UpperTheory.V.Kum
theorem _root_.solution :
    ∀ (F Ω : Type) [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] (K : Type) [Field K] [NumberField K] [Algebra F K] [Algebra K Ω] [IsScalarTower F K Ω] [IsAlgClosure K Ω] (U : Subgroup (G F Ω)) (hU : U ≤ galOf F K Ω) (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] (τ : K ≃+* K) (σ : Ω ≃+* Ω) (T : M →ₗ[R] M) (θ : ClassGroup (𝓞 K) → M), galOf F K Ω ≤ U → IsLift τ σ → (θ ∈ clCond K σ T ↔ clPull K hU R M θ ∈ conjCond U σ T) := by
  intro F Ω _ _ _ _ _ K _ _ _ _ _ _ U hU R M _ _ _ τ σ T θ hU' h
  constructor
  · intro hθ u u' huu
    have e : conjGal h (toGal K hU u') = toGal K hU u :=
      AlgEquiv.ext fun x => σ.injective ((apply_conjGal h _ x).trans (huu x))
    rw [clPull_apply, clPull_apply, artConj K Ω τ σ h (toGal K hU u'), e]
    exact hθ τ h _
  · intro hφ τ' h' c
    obtain ⟨g, rfl⟩ := (artSurj K Ω).1 c
    have e : conjGal h' (conjGal h'.symm g) = g := AlgEquiv.ext fun x => by
      show σ.symm (σ (g (σ.symm (σ x)))) = g x
      rw [σ.symm_apply_apply, σ.symm_apply_apply]
    have k := hφ ⟨galEmb F K Ω g, hU' (galEmb_mem F K Ω g)⟩
      ⟨galEmb F K Ω (conjGal h'.symm g), hU' (galEmb_mem F K Ω _)⟩ fun x => by
        show σ (g (σ.symm (σ x))) = σ (g x)
        rw [σ.symm_apply_apply]
    have k' : θ (artCl K Ω (conjGal h'.symm g)) = T (θ (artCl K Ω g)) := k
    rw [artConj K Ω τ' σ h' (conjGal h'.symm g), e] at k'
    exact k'
end UpperTheory.V.Kum
