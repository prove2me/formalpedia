-- Prove2me | solution 1 for UpperTheory.V.LDataCardLeFinrank.shaInfl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:31:48.611808+00:00
-- url     : https://prove2.me/submissions/96b94ead-f8ee-467b-9312-b0781c376eb9

import Mathlib
import Definitions.hex_2a.hex_3d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_GaloisCohomologyLength_LevelInertiaLeLevelDec
import Definitions.hex_12.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthCyclotomicBlockCocyclesLeSha
import Definitions.hex_4d.hex_20.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_GaloisCohomologyLength_InfUnram
import Definitions.hex_d3.hex_ac.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_GaloisCohomologyLength_ShaInfl
import Theorems.hex_fb.hex_dd.Thm_GlobalTheory_Cut_ShaBound_coc_conj
import Theorems.hex_10.hex_6d.Thm_GlobalTheory_Cut_ShaBound_conj_mem_Dec
import Theorems.hex_d0.hex_1b.Thm_ReciprocityTheory_Gal_continuous_toGS
import Theorems.hex_08.hex_f8.Thm_ReciprocityTheory_Gal_exists_smul_eq_of_isPlaceOver
import Theorems.hex_e2.hex_ee.Thm_UpperTheory_V_LDataCardLeFinrank_infUnram
import Theorems.hex_2e.hex_65.Thm_UpperTheory_V_LDataCardLeFinrank_mem_ShaAbs
import Theorems.hex_d0.hex_30.Thm_UpperTheory_V_LDataCardLeFinrank_mk_mem_ShaAbs


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.Gal Formalism.ConjugateSelfDual Formalism.GaloisCohomology UpperTheory.V.LDataCardLeFinrank
open scoped Pointwise
namespace UpperTheory.V.LDataCardLeFinrank
theorem _root_.solution :
    ∀ (F Ω : Type) [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] (S : Finset (HeightOneSpectrum (𝓞 F))) (A : S → ValuationSubring Ω), (∀ v, IsPlaceOver (A v) v.1) → ∀ (R : Type) [CommRing R] (M : Type) [AddCommGroup M] [Module R M] [TopologicalSpace M] [IsTopologicalAddGroup M] [ContinuousConstSMul R M] [T2Space M] (ρ : Representation R (GS Ω (S : Set (HeightOneSpectrum (𝓞 F)))) M), ContAction ρ →
      (Sha1 ρ (locFam S A) (continuous_locFam S A)).map (resH1 ρ (toGS Ω _) (continuous_toGS Ω _)) = ShaAbs (ρ.comp (toGS Ω _)) (S : Set (HeightOneSpectrum (𝓞 F))) := by
  intro F Ω _ _ _ _ _ S A hA R _ M _ _ _ _ _ _ ρ hρ
  have hI := (infUnram F Ω (S : Set (HeightOneSpectrum (𝓞 F))) R M ρ hρ).2
  have key : ∀ z : Z1 ρ, (Submodule.Quotient.mk z : H1 ρ) ∈ Sha1 ρ (locFam S A) (continuous_locFam S A) ↔
      ∀ v : S, ∃ m, ∀ g ∈ Dec (F := F) (A v), z.1 (toGS Ω _ g) = ρ (toGS Ω _ g) m - m := by
    intro z
    refine (Submodule.mem_iInf _).trans (forall_congr' fun v => ?_)
    exact ((Submodule.Quotient.mk_eq_zero _).trans (mem_coboundaries1 _ _)).trans
      (exists_congr fun _ => ⟨fun h g hg => h ⟨g, hg⟩, fun h (g : Dec (F := F) (A v)) => h g.1 g.2⟩)
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine (mem_ShaAbs _ _ _).2 ⟨?_, (hI _).1 ⟨y, rfl⟩⟩
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    intro v hv A' hA'
    obtain ⟨m, hm⟩ := (key z).1 hy ⟨v, hv⟩
    obtain ⟨g, hg⟩ := exists_smul_eq_of_isPlaceOver (F := F) (hA ⟨v, hv⟩) hA'
    refine (Submodule.Quotient.mk_eq_zero _).2 ((mem_coboundaries1 _ _).2 ?_)
    let w := restrictCocycles1 ρ (toGS Ω _) (continuous_toGS Ω _) z
    refine ⟨ρ (toGS Ω _ g) m - w.1 g, fun σ => ?_⟩
    have h1 : (σ : G F Ω) ∈ Dec (F := F) (g • A ⟨v, hv⟩) := by rw [hg]; exact σ.2
    have h2 := GlobalTheory.Cut.ShaBound.coc_conj _ _ w.2.2 g _ m (hm _ (GlobalTheory.Cut.ShaBound.conj_mem_Dec h1))
    have h3 : g * (g⁻¹ * σ * g) * g⁻¹ = σ := by group
    rw [h3] at h2
    exact h2
  · intro hx
    obtain ⟨h1, h2⟩ := (mem_ShaAbs _ _ _).1 hx
    obtain ⟨y, rfl⟩ := (hI x).2 h2
    refine ⟨y, ?_, rfl⟩
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    exact (key z).2 fun v => ((mk_mem_ShaAbs _ _ (restrictCocycles1 ρ (toGS Ω _) (continuous_toGS Ω _) z)).1 hx).1 v.1 v.2 _ (hA v)
end UpperTheory.V.LDataCardLeFinrank
