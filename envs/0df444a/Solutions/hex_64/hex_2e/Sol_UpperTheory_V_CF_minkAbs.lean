-- Prove2me | solution 1 for UpperTheory.V.CF.minkAbs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:12:29.732329+00:00
-- url     : https://prove2.me/submissions/7e72897f-375a-43a1-baa4-be2131fc5396

import Definitions.hex_fc.hex_b2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_ClassFieldRamification_IsClassFieldHilbert
import Definitions.hex_3e.hex_1a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_ClassFieldRamification_IneAbs
import Definitions.hex_e2.hex_42.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_ClassFieldRamification_MinkGen
import Definitions.hex_91.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_ClassFieldRamification_MinkAbs
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_ac.hex_43.Thm_GroundTheory_ProfCoh_IsUnramifiedOutside_map
import Theorems.hex_a3.hex_17.Thm_ReciprocityTheory_Gal_exists_isPlaceOver
import Theorems.hex_0a.hex_ac.Thm_UpperTheory_V_CF_ineAbs
import Theorems.hex_fa.hex_57.Thm_UpperTheory_V_CF_minkGen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open NumberField IsDedekindDomain IntermediateField Formalism.ConjugateSelfDual ReciprocityTheory.Gal UpperTheory.V.Kum UpperTheory.V.CF
open scoped Pointwise
private theorem minkGen' (K : Type) [Field K] [NumberField K] [inst : Algebra ℚ K] [IsGalois ℚ K] :
    (⨆ w : HeightOneSpectrum (𝓞 K), w.asIdeal.inertia Gal(K/ℚ)) = ⊤ := by
  obtain rfl : inst = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  exact UpperTheory.V.CF.minkGen K
private theorem top_of_gen (K Ω : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
    (hgen : ∀ (L : Type) [Field L] [NumberField L] [Algebra K L] [IsGalois K L],
      (⨆ w : HeightOneSpectrum (𝓞 L), w.asIdeal.inertia Gal(L/K)) = ⊤)
    (V : Subgroup (G K Ω)) (hV : IsOpen (V : Set (G K Ω))) (hI : ∀ A : ValuationSubring Ω, Ine (F := K) A ≤ V) :
    V = ⊤ := by
  obtain ⟨L, hfin, hnorm, hL⟩ := (krullTopology_mem_nhds_one_iff_of_normal K Ω _).1 (hV.mem_nhds V.one_mem)
  haveI : NumberField L := NumberField.of_module_finite K L
  haveI : IsGalois K L := {}
  have hker : (resTo K L Ω).ker ≤ V := by
    have h : (resTo K L Ω).ker = L.fixingSubgroup := IntermediateField.restrictNormalHom_ker L
    rw [h]
    exact hL
  have hmap : V.map (resTo K L Ω) = ⊤ := by
    rw [eq_top_iff, ← hgen L]
    refine iSup_le fun w => ?_
    obtain ⟨A, hA⟩ := exists_isPlaceOver Ω w
    rw [← UpperTheory.V.CF.ineAbs K L Ω A w hA]
    exact Subgroup.map_mono (hI A)
  have h := Subgroup.comap_map_eq_self hker
  rw [hmap, Subgroup.comap_top] at h
  exact h.symm
end

set_option autoImplicit false
open NumberField IsDedekindDomain IntermediateField Formalism.ConjugateSelfDual ReciprocityTheory.Gal UpperTheory.V.Kum UpperTheory.V.CF
open scoped Pointwise
namespace UpperTheory.V.CF
theorem _root_.solution :
    ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (V : Subgroup (G ℚ Ω)), IsOpen (V : Set (G ℚ Ω)) → (∀ A : ValuationSubring Ω, Ine (F := ℚ) A ≤ V) → V = ⊤ := by
  intro Ω _ _ _ V hV hI
  exact top_of_gen ℚ Ω (fun L _ _ _ _ => minkGen' L) V hV hI
end UpperTheory.V.CF
