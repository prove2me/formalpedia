-- Prove2me | solution 1 for GlobalTheory.SelLeftExact.mem_selAll_bkCond
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T14:28:34.259771+00:00
-- url     : https://prove2.me/submissions/5885b162-5232-4ba3-8369-ad0ea16845b6

import Mathlib
import Definitions.hex_27.hex_52.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_H1MapSubgroup
import Definitions.hex_27.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNineTermTransgressionZeroApply_433ca0b5d42a991a
import Definitions.hex_21.hex_6c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CohDimTwoLocalOfLocalFiniteness_b2c2e165733ad400
import Definitions.hex_6b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousCycMod_abd9886c27059cc0
import Definitions.hex_79.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SelmerFunctorLeftExactTorsionCoefficients
import Theorems.hex_7a.hex_cd.Thm_ReciprocityTheory_Gal_mem_Sel


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published
open GlobalTheory GlobalTheory.SelLeftExact
namespace GlobalTheory.SelLeftExact
theorem _root_.solution {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω]
    {R : Type} [CommRing R] {M : Type} [AddCommGroup M] [Module R M] [TopologicalSpace M]
    [IsTopologicalAddGroup M] [ContinuousConstSMul R M] (ρ : Representation R (G F Ω) M) (A : Formalism.GaloisCohomology.Places F Ω)
    (l : ℕ) (S : Set (HeightOneSpectrum (𝓞 F))) (L : ∀ v, Submodule R (H1 (ρ.comp (Dec (F := F) (A.1 v)).subtype)))
    (x : H1 ρ) :
    x ∈ Formalism.GaloisCohomology.SelAll ρ A (Formalism.GaloisCohomology.bkCond ρ A l S L) ↔
      (∀ v, v ∈ placesOver F l → resH1 ρ (Dec (F := F) (A.1 v)).subtype continuous_subtype_val x ∈ L v) ∧
      ∀ v, v ∉ placesOver F l → v ∉ S → resH1 ρ (Dec (F := F) (A.1 v)).subtype continuous_subtype_val x ∈
        H1ur (ρ.comp (Dec (F := F) (A.1 v)).subtype) ((Ine (F := F) (A.1 v)).subgroupOf (Dec (F := F) (A.1 v))) := by
  refine (mem_Sel ρ (fun v => (Dec (F := F) (A.1 v)).subtype) (fun _ => continuous_subtype_val)
    (Formalism.GaloisCohomology.bkCond ρ A l S L) x).trans ?_
  unfold Formalism.GaloisCohomology.bkCond
  constructor
  · intro h
    refine ⟨fun v hv => ?_, fun v hv hv' => ?_⟩
    · have := h v
      rwa [if_pos (show ((l : ℕ) : 𝓞 F) ∈ v.asIdeal from hv)] at this
    · have := h v
      rwa [if_neg (show ¬ ((l : ℕ) : 𝓞 F) ∈ v.asIdeal from hv), if_neg hv'] at this
  · rintro ⟨h1, h2⟩ v
    split_ifs with a b
    · exact h1 v a
    · trivial
    · exact h2 v a b
end GlobalTheory.SelLeftExact
