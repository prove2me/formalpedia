-- Prove2me | solution 1 for CrystallineSemistableComparison.CyclicComplexMaps.cpost_of_aug
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T21:32:36.925443+00:00
-- url     : https://prove2.me/submissions/832a79e9-bef8-4650-9a2e-07d365ecdf14

import Mathlib
import Definitions.hex_18.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImageCochainExists
import Definitions.hex_62.hex_81.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_BocksteinSheafHomotopy_BocksteinLemmas
import Definitions.hex_7f.hex_85.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_BocksteinSheafHomotopy_ReductionLemmas
import Theorems.hex_94.hex_30.Thm_CrystallineSemistableComparison_PostcompositionHomotopy_post_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex
namespace CrystallineSemistableComparison.CyclicComplexMaps
open GlobalTheory.EtC
variable {Q : ℕ} [NeZero Q]
private theorem resι_eq_singleObjXSelf_inv_comp {R : Type} [CommRing R] (X : Shv R) :
    resι R X = (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 X).inv ≫
      (injectiveResolution X).ι.f 0 ≫
        (HomologicalComplex.extendXIso (injectiveResolution X).cocomplex ComplexShape.embeddingUpNat
          (i := 0) (i' := 0) rfl).inv := by
  delta resι InjectiveResolution.ι' HomologicalComplex.extendSingleIso ComplexShape.Embedding.extendFunctor
  simp [HomologicalComplex.extendMap_f _ _ (show ComplexShape.embeddingUpNat.f 0 = 0 from rfl)]
end CrystallineSemistableComparison.CyclicComplexMaps
end
end

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex
open CrystallineSemistableComparison CrystallineSemistableComparison.CyclicComplexMaps
open GlobalTheory.EtC
variable {Q : ℕ} [NeZero Q]
namespace CrystallineSemistableComparison.CyclicComplexMaps
theorem _root_.solution {R : Type} [CommRing R] (K : Cx R) {F G : Shv R} (φ : F ⟶ G)
    (g : (injectiveResolution F).cochainComplex ⟶ (injectiveResolution G).cochainComplex)
    (hg : resι R F ≫ g.f 0 = φ ≫ resι R G) (n : ℤ) (x : HK R K F n) :
    cpost K (Cocycle.ofHom g) n n (add_zero n) x = HK.post R K φ n x := by
  let g₀ : (injectiveResolution F).cocomplex ⟶ (injectiveResolution G).cocomplex :=
    { f := fun i => (HomologicalComplex.extendXIso (injectiveResolution F).cocomplex ComplexShape.embeddingUpNat
          (i := i) (i' := ((i : ℕ) : ℤ)) rfl).inv ≫ g.f (i : ℤ) ≫ (HomologicalComplex.extendXIso (injectiveResolution G).cocomplex ComplexShape.embeddingUpNat
          (i := i) (i' := ((i : ℕ) : ℤ)) rfl).hom
      comm' := fun i j _ => by
        have hdF : (injectiveResolution F).cochainComplex.d (i : ℤ) (j : ℤ) =
            (HomologicalComplex.extendXIso (injectiveResolution F).cocomplex ComplexShape.embeddingUpNat
          (i := i) (i' := ((i : ℕ) : ℤ)) rfl).hom ≫ (injectiveResolution F).cocomplex.d i j ≫ (HomologicalComplex.extendXIso (injectiveResolution F).cocomplex ComplexShape.embeddingUpNat
          (i := j) (i' := ((j : ℕ) : ℤ)) rfl).inv :=
          HomologicalComplex.extend_d_eq _ _ rfl rfl
        have hdG : (injectiveResolution G).cochainComplex.d (i : ℤ) (j : ℤ) =
            (HomologicalComplex.extendXIso (injectiveResolution G).cocomplex ComplexShape.embeddingUpNat
          (i := i) (i' := ((i : ℕ) : ℤ)) rfl).hom ≫ (injectiveResolution G).cocomplex.d i j ≫ (HomologicalComplex.extendXIso (injectiveResolution G).cocomplex ComplexShape.embeddingUpNat
          (i := j) (i' := ((j : ℕ) : ℤ)) rfl).inv :=
          HomologicalComplex.extend_d_eq _ _ rfl rfl
        have h1 := g.comm (i : ℤ) (j : ℤ)
        rw [hdF, hdG] at h1
        have h2 := congrArg (fun t => (HomologicalComplex.extendXIso (injectiveResolution F).cocomplex ComplexShape.embeddingUpNat
          (i := i) (i' := ((i : ℕ) : ℤ)) rfl).inv ≫ t ≫ (HomologicalComplex.extendXIso (injectiveResolution G).cocomplex ComplexShape.embeddingUpNat
          (i := j) (i' := ((j : ℕ) : ℤ)) rfl).hom) h1
        simp only [Category.assoc, Iso.inv_hom_id, Iso.inv_hom_id_assoc, Category.comp_id] at h2
        simpa only [Category.assoc] using h2 }
  have hext : g = HomologicalComplex.extendMap g₀ ComplexShape.embeddingUpNat := by
    ext j : 1
    by_cases hj : ∃ i : ℕ, (i : ℤ) = j
    · obtain ⟨i, rfl⟩ := hj
      rw [HomologicalComplex.extendMap_f g₀ ComplexShape.embeddingUpNat (i := i) (i' := (i : ℤ)) rfl]
      show _ = (HomologicalComplex.extendXIso (injectiveResolution F).cocomplex ComplexShape.embeddingUpNat
          (i := i) (i' := ((i : ℕ) : ℤ)) rfl).hom ≫ ((HomologicalComplex.extendXIso (injectiveResolution F).cocomplex ComplexShape.embeddingUpNat
          (i := i) (i' := ((i : ℕ) : ℤ)) rfl).inv ≫ g.f (i : ℤ) ≫ (HomologicalComplex.extendXIso (injectiveResolution G).cocomplex ComplexShape.embeddingUpNat
          (i := i) (i' := ((i : ℕ) : ℤ)) rfl).hom) ≫ (HomologicalComplex.extendXIso (injectiveResolution G).cocomplex ComplexShape.embeddingUpNat
          (i := i) (i' := ((i : ℕ) : ℤ)) rfl).inv
      simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
    · exact (HomologicalComplex.isZero_extend_X _ _ _ (fun i hi => hj ⟨i, hi⟩)).eq_of_src _ _
  have hι : (injectiveResolution F).ι ≫ g₀ =
      (CochainComplex.single₀ (Shv R)).map φ ≫ (injectiveResolution G).ι := by
    apply HomologicalComplex.from_single_hom_ext
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, HomologicalComplex.single_map_f_self]
    have hg' := hg
    rw [resι_eq_singleObjXSelf_inv_comp, resι_eq_singleObjXSelf_inv_comp] at hg'
    have h3 := congrArg (fun t => (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 F).hom ≫ t ≫
      (HomologicalComplex.extendXIso (injectiveResolution G).cocomplex ComplexShape.embeddingUpNat
          (i := 0) (i' := 0) rfl).hom) hg'
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id] at h3
    exact h3
  rw [CrystallineSemistableComparison.PostcompositionHomotopy.post_eq K φ g₀ hι n x, ← hext]
  rfl
end CrystallineSemistableComparison.CyclicComplexMaps
