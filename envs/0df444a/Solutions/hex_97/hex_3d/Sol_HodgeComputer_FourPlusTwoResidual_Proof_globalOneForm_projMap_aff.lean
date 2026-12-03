-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_projMap_aff
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T18:40:33.161152+00:00
-- url     : https://prove2.me/submissions/3856ecb4-b3e5-41c8-ab4b-9d09992b6627

import Definitions.hex_6f.hex_8b.Def_HodgeComputerFPT_GlobalOneForm_ProjMap

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open FptNormContactMap FptCechOmegaLift

namespace FptGlobalOneForm

section ProjMapAffProof

lemma W32_isAffine {K : Type} [CommRing K]
    {H : MvPolynomial (Fin 4) K} (hH : H.IsHomogeneous 6)
    (h6 : IsUnit (6 : K))
    (hSmooth : ∀ k : Fin 4, ∃ N : ℕ, MvPolynomial.X k ^ N ∈
      Ideal.span (Set.range fun j : Fin 4 => MvPolynomial.pderiv j H))
    (G : GlueTwoAffineData K)
    (z₀ : Fin 5 → G.B₀)
    (hz₀ : z₀ 4 ^ 3 + MvPolynomial.aeval (fun j : Fin 4 => z₀ j.castSucc) H = 0)
    (hz0_0 : z₀ 0 = 1)
    (z₁ : Fin 5 → G.B₁)
    (hz₁ : z₁ 4 ^ 3 + MvPolynomial.aeval (fun j : Fin 4 => z₁ j.castSucc) H = 0)
    (hz1_1 : z₁ 1 = 1)
    (hz01 : ∀ s : Fin 5, G.inc₀ (z₀ s) = (G.inc₀ G.s₀) ^ wt5 s * G.inc₁ (z₁ s))
    (r : Fin 32) :
    IsAffineOpen (W32 hH h6 hSmooth G z₀ hz₀ hz0_0 z₁ hz₁ hz1_1 hz01 r) := by
  let _ : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
  let 𝒜 := CyclicGradRing.grade K H
  let ι := projMapFromGlue hH G z₀ hz₀ hz0_0 z₁ hz₁ hz1_1 hz01
  let α : Fin 16 := (fin32Equiv r).2
  change IsAffineOpen ((if (fin32Equiv r).1 then G.U₁ else G.U₀) ⊓
    (ι ⁻¹ᵁ (cov16 hH h6 hSmooth).open_ α))
  cases (fin32Equiv r).1
  · change IsAffineOpen (G.U₀ ⊓ (ι ⁻¹ᵁ (cov16 hH h6 hSmooth).open_ α))
    have hpre : (G.glueData.ι false) ''ᵁ ((G.glueData.ι false) ⁻¹ᵁ (ι ⁻¹ᵁ (cov16 hH h6 hSmooth).open_ α)) =
        G.U₀ ⊓ (ι ⁻¹ᵁ (cov16 hH h6 hSmooth).open_ α) :=
      Scheme.Hom.image_preimage_eq_opensRange_inf _ _
    rw [← hpre]
    apply ((G.glueData.ι false).isAffineOpen_iff_of_isOpenImmersion).mpr
    have hcomp : (G.glueData.ι false) ⁻¹ᵁ (ι ⁻¹ᵁ (cov16 hH h6 hSmooth).open_ α) =
        (PrimeSpectrum.basicOpen (awayEvalHom hH 0 z₀ hz₀ hz0_0
          (HomogeneousLocalization.Away.isLocalizationElem (Z_hom_mem_one H 0)
            (gk_mem hH (idxI α) (idxK α)))) : (Spec (CommRingCat.of G.B₀)).Opens) := by
      change (G.glueData.ι false ≫ ι) ⁻¹ᵁ Proj.basicOpen 𝒜 (G_hom H (idxI α) * Z_hom H (idxK α).castSucc) = _
      rw [ι_false_comp_projMapFromGlue]
      change (Spec.map (CommRingCat.ofHom (awayEvalHom hH 0 z₀ hz₀ hz0_0))) ⁻¹ᵁ
          (Proj.awayι 𝒜 (Z_hom H (0 : Fin 4).castSucc) (Z_hom_mem_one H 0) Nat.zero_lt_one ⁻¹ᵁ
            Proj.basicOpen 𝒜 (G_hom H (idxI α) * Z_hom H (idxK α).castSucc)) = _
      rw [Proj.awayι_preimage_basicOpen 𝒜 (Z_hom_mem_one H 0) Nat.zero_lt_one
        (gk_mem hH (idxI α) (idxK α)) (gkDeg_pos (idxI α))]
      exact Opens.ext (congrArg SetLike.coe (PrimeSpectrum.comap_basicOpen (awayEvalHom hH 0 z₀ hz₀ hz0_0) _))
    rw [hcomp]
    exact IsAffineOpen.Spec_basicOpen (R := CommRingCat.of G.B₀) _
  · change IsAffineOpen (G.U₁ ⊓ (ι ⁻¹ᵁ (cov16 hH h6 hSmooth).open_ α))
    have hpre : (G.glueData.ι true) ''ᵁ ((G.glueData.ι true) ⁻¹ᵁ (ι ⁻¹ᵁ (cov16 hH h6 hSmooth).open_ α)) =
        G.U₁ ⊓ (ι ⁻¹ᵁ (cov16 hH h6 hSmooth).open_ α) :=
      Scheme.Hom.image_preimage_eq_opensRange_inf _ _
    rw [← hpre]
    apply ((G.glueData.ι true).isAffineOpen_iff_of_isOpenImmersion).mpr
    have hcomp : (G.glueData.ι true) ⁻¹ᵁ (ι ⁻¹ᵁ (cov16 hH h6 hSmooth).open_ α) =
        (PrimeSpectrum.basicOpen (awayEvalHom hH 1 z₁ hz₁ hz1_1
          (HomogeneousLocalization.Away.isLocalizationElem (Z_hom_mem_one H 1)
            (gk_mem hH (idxI α) (idxK α)))) : (Spec (CommRingCat.of G.B₁)).Opens) := by
      change (G.glueData.ι true ≫ ι) ⁻¹ᵁ Proj.basicOpen 𝒜 (G_hom H (idxI α) * Z_hom H (idxK α).castSucc) = _
      rw [ι_true_comp_projMapFromGlue]
      change (Spec.map (CommRingCat.ofHom (awayEvalHom hH 1 z₁ hz₁ hz1_1))) ⁻¹ᵁ
          (Proj.awayι 𝒜 (Z_hom H (1 : Fin 4).castSucc) (Z_hom_mem_one H 1) Nat.zero_lt_one ⁻¹ᵁ
            Proj.basicOpen 𝒜 (G_hom H (idxI α) * Z_hom H (idxK α).castSucc)) = _
      rw [Proj.awayι_preimage_basicOpen 𝒜 (Z_hom_mem_one H 1) Nat.zero_lt_one
        (gk_mem hH (idxI α) (idxK α)) (gkDeg_pos (idxI α))]
      exact Opens.ext (congrArg SetLike.coe (PrimeSpectrum.comap_basicOpen (awayEvalHom hH 1 z₁ hz₁ hz1_1) _))
    rw [hcomp]
    exact IsAffineOpen.Spec_basicOpen (R := CommRingCat.of G.B₁) _

private theorem projMapAffBundle_proof : ProjMapAffBundle where
  W32_isAffine := @W32_isAffine

end ProjMapAffProof

end FptGlobalOneForm

theorem solution : FptGlobalOneForm.ProjMapAffBundle :=
  FptGlobalOneForm.projMapAffBundle_proof
