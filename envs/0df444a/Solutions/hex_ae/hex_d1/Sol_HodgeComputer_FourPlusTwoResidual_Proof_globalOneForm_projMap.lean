-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_projMap
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T18:39:02.408406+00:00
-- url     : https://prove2.me/submissions/15820608-1727-4b51-a4af-a82fb0d9bf39

import Definitions.hex_6f.hex_8b.Def_HodgeComputerFPT_GlobalOneForm_ProjMap

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open FptNormContactMap FptCechOmegaLift

namespace FptGlobalOneForm

section ProjMapBlock6Proof

lemma W32_covers {K : Type} [CommRing K]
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
    (hz01 : ∀ s : Fin 5, G.inc₀ (z₀ s) = (G.inc₀ G.s₀) ^ wt5 s * G.inc₁ (z₁ s)) :
    ⨆ r : Fin 32, W32 hH h6 hSmooth G z₀ hz₀ hz0_0 z₁ hz₁ hz1_1 hz01 r = ⊤ := by
  let ι := projMapFromGlue hH G z₀ hz₀ hz0_0 z₁ hz₁ hz1_1 hz01
  ext x
  constructor
  · intro _; trivial
  · intro _
    change x ∈ ⨆ r : Fin 32, W32 hH h6 hSmooth G z₀ hz₀ hz0_0 z₁ hz₁ hz1_1 hz01 r
    rw [Opens.mem_iSup]
    have hcovH : ι.base x ∈ ⨆ α : Fin (cov16 hH h6 hSmooth).m, (cov16 hH h6 hSmooth).open_ α := by
      rw [(cov16 hH h6 hSmooth).covers]; trivial
    obtain ⟨α, hα⟩ := Opens.mem_iSup.mp hcovH
    have hcovG : x ∈ G.U₀ ⊔ G.U₁ := by rw [G.sup_U₀_U₁]; trivial
    rcases hcovG with hx0 | hx1
    · refine ⟨fin32Equiv.symm (false, (α : Fin 16)), ?_⟩
      simp only [W32, Equiv.apply_symm_apply, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hx0, hα⟩
    · refine ⟨fin32Equiv.symm (true, (α : Fin 16)), ?_⟩
      simp only [W32, Equiv.apply_symm_apply, ↓reduceIte]
      exact ⟨hx1, hα⟩

theorem cechDiff_pulledCocycle32 {K : Type} [CommRing K]
    {H P4 : MvPolynomial (Fin 4) K} (hH : H.IsHomogeneous 6) (hP4 : P4.IsHomogeneous 4)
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
    (hz01 : ∀ s : Fin 5, G.inc₀ (z₀ s) = (G.inc₀ G.s₀) ^ wt5 s * G.inc₁ (z₁ s)) :
    HodgeComputer.CechDeRham.cechDiff G.sX (W32 hH h6 hSmooth G z₀ hz₀ hz0_0 z₁ hz₁ hz1_1 hz01) 2 1
      (pulledCocycle32 hH hP4 h6 hSmooth G z₀ hz₀ hz0_0 z₁ hz₁ hz1_1 hz01) = 0 := by
  unfold pulledCocycle32
  have h0 : HodgeComputer.CechDeRham.cechDiff (sTH hH) (fun r => (cov16 hH h6 hSmooth).open_ (fin32Equiv r).2) 2 1
      (fun α => omegaR_cochain hH hP4 h6 hSmooth 2 1 ⟨rfl⟩ (fun m => (fin32Equiv (α m)).2)) = 0 := by
    funext α
    exact congrFun (cechDiff_omegaR_cochain_2_1 hH hP4 h6 hSmooth) (fun m => (fin32Equiv (α m)).2)
  exact (FptCech.cechDiff_cechPullback
    (f := projMapFromGlue hH G z₀ hz₀ hz0_0 z₁ hz₁ hz1_1 hz01)
    (sX' := G.sX) (sX := sTH hH)
    (V := W32 hH h6 hSmooth G z₀ hz₀ hz0_0 z₁ hz₁ hz1_1 hz01)
    (W := fun r => (cov16 hH h6 hSmooth).open_ (fin32Equiv r).2)
    (projMapFromGlue_comp_sTH hH G z₀ hz₀ hz0_0 z₁ hz₁ hz1_1 hz01)
    (W32_le_preimage_cov16 hH h6 hSmooth G z₀ hz₀ hz0_0 z₁ hz₁ hz1_1 hz01)
    2 1 _).trans (by rw [h0, map_zero])

private theorem projMapBundle_proof : ProjMapBundle where
  W32_covers := @W32_covers
  cechDiff_pulledCocycle32 := @cechDiff_pulledCocycle32

end ProjMapBlock6Proof

end FptGlobalOneForm

theorem solution : FptGlobalOneForm.ProjMapBundle :=
  FptGlobalOneForm.projMapBundle_proof
