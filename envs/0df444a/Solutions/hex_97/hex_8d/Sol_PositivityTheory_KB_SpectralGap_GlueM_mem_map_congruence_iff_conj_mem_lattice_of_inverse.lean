-- Prove2me | solution 1 for PositivityTheory.KB.SpectralGap.GlueM.mem_map_congruence_iff_conj_mem_lattice_of_inverse
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:32:47.596607+00:00
-- url     : https://prove2.me/submissions/453a950f-df18-42f7-a9e8-2bb6a4d14afc

import Definitions.hex_6c.hex_09.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_Arith
import Definitions.hex_63.hex_02.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_PGlueM
import Theorems.hex_29.hex_0a.Thm_PositivityTheory_KB_SpectralGap_GlueM_coe_jS
import Theorems.hex_ef.hex_68.Thm_PositivityTheory_KB_SpectralGap_GlueM_coe_latS

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SpectralGap PositivityTheory.KB.SpectralGap.GlueM
variable (L : Type) [Field L] [NumberField L] (N : ℕ)
namespace PositivityTheory.KB.SpectralGap.GlueM
theorem _root_.solution (π : 𝓞 L) (r : ℕ) (Di : Matrix (Fin N) (Fin N) L) (hDiD : Di * dg L N π r = 1)
    (hDDi : dg L N π r * Di = 1) (q : Sp L N) (s : InfinitePlace L → ℂˣ)
    (hq : ∀ w, (q w : Matrix (Fin N) (Fin N) ℂ) = (s w : ℂ) • (dg L N π r).map w.embedding) (y : Sp L N) :
    y ∈ (Kg L N π r).map (jS L N) ↔ q * y * q⁻¹ ∈ latS L N := by
  have key : ∀ l : Sp L N, q * y * q⁻¹ = l ↔ q * y = l * q := fun l => mul_inv_eq_iff_eq_mul
  constructor
  · rintro ⟨g, ⟨γ, hγ⟩, rfl⟩
    refine ⟨γ, ?_⟩
    rw [eq_comm, key]
    funext w
    apply Subtype.ext
    show (q w : Matrix (Fin N) (Fin N) ℂ) * (jS L N g w : Matrix (Fin N) (Fin N) ℂ) =
      ((((MonoidHom.pi fun w : InfinitePlace L => Matrix.SpecialLinearGroup.map (n := Fin N) (embO w)) γ) w :
        Matrix.SpecialLinearGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) * (q w : Matrix (Fin N) (Fin N) ℂ)
    rw [hq, coe_latS, coe_jS, smul_mul_assoc, mul_smul_comm, ← Matrix.map_mul, ← Matrix.map_mul]
    rw [show dg L N π r * (g : Matrix (Fin N) (Fin N) L) = mo L N γ * dg L N π r from hγ]
  · rintro ⟨γ, hγ⟩
    rw [eq_comm, key] at hγ
    have hw : ∀ w : InfinitePlace L, (dg L N π r).map w.embedding * (y w : Matrix (Fin N) (Fin N) ℂ) =
        (mo L N γ).map w.embedding * (dg L N π r).map w.embedding := by
      intro w
      have h1 := congrArg (fun x : Sp L N => ((x w : Matrix.SpecialLinearGroup (Fin N) ℂ) :
        Matrix (Fin N) (Fin N) ℂ)) hγ
      change (q w : Matrix (Fin N) (Fin N) ℂ) * (y w : Matrix (Fin N) (Fin N) ℂ) =
        ((((MonoidHom.pi fun w : InfinitePlace L => Matrix.SpecialLinearGroup.map (n := Fin N) (embO w)) γ) w :
          Matrix.SpecialLinearGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) * (q w : Matrix (Fin N) (Fin N) ℂ) at h1
      rw [hq, coe_latS, smul_mul_assoc, mul_smul_comm] at h1
      exact smul_right_injective _ (s w).ne_zero h1
    have hdet : (Di * mo L N γ * dg L N π r).det = 1 := by
      rw [det_mul, det_mul, show (mo L N γ).det = 1 from (Matrix.SpecialLinearGroup.map (algebraMap (𝓞 L) L) γ).2,
        mul_one, ← det_mul, hDiD, det_one]
    refine ⟨⟨Di * mo L N γ * dg L N π r, hdet⟩, ⟨γ, ?_⟩, ?_⟩
    · show dg L N π r * (Di * mo L N γ * dg L N π r) = mo L N γ * dg L N π r
      rw [← mul_assoc, ← mul_assoc, hDDi, one_mul]
    · funext w
      apply Subtype.ext
      show (Di * mo L N γ * dg L N π r).map w.embedding = (y w : Matrix (Fin N) (Fin N) ℂ)
      have hDw : Di.map w.embedding * (dg L N π r).map w.embedding = 1 := by
        rw [← Matrix.map_mul, hDiD]
        exact map_one w.embedding.mapMatrix
      rw [Matrix.map_mul, Matrix.map_mul, mul_assoc, ← hw, ← mul_assoc, hDw, one_mul]
end PositivityTheory.KB.SpectralGap.GlueM
