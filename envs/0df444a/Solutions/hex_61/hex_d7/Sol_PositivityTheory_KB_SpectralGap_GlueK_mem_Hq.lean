-- Prove2me | solution 1 for PositivityTheory.KB.SpectralGap.GlueK.mem_Hq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:31:51.379321+00:00
-- url     : https://prove2.me/submissions/2fca3e2e-f9a9-4b89-bf53-32aaa8d0888d

import Definitions.hex_6c.hex_09.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_Arith
import Definitions.hex_62.hex_31.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_PGlueK
import Theorems.hex_8e.hex_45.Thm_PositivityTheory_KB_SpectralGap_GlueK_coe_qel
import Theorems.hex_1a.hex_d5.Thm_PositivityTheory_KB_SpectralGap_GlueK_coe_toK_toGL
import Theorems.hex_bc.hex_a6.Thm_PositivityTheory_KB_SpectralGap_GlueK_mem_Hq_iff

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
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SpectralGap PositivityTheory.KB.SpectralGap.GlueK
variable (L : Type) [Field L] [NumberField L] (N : ℕ)
namespace PositivityTheory.KB.SpectralGap.GlueK
theorem _root_.solution (π : 𝓞 L) (hπ : π ≠ 0) (a : Matrix.SpecialLinearGroup (Fin N) (𝓞 L)) :
    Matrix.SpecialLinearGroup.toGL a ∈ Hq L N π hπ ↔ iO L N a ∈ Kg L N π 1 := by
  rw [mem_Hq_iff]
  show _ ↔ ∃ γ, dg L N π 1 * mt L N (iO L N a) = mo L N γ * dg L N π 1
  constructor
  · rintro ⟨δ, hδ⟩
    have hm := congrArg (fun x : GK L N => (x : Matrix (Fin N) (Fin N) L)) hδ
    simp only [GeneralLinearGroup.coe_mul, coe_qel, coe_toK_toGL] at hm
    have hdet : (δ : Matrix (Fin N) (Fin N) (𝓞 L)).det = 1 := by
      have h1 := congrArg Matrix.det hm
      rw [det_mul, det_mul, Matrix.SpecialLinearGroup.det_coe, mul_one] at h1
      have hd : (dg L N π 1).det ≠ 0 := by
        rw [← coe_qel L N π hπ]
        exact (qel L N π hπ).isUnit.map (detMonoidHom) |>.ne_zero
      have h2 : ((toK L N δ : GK L N) : Matrix (Fin N) (Fin N) L).det = 1 :=
        mul_right_cancel₀ hd (h1.symm.trans (one_mul _).symm)
      have h3 : ((toK L N δ : GK L N) : Matrix (Fin N) (Fin N) L).det =
          algebraMap (𝓞 L) L (δ : Matrix (Fin N) (Fin N) (𝓞 L)).det := by
        rw [RingHom.map_det]
        rfl
      rw [h3] at h2
      exact (FaithfulSMul.algebraMap_injective (𝓞 L) L) (by rw [h2, map_one])
    refine ⟨⟨δ, hdet⟩, ?_⟩
    exact hm
  · rintro ⟨γ, hγ⟩
    refine ⟨Matrix.SpecialLinearGroup.toGL γ, Units.ext ?_⟩
    simp only [GeneralLinearGroup.coe_mul, coe_qel, coe_toK_toGL]
    exact hγ
end PositivityTheory.KB.SpectralGap.GlueK
