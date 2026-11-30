-- Prove2me | solution 1 for GlobalTheory.TamOne.exists_orthonormal_frame_latLoc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:21:23.258117+00:00
-- url     : https://prove2.me/submissions/21c65a18-637f-4047-a799-b5e61e8076e9

import Definitions.hex_5b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntLocConjIntLocConj
import Definitions.hex_38.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalUnitaryConjugateTranspose
import Theorems.hex_54.hex_59.Thm_GlobalTheory_TamOne_coe_intLoc_eq_locOrder
import Theorems.hex_3b.hex_60.Thm_GlobalTheory_TamOne_coe_latLoc_eq_locLattice
import Theorems.hex_ef.hex_95.Thm_GlobalTheory_SelfDualGenus_exists_orthonormal_frame


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open scoped TensorProduct
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdelicU GlobalTheory.TamOne
open GlobalTheory.TamOne
namespace GlobalTheory.TamOne
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (G : Matrix (Fin r) (Fin r) E) (Λ : Submodule (𝓞 E) (Fin r → E)), Unr E → SelfDualLat G Λ → ∀ v : HeightOneSpectrum (𝓞 (maximalRealSubfield E)), ∃ h : GL (Fin r) (Fv (maximalRealSubfield E) v ⊗[maximalRealSubfield E] E), Formalism.UG.cT (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.sigR (Fv (maximalRealSubfield E) v) (cj E)) (h : Matrix (Fin r) (Fin r) (Fv (maximalRealSubfield E) v ⊗[maximalRealSubfield E] E)) * JR (F := maximalRealSubfield E) (Fv (maximalRealSubfield E) v) Gᵀ * (h : Matrix (Fin r) (Fin r) (Fv (maximalRealSubfield E) v ⊗[maximalRealSubfield E] E)) = 1 ∧ ∀ z : Fin r → Fv (maximalRealSubfield E) v ⊗[maximalRealSubfield E] E, z ∈ latLoc (maximalRealSubfield E) Λ v ↔ ∀ i, (((h⁻¹ : GL (Fin r) (Fv (maximalRealSubfield E) v ⊗[maximalRealSubfield E] E)) : Matrix (Fin r) (Fin r) (Fv (maximalRealSubfield E) v ⊗[maximalRealSubfield E] E)) *ᵥ z) i ∈ intLoc (maximalRealSubfield E) E v := by
  intro E _ _ _ r G Λ hU hSD v
  haveI : Algebra.Unramified (𝓞 (maximalRealSubfield E)) (𝓞 E) := hU
  obtain ⟨hG, hd, hfg, hspan, hsd⟩ := hSD
  obtain ⟨h, h1, h2⟩ := GlobalTheory.SelfDualGenus.exists_orthonormal_frame hG hd ⟨hfg, hspan⟩
    (fun x => (hsd x).symm) v
  refine ⟨h, ?_, fun z => ?_⟩
  · have e := congrArg Matrix.transpose h1
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one,
      ← Matrix.mul_assoc, ← Matrix.transpose_map] at e
    exact e
  · have hz := h2 z
    rw [← SetLike.mem_coe, coe_latLoc_eq_locLattice]
    refine hz.trans (forall_congr' fun i => ?_)
    rw [← SetLike.mem_coe (x := (_ : GlobalTheory.SelfDualGenus.LocAlg v)) (p := GlobalTheory.SelfDualGenus.locOrder v),
      ← coe_intLoc_eq_locOrder, SetLike.mem_coe]
end GlobalTheory.TamOne
