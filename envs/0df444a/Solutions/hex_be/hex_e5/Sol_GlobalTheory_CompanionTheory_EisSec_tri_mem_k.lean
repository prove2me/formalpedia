-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.EisSec.tri_mem_k
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T22:49:20.297363+00:00
-- url     : https://prove2.me/submissions/33471aa2-012b-4c16-8275-b8688d5385a3

import Definitions.hex_f5.hex_78.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SiegelOneDescent_Descend2
import Definitions.hex_57.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TriangularLowerRightDiag
import Theorems.hex_9d.hex_b7.Thm_GlobalTheory_CompanionTheory_EisSec_tri_map
import Theorems.hex_fd.hex_29.Thm_GlobalTheory_CompanionTheory_EisSec_tri_unitary
import Theorems.hex_1c.hex_fa.Thm_GlobalTheory_CompanionTheory_EisSec_tri_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField
open scoped NumberField.AdeleRing
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisSec
open PositivityTheory.RgEis PositivityTheory.RgEis.So GroundTheory.Global
variable {F E R : Type} [Field F] [NumberField F] [Field E] [Algebra F E] [CommRing R]
  {ι : Type} [Fintype ι] [DecidableEq ι] {A : Ad E R} {ε : ℤˣ}
variable [TopologicalSpace R] {ν : 𝔸[F] →+* R} {r : R → 𝔸[F]} {δ : Eˣ} {α : IdeleGroup F} {ω : HeckeCharacter F}
namespace GlobalTheory.CompanionTheory.EisSec
theorem _root_.solution {i : ι} (hi : ∀ x, x = i) (κ : GL (ι ⊕ ι) 𝔸[F]) (a b a' b' : 𝔸[F])
    (hv : (κ : Matrix (ι ⊕ ι) (ι ⊕ ι) 𝔸[F]) = tri a b)
    (hv' : ((κ⁻¹ : GL (ι ⊕ ι) 𝔸[F]) : Matrix (ι ⊕ ι) (ι ⊕ ι) 𝔸[F]) = tri a' b')
    (ha : a ∈ intAd F) (hb : b ∈ intAd F) (ha' : a' ∈ intAd F) (hb' : b' ∈ intAd F)
    (hu : ∀ v, star ((adStd F).φ v a) * (adStd F).φ v a = 1 ∧ (adStd F).φ v b = 0) :
    κ ∈ (adStd F).kGL (ι ⊕ ι) := by
  refine ⟨fun x y => ⟨?_, ?_⟩, fun v => ?_⟩
  · rw [hv]; exact tri_mem _ ha hb x y
  · rw [hv']; exact tri_mem _ ha' hb' x y
  · rw [hv, tri_map hi, (hu v).2]
    exact tri_unitary hi _ (hu v).1
end GlobalTheory.CompanionTheory.EisSec
