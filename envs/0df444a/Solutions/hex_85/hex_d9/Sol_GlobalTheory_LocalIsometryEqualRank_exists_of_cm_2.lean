-- Prove2me | solution 2 for GlobalTheory.LocalIsometryEqualRank.exists_of_cm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T18:47:55.438549+00:00
-- url     : https://prove2.me/submissions/9966caeb-42be-4ac5-a0e6-3a99d77b9eb9

import Mathlib
import Definitions.hex_b8.hex_15.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIdemOfAlgebraMap
import Definitions.hex_08.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdelicUnitarySupportedAtFinitePlaceEqLocalUnitar
import Definitions.hex_bb.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalMatrixDoubleCosetOfElementaryDivisors
import Definitions.hex_6a.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalIsometry
import Theorems.hex_0b.hex_fe.Thm_GlobalTheory_LocalIsometryEqualRank_exists_of_frames
import Theorems.hex_a6.hex_b0.Thm_GlobalTheory_PlaceComp_exists_orthonormal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField GlobalTheory.PlaceComp
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LocalIsometryEqualRank
attribute [local instance] IsCMField.starRing
namespace GlobalTheory.LocalIsometryEqualRank
theorem _root_.solution {E : Type} [Field E] [NumberField E] [IsCMField E] (hc : CMData (maximalRealSubfield E) E)
    (V V' : HSpace E) (hr : V'.rank = V.rank) (v : HeightOneSpectrum (𝓞 (maximalRealSubfield E))) :
    ∃ (φ : Matrix (Fin V'.rank) (Fin V.rank) (Fv (maximalRealSubfield E) v ⊗[maximalRealSubfield E] E))
      (ψ : Matrix (Fin V.rank) (Fin V'.rank) (Fv (maximalRealSubfield E) v ⊗[maximalRealSubfield E] E)),
      φ * ψ = 1 ∧ ψ * φ = 1 ∧
      (Formalism.UG.cT (sigR (Fv (maximalRealSubfield E) v) hc.sig) φ * JR (Fv (maximalRealSubfield E) v) V'.gram :
        Matrix (Fin V.rank) (Fin V'.rank) (Fv (maximalRealSubfield E) v ⊗[maximalRealSubfield E] E)) * φ =
        JR (Fv (maximalRealSubfield E) v) V.gram ∧
      ∀ x, x ∈ GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups.latLoc (F := maximalRealSubfield E) V v ↔
        φ.mulVec x ∈ GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups.latLoc (F := maximalRealSubfield E) V' v := by
  obtain ⟨h, h1, h2⟩ := exists_orthonormal hc V v
  obtain ⟨h', h1', h2'⟩ := exists_orthonormal hc V' v
  obtain ⟨φ, ψ, a, b, c, d⟩ := exists_of_frames (sigR (Fv (maximalRealSubfield E) v) hc.sig) hr
    (JR (Fv (maximalRealSubfield E) v) V.gram) (JR (Fv (maximalRealSubfield E) v) V'.gram) h h' h2 h2' (ordAt E v)
  exact ⟨φ, ψ, a, b, c, fun x => (h1 x).trans ((d x).trans (h1' _).symm)⟩
end GlobalTheory.LocalIsometryEqualRank
