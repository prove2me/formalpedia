-- Prove2me | solution 2 for GlobalTheory.TrEll.exists_hasCls
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:24:41.610547+00:00
-- url     : https://prove2.me/submissions/52595523-6500-411f-b444-d22e068c2e0e

import Mathlib
import Definitions.hex_d2.hex_28.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_EllipticPartTestData
import Definitions.hex_d7.hex_53.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHasCls

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.AdelicU Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.TrEll
variable {F E : Type} [Field F] [Field E] [Algebra F E] {σ : E →ₐ[F] E} {r n : ℕ} (P : PPol σ r)
namespace GlobalTheory.TrEll
theorem _root_.solution {k : Type} [CommRing k] [Algebra F k] {J : Matrix (Fin n) (Fin n) E} {q : Cls P k}
    (h : q ∈ XSet P k J) : ∃ γ, HasCls P k J γ q := by
  obtain ⟨x, φ, hq, hφ⟩ := h
  exact ⟨gam hφ, x, φ, hφ, hq, rfl⟩
end GlobalTheory.TrEll
