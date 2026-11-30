-- Prove2me | solution 1 for PositivityTheory.RgGu.NR.DerEq.Q_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:14:17.797944+00:00
-- url     : https://prove2.me/submissions/b2ddd73d-8c3a-4dc5-8373-254bc582cc28

import Definitions.hex_f0.hex_0f.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_Complementary
import Definitions.hex_8e.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedJacquetPhiMinusEquiv
import Definitions.hex_49.hex_91.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicTwistedKernelDerivativeZeroStatement
import Definitions.hex_c6.hex_64.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RestrictionMirabolicTwistedKernelStatement
import Definitions.hex_5f.hex_e0.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_ComapTwKer

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZMir
noncomputable section
open PositivityTheory PositivityTheory.RgGu PositivityTheory.RgGu.NR PositivityTheory.RgGu.NR.DerEq
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.RgGu.NR.DerEq
theorem _root_.solution (ψ : AddChar k Circle) {n : ℕ} : ∀ (j : ℕ) (τ : MRep k (n + j)) (g : GL (Fin n) k) (v : τ.V),
    Q k ψ j τ (τ.ρ (E k j g) v) = derivM k ψ j τ g (Q k ψ j τ v)
  | 0, τ, g, v => rfl
  | j + 1, τ, g, v => solution ψ j (MRep.phiM k ψ τ) g (Submodule.Quotient.mk v)
end PositivityTheory.RgGu.NR.DerEq
