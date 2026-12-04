-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DegPairingProof.degPairing_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T02:44:50.140494+00:00
-- url     : https://prove2.me/submissions/e4f4d067-589c-4862-b75f-8d577f2b6d9b

import Mathlib
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_58.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DegreePairingIdentity
import Theorems.hex_36.hex_f4.Thm_P2M_GlobalTheory_CompanionTheory_DegPairingProof_clause__cca5b4d7eb1c
import Theorems.hex_ab.hex_50.Thm_P2M_GlobalTheory_CompanionTheory_DegPairingProof_clause__e13eeb0186b3

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DegPairingProof
namespace GlobalTheory.CompanionTheory.DegPairingProof
theorem _root_.solution : WedgeF → WedgeI → MulF → MulI → PairF → PairI → SzFin → FinSupp → LogAbsBasic →
    ConjPlaces → DegBasisG → Radical → DegPairing := by
  intro hWF hWI hMF hMI hPF hPI hSz hFS hL hC hB hR E _ _ _ n
  exact ⟨n * (cK E n + 1), fun x d =>
    ⟨clause₁ hWF hWI hMF hMI hPF hPI hSz hFS hL hC hB hR x d, clause₂ hMF hMI hSz hL hC hB x d⟩⟩
end GlobalTheory.CompanionTheory.DegPairingProof
