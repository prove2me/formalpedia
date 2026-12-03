-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.DegBound.sz_rows_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T07:56:49.327288+00:00
-- url     : https://prove2.me/submissions/34512666-73bd-4aeb-8649-dbf1326b1d26

import Mathlib
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_d2.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DegreeBoundedOfBasis
import Theorems.hex_38.hex_b9.Thm_GlobalTheory_CompanionTheory_DegBound_sz_nonneg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Topology
open GlobalTheory.CuspRep PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DegBound
namespace GlobalTheory.CompanionTheory.DegBound
theorem _root_.solution {K : Type} [NormedField K] {n k : ℕ} (X : Matrix (Fin n) (Fin n) K) (s : Fin k → Fin n) :
    sz (X.submatrix s id) ≤ sz X :=
  Real.iSup_le (fun p => le_ciSup (f := fun p : Fin n × Fin n => ‖X p.1 p.2‖)
    (Set.finite_range _).bddAbove (s p.1, p.2)) (sz_nonneg X)
end GlobalTheory.CompanionTheory.DegBound
