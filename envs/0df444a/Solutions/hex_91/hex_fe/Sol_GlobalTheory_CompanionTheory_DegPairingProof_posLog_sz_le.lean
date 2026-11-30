-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DegPairingProof.posLog_sz_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T00:15:09.878129+00:00
-- url     : https://prove2.me/submissions/c209e199-5123-4cf2-97b0-4266c2a2123f

import Mathlib
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_58.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DegreePairingIdentity
import Theorems.hex_42.hex_2b.Thm_GlobalTheory_CompanionTheory_DegPairingProof_sz_sq_le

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
theorem _root_.solution {K : Type} [NormedField K] {n : ℕ} (g : Matrix (Fin n) (Fin n) K) :
    Real.posLog (sz g ^ 2) ≤ Real.posLog (⨆ p : Fin n × Fin n, ‖g p.1 p.2‖ ^ 2) :=
  Real.monotoneOn_posLog (Set.mem_Ici.2 (by positivity))
    (Set.mem_Ici.2 (Real.iSup_nonneg fun _ => by positivity)) (sz_sq_le g)
end GlobalTheory.CompanionTheory.DegPairingProof
