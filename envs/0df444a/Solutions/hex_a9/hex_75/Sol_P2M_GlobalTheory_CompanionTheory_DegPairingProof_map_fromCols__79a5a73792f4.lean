-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_DegPairingProof_map_fromCols__79a5a73792f4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T16:53:22.030238+00:00
-- url     : https://prove2.me/submissions/5825362c-5ec8-4420-9e78-211514bae25e

import Mathlib
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_58.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DegreePairingIdentity
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map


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
theorem _root_.solution {R S ι κ₀ κ₁ : Type} (f : R → S) (B : Matrix ι κ₀ R) (A : Matrix ι κ₁ R) :
    (fromCols B A).map f = fromCols (B.map f) (A.map f) := by
  ext i j
  cases j <;> rfl
end GlobalTheory.CompanionTheory.DegPairingProof
