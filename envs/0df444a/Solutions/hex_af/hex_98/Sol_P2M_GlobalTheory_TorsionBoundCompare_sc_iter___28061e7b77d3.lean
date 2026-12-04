-- Prove2me | solution 1 for P2M_GlobalTheory_TorsionBoundCompare_sc_iter___28061e7b77d3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T09:39:17.021997+00:00
-- url     : https://prove2.me/submissions/64d45864-3717-4ab0-8684-e88bc6a00366

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6d.hex_12.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_SelmerWindowSums
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_8d.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InclWFrobIter
import Theorems.hex_40.hex_ec.Thm_P2M_GlobalTheory_TorsionBoundCompare_sc___7eccc437a196
import Theorems.hex_19.hex_80.Thm_GlobalTheory_TorsionBoundCompare_inclW_frob
import Theorems.hex_71.hex_5a.Thm_P2M_GlobalTheory_TorsionBoundCompare_sc___0897c3d47764
import Theorems.hex_93.hex_66.Thm_GlobalTheory_TorsionBoundCompare_frob_piS

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorsionBoundCompare
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N TensorProduct
open GlobalTheory.IndefiniteRowSideFullHecke.SelmerFiniteUnramified
variable {l : ℕ} [Fact l.Prime]
variable {P : LocPrime l} {AI : LocAinf l P} {K : FinExt l} {s : ℕ} {LL : FinExt l}
  {W : LocWach (P.PD K) ↥LL.1 ↥(OL LL) (P.v LL) (Module.finrank ℚ_[l] ↥(K0 K))}
  (E : EtTie W (RA LL) (RW LL) (inclR LL) (φRW LL) (fun g : ↥(GK K) => AI.gRW LL (g : GQ l))
    ((1 : ↥(OL LL)) ⊗ₜ[ℤ_[l]] piS AI s))
namespace GlobalTheory.TorsionBoundCompare
theorem _root_.solution (j : ℕ) (hj : j ≤ s) :
    sc E ((W.φA ^ j) letπ) = (1 : ↥(OL LL)) ⊗ₜ[ℤ_[l]] inclW l (piS AI (s - j)) := by
  induction j with
  | zero => exact sc_π E
  | succ j ih =>
    rw [pow_succ', AlgHom.mul_apply, sc_φ E Subtype.val_injective, ih (by omega),
      show s - j = (s - (j + 1)) + 1 by omega, ← frob_piS (s - (j + 1)), inclW_frob]
    rfl
end GlobalTheory.TorsionBoundCompare
