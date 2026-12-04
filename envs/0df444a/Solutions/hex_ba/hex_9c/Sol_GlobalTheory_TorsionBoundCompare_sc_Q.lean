-- Prove2me | solution 1 for GlobalTheory.TorsionBoundCompare.sc_Q
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:31:44.797528+00:00
-- url     : https://prove2.me/submissions/67304f0b-1673-46a0-a548-ee12fbf64180

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6d.hex_12.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_SelmerWindowSums
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_8d.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InclWFrobIter
import Theorems.hex_bc.hex_be.Thm_GlobalTheory_TorsionBoundCompare_sc_X_Q
import Theorems.hex_19.hex_80.Thm_GlobalTheory_TorsionBoundCompare_inclW_frob
import Theorems.hex_93.hex_66.Thm_GlobalTheory_TorsionBoundCompare_frob_piS
import Theorems.hex_af.hex_98.Thm_P2M_GlobalTheory_TorsionBoundCompare_sc_iter___28061e7b77d3
import Theorems.hex_4c.hex_29.Thm_GlobalTheory_TorsionBoundCompare_isUnit_piS_one
import Theorems.hex_b8.hex_c1.Thm_P2M_Formalism_BasicNotions_LocAinf___eq_8b20937612a8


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
theorem _root_.solution (hs : W.s = s) : sc E W.Q = (1 : ↥(OL LL)) ⊗ₜ[ℤ_[l]] inclW l AI.ξ := by
  have h1 := W.s_pos
  have hX : sc E W.X = (1 : ↥(OL LL)) ⊗ₜ[ℤ_[l]] inclW l (piS AI 1) := by
    rw [LocWach.X, sc_iter_π E _ (by omega), show s - (W.s - 1) = 1 by omega]
  have h2 := sc_X_Q E Subtype.val_injective hX
  have hu : IsUnit ((1 : ↥(OL LL)) ⊗ₜ[ℤ_[l]] inclW l (piS AI 1) : RW LL) :=
    isUnit_piS_one.map (Algebra.TensorProduct.includeRight : WCb l →ₐ[ℤ_[l]] RW LL)
  have h3 : ((1 : ↥(OL LL)) ⊗ₜ[ℤ_[l]] inclW l (piS AI 1) : RW LL) * sc E W.Q =
      (1 : ↥(OL LL)) ⊗ₜ[ℤ_[l]] frobW l (inclW l (piS AI 1)) := h2
  apply hu.mul_left_cancel
  rw [h3, Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← map_mul (inclW l), ← inclW_frob, frob_piS]
  exact congrArg (fun x => ((1 : ↥(OL LL)) ⊗ₜ[ℤ_[l]] inclW l x : RW LL)) AI.μ_eq
end GlobalTheory.TorsionBoundCompare
