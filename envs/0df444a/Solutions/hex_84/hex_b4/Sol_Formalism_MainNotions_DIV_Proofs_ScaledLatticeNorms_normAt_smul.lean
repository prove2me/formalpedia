-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Proofs.ScaledLatticeNorms.normAt_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T23:00:05.098009+00:00
-- url     : https://prove2.me/submissions/5dd2f064-d0db-4e00-af6e-3b02d274c0c6

import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_4e.hex_2e.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_ClosedPartStatementHolds
import Definitions.hex_03.hex_d0.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_FamilyStatementOfScaledLemmas
import Theorems.hex_79.hex_12.Thm_Formalism_MainNotions_DIV_Proofs_ScaledLatticeNorms_fcoord_smul
import Theorems.hex_2f.hex_46.Thm_Formalism_MainNotions_DIV_Proofs_ScaledLatticeNorms_cnorm_smul
import Theorems.hex_2d.hex_c4.Thm_Formalism_HN_HeightGram_fcoord_smul
import Theorems.hex_e3.hex_a5.Thm_Formalism_HN_PlaceDecomposition_fcoord_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.PrimeDegreeVariant
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Proofs Formalism.MainNotions.DIV.Proofs.ScaledLatticeNorms
variable {K : Type} [Field K] [NumberField K] [StarRing K]
  {V ι : Type} [AddCommGroup V] [Module K V] [Fintype ι] [DecidableEq ι]
namespace Formalism.MainNotions.DIV.Proofs.ScaledLatticeNorms
theorem _root_.solution (b : Basis ι K V) (X : InfinitePlace K → Matrix ι ι ℂ) (v : InfinitePlace K)
    (k : K) (x : V) :
    Formalism.HermitianLatticesTheory.normAt b X v (k • x) = ‖v.embedding k‖ * Formalism.HermitianLatticesTheory.normAt b X v x := by
  unfold Formalism.HermitianLatticesTheory.normAt
  rw [fcoord_smul, cnorm_smul]
end Formalism.MainNotions.DIV.Proofs.ScaledLatticeNorms
