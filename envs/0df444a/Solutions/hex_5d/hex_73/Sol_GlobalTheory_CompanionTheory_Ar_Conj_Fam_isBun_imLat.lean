-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Conj.Fam.isBun_imLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:10:23.067831+00:00
-- url     : https://prove2.me/submissions/3e9221f7-7210-448c-83f3-dc32ae3e1bbe

import Mathlib
import Definitions.hex_9f.hex_5d.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GermComp1ZeroPointLeft
import Definitions.hex_50.hex_40.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DualLatticeDegreeNeg
import Definitions.hex_bf.hex_78.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FrobeniusLatticeDegreeMulP
import Definitions.hex_4b.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FormalGroupActionRingHomStatement
import Definitions.hex_f3.hex_32.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FormalHermitianActionPairingStatement
import Definitions.hex_84.hex_88.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AlphaBetaAdjointExactStatement
import Definitions.hex_1a.hex_20.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AlphaEquivariantFrobeniusStatement
import Definitions.hex_28.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_BetaEquivariantFrobeniusStatement
import Definitions.hex_9d.hex_99.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FormalDataBaseChangeStatement
import Definitions.hex_d1.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FormalIsomorphismTransportStatement
import Definitions.hex_35.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AlphaBetaIsomorphismTransportStatement
import Definitions.hex_c0.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocalMatrixCoprimeDecompositionStatement
import Definitions.hex_57.hex_02.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FamilyGivesConjugateLieData
import Theorems.hex_f7.hex_80.Thm_GlobalTheory_CompanionTheory_Ar_Conj_Fam_mem_imLat
import Theorems.hex_34.hex_27.Thm_GlobalTheory_CompanionTheory_Ar_Conj_Fam_isBun_frames
import Theorems.hex_b2.hex_32.Thm_GlobalTheory_CompanionTheory_Ar_Conj_Fam_forall_stdBasis
import Theorems.hex_45.hex_0d.Thm_GlobalTheory_FormalCalc_formalExp_zero
import Theorems.hex_5a.hex_9e.Thm_GlobalTheory_FormalCalc_formalLog_one
import Theorems.hex_3e.hex_a0.Thm_GlobalTheory_FormalSeries_jacobian_X
import Theorems.hex_3d.hex_4e.Thm_GlobalTheory_FormalSeries_jacobian_apply
import Theorems.hex_65.hex_7d.Thm_PositivityTheory_HtPt_Cb_scl_apply
import Theorems.hex_fc.hex_3a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_succ_alt
import Theorems.hex_84.hex_ad.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_zero_alt
import Theorems.hex_21.hex_1a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_succ_alt
import Theorems.hex_9a.hex_bf.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_zero_alt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.FormalCalc.formalExp_zero
attribute [local simp] GlobalTheory.FormalCalc.formalLog_one
attribute [local simp] GlobalTheory.FormalSeries.jacobian_X
attribute [local simp] GlobalTheory.FormalSeries.jacobian_apply
attribute [local simp] PositivityTheory.HtPt.Cb.scl_apply
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_zero_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_zero_alt



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Conj.Fam
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Crv.Inhab
variable {K : Type} [Field K] (C : ACurve K) {d : ℕ}
local notation "VV" K:max d:max => ((Fin d → K) × (Fin d → K))
namespace GlobalTheory.CompanionTheory.Ar.Conj.Fam
theorem _root_.solution (T : C.I → VV K d →ₗ[K] VV K d) (hT : ∀ i, Function.Bijective (T i))
    (hfin : {i | imLat C i (T i) ≠ stdH C d i}.Finite) : IsBun C fun i => imLat C i (T i) := by
  refine isBun_frames C (fun i => (stdBasis K d).map (LinearEquiv.ofBijective (T i) (hT i)))
    (stdBasis K d) _ (fun i x => ?_) (hfin.subset fun i hi h => hi ?_)
  · rw [mem_imLat]
    simp only [Module.Basis.map_repr, LinearEquiv.trans_apply]
    rw [forall_stdBasis]
    constructor
    · rintro ⟨w, hw, rfl⟩
      have : (LinearEquiv.ofBijective (T i) (hT i)).symm (T i w) = w :=
        (LinearEquiv.ofBijective (T i) (hT i)).symm_apply_apply w
      rwa [this]
    · intro h
      exact ⟨_, h, (LinearEquiv.ofBijective (T i) (hT i)).apply_symm_apply x⟩
  · intro x
    rw [forall_stdBasis]
    exact iff_of_eq (congrArg (x ∈ ·) h)
end GlobalTheory.CompanionTheory.Ar.Conj.Fam
