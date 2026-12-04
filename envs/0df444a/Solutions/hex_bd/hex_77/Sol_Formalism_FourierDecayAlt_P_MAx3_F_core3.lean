-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.F.core3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T14:03:46.832421+00:00
-- url     : https://prove2.me/submissions/e0d6ce19-3bfd-4753-8222-51110049b459

import Mathlib
import Definitions.hex_57.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RhoAntitoneOfInterlacing
import Definitions.hex_8b.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QuasiDeterminantFromEntries
import Definitions.hex_a9.hex_09.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ResidueForm
import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_b1.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleRecOfAdmissibleWord
import Definitions.hex_82.hex_cd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_L0ConstantPartCommute
import Definitions.hex_43.hex_70.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FreeOf2RmatrixTranspose
import Definitions.hex_4d.hex_ec.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EnergyEstimateFromParts
import Definitions.hex_2b.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivedCoefficientIntegrable
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_e0.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelWordsAssemble
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_2e.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleInv
import Definitions.hex_66.hex_df.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleSS
import Definitions.hex_67.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositionInsertionDiagonalCompat
import Definitions.hex_8d.hex_f0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ScalarCommuteTransposedRMatrixEntry
import Definitions.hex_74.hex_c2.Def_Formalism_HermitianCurvature_StatementFr
import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_c8.hex_7c.Def_Formalism_HermitianCurvature_StatementR
import Definitions.hex_1c.hex_6e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_PolyInMul
import Definitions.hex_6c.hex_ca.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsAdmissibleSplittingCharPairMulTwist
import Theorems.hex_11.hex_aa.Thm_Formalism_FourierDecayAlt_P_MAx3_F_plusWord_letters_plus
import Theorems.hex_08.hex_bb.Thm_Formalism_FourierDecayAlt_P_MAx3_F_z_mem
import Theorems.hex_25.hex_be.Thm_Formalism_FourierDecayAlt_P_MAx3_F_zb_mem
import Theorems.hex_ff.hex_af.Thm_Formalism_FourierDecayAlt_P_MAx3_F_ggi_mem
import Theorems.hex_ef.hex_1b.Thm_Formalism_FourierDecayAlt_P_MAx3_F_io_memCA
import Theorems.hex_31.hex_78.Thm_Formalism_FourierDecayAlt_P_MAx3_F_fok_ofWord
import Theorems.hex_cb.hex_cf.Thm_Formalism_FourierDecayAlt_P_MAx3_F_commute_io
import Theorems.hex_2d.hex_b6.Thm_Formalism_FourierDecayAlt_P_MAx3_F_Ar_mem
import Theorems.hex_ad.hex_fe.Thm_Formalism_FourierDecayAlt_P_MAx3_F_Br_mem
import Theorems.hex_bf.hex_f8.Thm_Formalism_FourierDecayAlt_P_MAx3_F_core2
import Theorems.hex_e3.hex_d2.Thm_Formalism_FourierDecayAlt_P_MAx3_F_star_adjoin
import Theorems.hex_0d.hex_6a.Thm_Formalism_FourierDecayAlt_P_MAx3_F_move4
import Theorems.hex_b5.hex_b8.Thm_Formalism_FourierDecayAlt_P_MAx3_F_diagonal_sandwich_entry
import Theorems.hex_92.hex_c3.Thm_Formalism_FourierDecayAlt_P_MAx3_F_Kop_contract
import Theorems.hex_6e.hex_af.Thm_Formalism_FourierDecayAlt_P_Fr6_core2
import Theorems.hex_cc.hex_c9.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_z_mem
import Theorems.hex_35.hex_ec.Thm_Formalism_FourierDecayAlt_P_Mx8_z_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.F
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.MA Formalism.YangianSpanCharacter.T Matrix
noncomputable section
local notation "sn" => Fin.snoc (α := fun _ => Fin 2)
variable {P : M.Par} {l : ℕ} {L : LevelData (A P (DQ P)) P.r}
namespace Formalism.FourierDecayAlt.P.MAx3.F
theorem _root_.solution (hL : IsModelLevel P (DQ P) L)
    (hFC : ∀ (S : Type) [Fintype S] [DecidableEq S] (w : List (Letter ℂ S)), M.CutWord P l w →
      FrameConcl P (DQ P) l L w)
    (Y : ℝ) (w : List ℝ) (hcw : M.CutWord P l (wordP (Y :: w))) :
    Kop L (ofWord L (startM P (DQ P) l) (wordP w)) w.length ((Y : ℝ) : ℂ) =
      (wt L ^ w.length * (ofWord L (startM P (DQ P) l) (wordP w)).c * (ofWord L (startM P (DQ P) l) (wordP w)).F) *
        CwR L l Y w * (ofWord L (startM P (DQ P) l) (wordP w)).Fi := by
  set f := ofWord L (startM P (DQ P) l) (wordP w)
  set vv : Fin 2 → A P (DQ P) := ![L.Ar ((Y : ℝ) : ℂ), L.Br ((Y : ℝ) : ℂ)]
  rw [Kop_contract, core2 hFC Y w hcw]

  have hfok := fok_ofWord (L := L) (S := Fin w.length) hL l (wordP w) (plusWord_letters_plus w)
  have hwt : (wt L : SlopeTestRemainingChoices (Fin w.length) (A P (DQ P))) ∈ CA P (DQ P) L (Fin w.length) :=
    io_memCA (mul_mem (mul_mem (z_mem P (DQ P) L) (zb_mem P (DQ P) L)) (ggi_mem P (DQ P) L))
  have hdF : wt L ^ w.length * f.c * f.F ∈ CA P (DQ P) L (Fin w.length) :=
    mul_mem (mul_mem (pow_mem hwt _) hfok.c) hfok.F
  have hvm : ∀ c, vv c ∈ Algebra.adjoin ℂ (sgen P (DQ P) L) := by
    intro c; fin_cases c
    · exact Ar_mem _
    · exact Br_mem _
  have h1 : ∀ c, io (star (vv c)) * (wt L ^ w.length * f.c * f.F) = (wt L ^ w.length * f.c * f.F) * io (star (vv c)) :=
    fun c => (commute_io hdF (star_adjoin hL (hvm c))).eq.symm
  have h2 : ∀ c', f.Fi * io (vv c') = io (vv c') * f.Fi := fun c' => (commute_io hfok.Fi (hvm c')).eq
  unfold CwR
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => ?_
  exact (congrArg (fun X => io (star (vv c)) * X * io (vv c'))
    (diagonal_sandwich_entry (wt L ^ w.length * f.c * f.F) f.Fi
      ((TTw (startM P (DQ P) l).QQ ((wordP w).map liftL) ((Y : ℝ) : ℂ)).map resM) c c')).trans
    (move4 _ _ _ _ _ (h1 c) (h2 c'))
end Formalism.FourierDecayAlt.P.MAx3.F
