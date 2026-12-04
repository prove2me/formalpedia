-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.F.core1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T12:45:09.789421+00:00
-- url     : https://prove2.me/submissions/1650e592-b345-4633-8c92-f5a61e5f8c6c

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
import Theorems.hex_e5.hex_48.Thm_Formalism_FourierDecayAlt_P_MAx3_F_plusWord_length
import Theorems.hex_4f.hex_b5.Thm_Formalism_FourierDecayAlt_P_MAx3_F_plusWord_cons
import Theorems.hex_07.hex_f6.Thm_Formalism_FourierDecayAlt_P_MAx3_F_cut_lift_tail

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
theorem _root_.solution (hFC : ∀ (S : Type) [Fintype S] [DecidableEq S] (w : List (Letter ℂ S)), M.CutWord P l w →
      FrameConcl P (DQ P) l L w)
    (Y : ℝ) (w : List ℝ) (hcw : M.CutWord P l (wordP (Y :: w))) :
    star (ins (Fin.last w.length) (abelian₂ L (ofWord L (startM P (DQ P) l) ((wordP w).map liftL)) ((Y : ℝ) : ℂ))) *
        (wt L ^ (w.length + 1) * ((ofWord L (startM P (DQ P) l) ((wordP w).map liftL)).c *
          ins (Fin.last w.length) (Dg (ofWord L (startM P (DQ P) l) ((wordP w).map liftL)) ((Y : ℝ) : ℂ)))) *
        ins (Fin.last w.length) (abelian₂ L (ofWord L (startM P (DQ P) l) ((wordP w).map liftL)) ((Y : ℝ) : ℂ)) =
      (wt L ^ w.length * (ofWord L (startM P (DQ P) l) ((wordP w).map liftL)).c) *
        (ofWord L (startM P (DQ P) l) ((wordP w).map liftL)).F *
        ins (Fin.last w.length) (TTw (startM P (DQ P) l).QQ ((wordP w).map liftL) ((Y : ℝ) : ℂ)) *
        (ofWord L (startM P (DQ P) l) ((wordP w).map liftL)).Fi := by
  set st := startM P (DQ P) l
  set wl := (wordP w).map liftL
  set f' := ofWord L st wl
  have hcwl : M.CutWord P l wl := cut_lift_tail Y w hcw
  have hFCn := hFC (Fin (w.length + 1)) (wordP (Y :: w)) hcw
  have hFCl := hFC (Fin (w.length + 1)) wl hcwl
  have hF'' : (ofWord L st (wordP (Y :: w))).F = ins (Fin.last w.length) (abelian₂ L f' ((Y : ℝ) : ℂ)) * f'.F := by
    rw [plusWord_cons]; rfl
  have hc'' : (ofWord L st (wordP (Y :: w))).c = f'.c * ins (Fin.last w.length) (Dg f' ((Y : ℝ) : ℂ)) := by
    rw [plusWord_cons]; rfl
  have hRR : RRw st.QQ (wordP (Y :: w)) = RRw st.QQ wl * ins (Fin.last w.length) (TTw st.QQ wl ((Y : ℝ) : ℂ)) := by
    rw [plusWord_cons]; rfl
  have e1 := hFCn.2.1
  have e2 := hFCl.2.1
  have hlen1 : (wordP (Y :: w)).length = w.length + 1 := plusWord_length _
  have hlen2 : wl.length = w.length := by rw [List.length_map, plusWord_length]
  rw [hlen1, hF'', hc''] at e1
  rw [hlen2] at e2
  have hFr := hFCl.1
  set Λ := ins (Fin.last w.length) (abelian₂ L f' ((Y : ℝ) : ℂ))
  set X := wt L ^ (w.length + 1) * (f'.c * ins (Fin.last w.length) (Dg f' ((Y : ℝ) : ℂ)))
  set T := ins (Fin.last w.length) (TTw st.QQ wl ((Y : ℝ) : ℂ))
  have h0 : star f'.F * (star Λ * X * Λ) * f'.F = star f'.F * ((wt L ^ w.length * f'.c) * f'.F * T * f'.Fi) * f'.F := by
    have h1 : star f'.F * (star Λ * X * Λ) * f'.F = RRw st.QQ (wordP (Y :: w)) := by
      rw [e1, star_mul]; simp only [mul_assoc]
    have h2 : star f'.F * ((wt L ^ w.length * f'.c) * f'.F * T * f'.Fi) * f'.F = RRw st.QQ (wordP (Y :: w)) := by
      rw [hRR, e2]
      simp only [mul_assoc]
      rw [hFr.Fi_F, mul_one]
    rw [h1, h2]
  have hc : ∀ Z, Z = star f'.Fi * (star f'.F * Z * f'.F) * f'.Fi := fun Z => by
    have h1 : star f'.Fi * star f'.F = 1 := by rw [← star_mul, hFr.F_Fi, star_one]
    calc Z = (star f'.Fi * star f'.F) * Z * (f'.F * f'.Fi) := by rw [h1, hFr.F_Fi, one_mul, mul_one]
      _ = _ := by simp only [mul_assoc]
  rw [hc (star Λ * X * Λ), h0, ← hc]
end Formalism.FourierDecayAlt.P.MAx3.F
