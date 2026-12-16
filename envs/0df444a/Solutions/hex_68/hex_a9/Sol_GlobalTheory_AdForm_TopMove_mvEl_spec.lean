-- Prove2me | solution 1 for GlobalTheory.AdForm.TopMove.mvEl_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T07:33:18.639922+00:00
-- url     : https://prove2.me/submissions/6b655eb7-9246-4c67-b923-a9e8911be6c5

import Mathlib
import Definitions.hex_dd.hex_88.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SplitPart
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_49.hex_08.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_LevChiEqOne
import Definitions.hex_28.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_XiEqXiOffMul
import Definitions.hex_f9.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChartsReadingStepMoveBasePointsOneOffLevelPrime
import Definitions.hex_50.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_MemMoveLevUloc
import Definitions.hex_08.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdmissibleBasePointUnitaryNormalisesLevelStatement
import Definitions.hex_ff.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryGroupAdelicClassesViaFiniteAdelicPart
import Definitions.hex_df.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsDetRoot
import Definitions.hex_f1.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MoveCompactLevelInvariant
import Definitions.hex_48.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RepresentativeImagePointOfLift
import Definitions.hex_cd.hex_62.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NotTopPtOne
import Definitions.hex_f2.hex_78.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistPrimesAwayLevelAndTypePrimes
import Definitions.hex_cf.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitaryAdelicTwistDiagonalAtPrimes
import Definitions.hex_b3.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitaryDiagonalBasePointLevelPrime
import Definitions.hex_89.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ChartNonempty
import Definitions.hex_5a.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsAdelicReadingLastStepTrivialOffLevel
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Forms Formalism.UG
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.MixPer GlobalTheory.Core.Rk GlobalTheory.AdForm
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.KJInf Formalism.L2.Ker
open GlobalTheory.SeeSaw GlobalTheory.Unf
noncomputable section
open GlobalTheory GlobalTheory.AdForm GlobalTheory.AdForm.TopMove
open Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2.TC GlobalTheory.TwU
variable {B : GlobalTheory.Mem.Base} {X : PreX B.toPre}
variable {I : TC B X} {l : I.Laws} {Z : TC.Later B (I.cols l)} {u : B.Word} {a : I.ι} {Ch : ℕ → Type}
set_option maxHeartbeats 2000000
namespace GlobalTheory.AdForm.TopMove
theorem _root_.solution (hI : I.Ok) (hP : TC.Pins B X) (A : TwDat I l Z u a Ch) (hA : A.Is) (i : ℕ) (hi : i ≤ B.R.m) (β : Ch i) :
    (∀ v : HeightOneSpectrum (𝓞 B.host.F), bc (prV (E := B.host.E) v) (mvEl hI hP A hA i hi β).1 = bc (prV (E := B.host.E) v) (A.kb i β) ∨
      bc (prV (E := B.host.E) v) (mvEl hI hP A hA i hi β).1 = 1) ∧
    (∀ v ∉ offPl I u a, bc (prV (E := B.host.E) v) (mvEl hI hP A hA i hi β).1 = 1) ∧
    (i = B.R.m → ∀ v ∈ offPl I u a, bc (prV (E := B.host.E) v) (mvEl hI hP A hA i hi β).1 = bc (prV (E := B.host.E) v) (A.kb i β)) ∧
    (i ≠ B.R.m → mvEl hI hP A hA i hi β = 1) := by
  by_cases h : i = B.R.m
  · have hs := (exists_mv hI hP A hA i hi β (offPl I u a) (offPl_finite I u a) fun _ hv => hv.2.1).choose_spec
    have e : mvEl hI hP A hA i hi β =
        (exists_mv hI hP A hA i hi β (offPl I u a) (offPl_finite I u a) fun _ hv => hv.2.1).choose := if_pos h
    rw [e]
    refine ⟨fun v => ?_, hs.2, fun _ => hs.1, fun h' => absurd h h'⟩
    by_cases hv : v ∈ offPl I u a
    · exact Or.inl (hs.1 v hv)
    · exact Or.inr (hs.2 v hv)
  · have e : mvEl hI hP A hA i hi β = 1 := if_neg h
    rw [e]
    exact ⟨fun v => Or.inr (map_one _), fun v _ => map_one _, fun h' => absurd h' h, fun _ => rfl⟩
end GlobalTheory.AdForm.TopMove
