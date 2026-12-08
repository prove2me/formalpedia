-- Prove2me | solution 1 for GlobalTheory.T.unipotentRadical_eq_atRealPlace_mul_trivialAtPlace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T02:11:42.834677+00:00
-- url     : https://prove2.me/submissions/1997c92d-29f5-42b4-8bbf-5a856f050dd2

import Mathlib
import Definitions.hex_ed.hex_25.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnipotentRadicalEqAtRealPlaceMulTrivialAtPlace
import Definitions.hex_1c.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemOffP
import Definitions.hex_4d.hex_46.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnipotentRadicalEqAtRealPlaceMulTrivialAtPlaceStatement
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_d9.hex_8e.Thm_Formalism_CyclotomicNorms_Sqf_decomp
import Theorems.hex_c6.hex_44.Thm_Formalism_FG_InvIntVAux_decomp
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_5b.hex_12.Thm_Formalism_LT_InvIntP_decomp
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_6c.hex_4e.Thm_GlobalTheory_FibreAtTau_decomp
import Theorems.hex_9b.hex_24.Thm_GlobalTheory_HolDict_HolOf_decomp
import Theorems.hex_98.hex_6b.Thm_GlobalTheory_IdemModTwo_SplitAt_decomp
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_f2.hex_fe.Thm_GlobalTheory_LGrp_LeviDatum_decomp
import Theorems.hex_f2.hex_e6.Thm_P2M_Formalism_MainNotions_GL3Columns_aux__atP_557297a2f0b5
import Theorems.hex_1f.hex_cd.Thm_PI_KoszulExact_decomp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.Grow
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus Cols SizeRows)
open GlobalTheory.ChainFr GlobalTheory.SepRows GlobalTheory.SepPer Matrix
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (θ : InfFam D), IsInfFam θ → ∀ (V : HSp D) (r : ℕ) (C : Matrix (Fin V.rank) (Fin r) D.host.E), IsIsoFrame V C → ∀ (τ : D.what₂.Tau) (h : NI V C), ∃ p ∈ GlobalTheory.FibreAtTau.atP θ V C τ, ∃ q ∈ GlobalTheory.FibreAtTau.offP θ V C τ, h = p * q := by
  first | exact @GlobalTheory.FibreAtTau.decomp | exact GlobalTheory.FibreAtTau.decomp | (intros; apply GlobalTheory.FibreAtTau.decomp <;> assumption)
end _root_.GlobalTheory.T
