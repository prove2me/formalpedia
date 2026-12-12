-- Prove2me | solution 1 for GlobalTheory.DepthFix.smAt_cong
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T12:23:56.508514+00:00
-- url     : https://prove2.me/submissions/8fc59f6b-1bb6-406e-9b59-4597b7f73c35

import Mathlib
import Definitions.hex_d8.hex_55.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ParRowZero
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_31.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitPlaceInvariantFormsSeparateThetaFunctions
import Definitions.hex_c1.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OmSplitHalves
import Definitions.hex_00.hex_36.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EigenOfLocalComponentsFiniteAdelicPair
import Definitions.hex_1d.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsUnramifiedAtPlaceIdempotentOfHeckeCharUnramifi
import Definitions.hex_c3.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdempotentComponentMemFrameStabilizer
import Definitions.hex_71.hex_58.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemCompletedGridArrowLatticeIffIntegralFrameMatr
import Definitions.hex_10.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemHatLConjIIffHform
import Definitions.hex_70.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationLeOneOfMem
import Definitions.hex_95.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalBlockDetBlockTriangular
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_c1.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RamificationIdxEqOneOfIsSquare
import Definitions.hex_8a.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ProdSubProdLe
import Definitions.hex_a6.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DependenceFixed
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_f1.hex_b7.Thm_GlobalTheory_FrameIdeal_mem_hatL_smul_iff
import Theorems.hex_62.hex_09.Thm_GlobalTheory_FunObj_HatFrame_col_mem_hat
import Theorems.hex_7b.hex_6b.Thm_GlobalTheory_GalTheta_IsTr_single
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_e9.hex_8b.Thm_P2M_GlobalTheory_FunObj_Comparison__v_le_of_mem_idS_990879fc946a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.Grow
open GlobalTheory.SepRows GlobalTheory.StdFrames Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.DepthFix
variable {D : D7}
namespace GlobalTheory.DepthFix
theorem _root_.solution {n : ℕ} {Λ : Submodule (𝓞 D.host.E) (Fin n → D.host.E)} {β x : GL (Fin n) (Lev.EAf D)}
    (hβ : IsFrame β Λ) {𝔪 : Ideal (𝓞 D.host.E)}
    (hx : ∀ y ∈ Formalism.L2.Herm.hatL (F := D.host.F) Λ, x.1 *ᵥ y - y ∈ Formalism.L2.Herm.hatL (F := D.host.F) (𝔪 • Λ))
    {w : Pl D.host.E} {k : ℕ} (h : 𝔪 ≤ w.asIdeal ^ k) :
    SmAt w (WithZero.exp (-(k : ℤ))) (Comparison₂.fr β β (x.val - 1)) := fun i j => by
  obtain ⟨s, hs, e⟩ := (GlobalTheory.FrameIdeal.mem_hatL_smul_iff β Λ hβ 𝔪 _).1 (hx _ (HatFrame.col_mem_hat hβ j)) i
  have e2 : Comparison₂.fr β β (x.val - 1) i j = s := by
    have e3 : x.val *ᵥ (β.val *ᵥ Pi.single j 1) - β.val *ᵥ Pi.single j 1 = (x.val - 1) *ᵥ (β.val *ᵥ Pi.single j 1) := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    rw [e, e3, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_single_one]
    rfl
  rw [e2]
  exact Comparison₂.v_le_of_mem_idS h hs
end GlobalTheory.DepthFix
