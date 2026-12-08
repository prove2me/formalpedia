-- Prove2me | solution 1 for GlobalTheory.FinPtsGen.mem_GQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T17:08:18.653512+00:00
-- url     : https://prove2.me/submissions/f005ac56-01fa-45d5-bd92-879005d1846d

import Mathlib
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_CoeSelfDualLatticeInFrameCoordinatesEq
import Definitions.hex_fd.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicCharacterTrivialRatAndSplit
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_c0.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsIntegralBasisOfLatticeAtPlaceStable
import Definitions.hex_f2.hex_09.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CompletedLatticeEqAdelicCompletionAndGram
import Definitions.hex_99.hex_71.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsDvdCoprimeMulPow
import Definitions.hex_95.hex_82.Def_Formalism_SharpRestriction_CuspSpanNormBounds_JExistsNatSmulMemL
import Definitions.hex_13.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteUnitaryPointsMemOfLevelAndSplitPlace
import Theorems.hex_a7.hex_d4.Thm_GlobalTheory_FinPtsGen_mem_rat
import Theorems.hex_b7.hex_b2.Thm_GlobalTheory_Member_RatElt_rational_elements
import Theorems.hex_ec.hex_77.Thm_GlobalTheory_Member_latHat_eq_hat_and_gram
import Theorems.hex_a0.hex_6e.Thm_GlobalTheory_UnRep_Space_herm_neg_eq
import Theorems.hex_22.hex_7c.Thm_GlobalTheory_UnRep_isUnE_eq_prod_refl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum
open IsDedekindDomain NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open MeasureTheory
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.FinPtsGen
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum GlobalTheory.WeilParts IsDedekindDomain NumberField
open GlobalTheory.IdemModTwo GlobalTheory.Member GlobalTheory.UnRep GlobalTheory.UnitarySplit GlobalTheory.SplitCharTrivial
open scoped TensorProduct
variable {D : D7} {V : HSp D} (H : Subgroup (GA D V))
namespace GlobalTheory.FinPtsGen
theorem _root_.solution {N : ℕ} (hN : 0 < N) (hroot : ∀ g ∈ GfC V, ∀ m : ℕ, 0 < m → g ^ m ∈ H → g ∈ H)
    (hcong : ∀ k ∈ GfC V, FinCong V N k → k ∈ H)
    (hs : ∀ e, IsSplitIdem D e → ∀ g, Formalism.L2.Theta.SuppAt e V g → g ∈ H) (γ : GA D V) (hγ : γ ∈ GQ V) :
    pFin V γ ∈ H := by
  obtain ⟨-, -, -, -, c2, -, c1, gh, gd, -⟩ := GlobalTheory.Member.latHat_eq_hat_and_gram D V
  obtain ⟨r1, r2, -⟩ := GlobalTheory.Member.RatElt.rational_elements D V
  obtain ⟨γ', hγ'⟩ := (r1 γ).1 hγ
  obtain ⟨l, hl, e⟩ := GlobalTheory.UnRep.isUnE_eq_prod_refl _ _ (cF D) V.rank (Matrix.transpose V.gram) ⟨c2, c1, gh, gd⟩ γ'.1 fun x y => by
    have := r2 γ γ' hγ' x y
    rwa [GlobalTheory.UnRep.Space.herm_neg_eq, GlobalTheory.UnRep.Space.herm_neg_eq, neg_inj] at this
  exact mem_rat H hN hroot hcong hs l hl γ (by rw [← e]; exact congrArg Units.val hγ')
end GlobalTheory.FinPtsGen
