-- Prove2me | solution 1 for GlobalTheory.UU.FEDesc.fe_of_fe_kbar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T10:37:26.20078+00:00
-- url     : https://prove2.me/submissions/dc861349-e855-48fc-a6d8-293ddd13cc1d

import Mathlib
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_10.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_WCompat
import Definitions.hex_99.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsUniqueSamePt
import Definitions.hex_2e.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniquePullB
import Definitions.hex_dc.hex_20.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_FamilyFunctionalEquationFieldChangeStatement
import Definitions.hex_12.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpFOfExpT
import Definitions.hex_21.hex_79.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_FiniteExponentBaseChangeField
import Theorems.hex_cb.hex_81.Thm_GlobalTheory_UU_FEDesc_toUnit_injective
import Theorems.hex_43.hex_4e.Thm_GlobalTheory_UU_FEDesc_famFE_of_sum
import Theorems.hex_17.hex_19.Thm_GlobalTheory_T_familyFunctionalEquation_field_change
import Theorems.hex_91.hex_ce.Thm_GlobalTheory_UU_IntExp_expF_of_expT
import Theorems.hex_47.hex_f5.Thm_GlobalTheory_UU_IntExp_sval_comp
import Theorems.hex_33.hex_08.Thm_GlobalTheory_UU_PullSec_pullEx


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU
noncomputable section
open GlobalTheory GlobalTheory.UU GlobalTheory.UU.FEDesc
namespace GlobalTheory.UU.FEDesc
theorem _root_.solution : GlobalFnsSt → AllPre fun {V} _ _ _ {_} {_} {_} _ _ U => ∀ k : ℕ, U.FE (Kbar V) k → ∀ (F : Type) [Field F] [Algebra (FractionRing V) F], U.FE F k := by
  intro hG V _ _ _ hV D A G _ _ U k hK F _ _ t s hE
  obtain ⟨n, c, σ, f, hT, -, hs⟩ := hE
  have P := PullSec.pullEx V hV D A G U
  choose tK htK using fun i => ((P (Kbar V) (𝟙_ _) (toUnit _) k).1 (σ i)).exists
  choose sK hsK using fun i => ((P (Kbar V) (𝟙_ _) (toUnit _) k).2 (f i)).exists
  choose sF hsF using fun i => ((P F (𝟙_ _) (toUnit _) k).2 (f i)).exists
  have : IsAffine (𝟙_ (Over (Spec (CommRingCat.of V)))).left := inferInstanceAs (IsAffine (Spec (CommRingCat.of V)))
  refine famFE_of_sum D F k n c s sF (fun α Z r z J hJ => ?_) fun i =>
    GlobalTheory.T.familyFunctionalEquation_field_change hG V D (𝟙_ _) k (f i) (Kbar V) F (toUnit _) (toUnit _) (sK i) (sF i) (toUnit_injective V _)
      (hsK i) (hsF i) (hK (tK i) (sK i)
        (IntExp.expF_of_expT V _ D A G U (Kbar V) k (σ i) (f i) (tK i) (sK i) (hT i) (htK i) (hsK i)))
  have w : (toUnit (TF (R := V) F) ▷ D.P.A).left ≫ (snd (𝟙_ _) D.P.A).left = (snd _ D.P.A).left :=
    congrArg CommaMorphism.left (whiskerRight_snd (toUnit (TF (R := V) F)) D.P.A)
  rw [hs α Z r (r ≫ (toUnit (TF (R := V) F) ▷ D.P.A).left) (by rw [Category.assoc, w]) z J hJ]
  refine Finset.sum_congr rfl fun i _ => congrArg (_ * ·) ?_
  rw [IntExp.sval_comp (f i α) _ r z J hJ, ← hsF i α (r z) _ (fun ψ => hJ (r ≫ ψ)),
    ← IntExp.sval_comp (sF i α) _ r z J hJ, Category.comp_id]
end GlobalTheory.UU.FEDesc
