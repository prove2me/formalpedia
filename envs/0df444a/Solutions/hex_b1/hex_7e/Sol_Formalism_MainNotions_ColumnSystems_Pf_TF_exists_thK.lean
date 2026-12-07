-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.TF.exists_thK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-07T21:51:53.992212+00:00
-- url     : https://prove2.me/submissions/91959982-b04a-4a32-8cc6-07056af88aad

import Definitions.hex_5d.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_RestBlockForm
import Definitions.hex_7d.hex_52.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_FlatModels_LetterWtAnti
import Definitions.hex_75.hex_d4.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_TransposeWords_FormCoreSK
import Definitions.hex_78.hex_e7.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_TestSideEdge
import Definitions.hex_88.hex_91.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_DualInclusionLattices
import Definitions.hex_d5.hex_8e.Def_Formalism_PolynomialDimension_MultinomialDepth_FockGaussComparisonHolds
import Definitions.hex_1e.hex_d4.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_FockRAddRight
import Theorems.hex_d2.hex_e2.Thm_Formalism_L2_G_Model_Lin_Pol
import Theorems.hex_4a.hex_e3.Thm_Formalism_L2_G_Model_Lin_comp
import Theorems.hex_de.hex_3e.Thm_Formalism_L2_G_Model_Lin_one
import Theorems.hex_14.hex_f2.Thm_Formalism_L2_G_Model_Th0_inj
import Theorems.hex_27.hex_f0.Thm_Formalism_L2_G_Model_map_Pol
import Theorems.hex_55.hex_06.Thm_Formalism_L2_G_Model_mem_Pol
import Theorems.hex_40.hex_25.Thm_Formalism_L2_G_Model_mem_tens_dw
import Theorems.hex_a5.hex_8e.Thm_Formalism_L2_G_Model_mem_tens_nabla


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf Formalism.MainNotions.ColumnSystems.Pf.TF
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility
open Formalism.L2.G.Model (Lin Th0 Aa Lin_comp Lin_one Lin_Pol Th0_inj mem_tens_nabla mem_tens_dw map_Pol mem_Pol VS)
open Formalism.L2.G.Model.TS
variable {O Kf : Type} [CommRing O] [IsDomain O] [Field Kf] [Algebra O Kf] {S : Type} [Fintype S] [DecidableEq S] {m : ℕ}
namespace Formalism.MainNotions.ColumnSystems.Pf.TF
theorem _root_.solution (Kf : Type) [Field Kf] {S : Type} [Fintype S] [DecidableEq S] {m : ℕ} (hm : 1 ≤ m) (vec : S → Bool)
    (d : S → ℕ) :
    ∃ thK : ↥(Pol Kf (ι := S) (m + 1) d) ≃ₗ[Kf] ↥(VS Kf m vec d),
      ∀ P, ((thK P : ↥(VS Kf m vec d)) : MvPolynomial (S × (Fin (m + 1) × Fin (m + 1))) Kf) =
        Th0 Kf m vec (P : MvPolynomial (S × Fin (m + 1)) Kf) := by
  let f : ↥(Pol Kf (ι := S) (m + 1) d) →ₗ[Kf] ↥(VS Kf m vec d) :=
    LinearMap.codRestrict (VS Kf m vec d)
      ((Th0 Kf m vec).toLinearMap.comp (Pol Kf (ι := S) (m + 1) d).subtype)
      (fun P => (mem_tens_dw Kf m hm vec d _).2 ⟨P.1, P.2, rfl⟩)
  have hinj : Function.Injective f := by
    intro P Q hPQ
    apply Subtype.ext
    exact Th0_inj Kf m hm vec d _ _ P.2 Q.2 (congrArg Subtype.val hPQ)
  have hsurj : Function.Surjective f := by
    intro y
    have hy : (y : MvPolynomial (S × (Fin (m + 1) × Fin (m + 1))) Kf) ∈ VS Kf m vec d := y.2
    obtain ⟨F, hF, hyF⟩ := (mem_tens_dw Kf m hm vec d _).1 hy
    exact ⟨⟨F, hF⟩, Subtype.ext hyF.symm⟩
  exact ⟨LinearEquiv.ofBijective f ⟨hinj, hsurj⟩, fun P => rfl⟩
end Formalism.MainNotions.ColumnSystems.Pf.TF
