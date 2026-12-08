-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.TF.sandwich
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T01:34:26.277198+00:00
-- url     : https://prove2.me/submissions/fd5bbc39-9696-4f0c-91b9-f772ee2faba4

import Definitions.hex_5d.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_RestBlockForm
import Definitions.hex_7d.hex_52.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_FlatModels_LetterWtAnti
import Definitions.hex_75.hex_d4.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_TransposeWords_FormCoreSK
import Definitions.hex_78.hex_e7.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_TestSideEdge
import Definitions.hex_88.hex_91.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_DualInclusionLattices
import Definitions.hex_d5.hex_8e.Def_Formalism_PolynomialDimension_MultinomialDepth_FockGaussComparisonHolds
import Definitions.hex_1e.hex_d4.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_FockRAddRight
import Theorems.hex_22.hex_46.Thm_Formalism_MainNotions_ColumnSystems_Pf_TF_fockR_Lin_dual
import Theorems.hex_31.hex_76.Thm_Formalism_MainNotions_ColumnSystems_Pf_TF_Aa_dual
import Theorems.hex_a8.hex_32.Thm_Formalism_MainNotions_ColumnSystems_Pf_TF_TY_apply
import Theorems.hex_e1.hex_d1.Thm_Formalism_MainNotions_ColumnSystems_Pf_TF_int_pair
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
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
variable {vec : S → Bool} {d : S → ℕ} (thK : ↥(Pol Kf (ι := S) (m + 1) d) ≃ₗ[Kf] ↥(VS Kf m vec d))
namespace Formalism.MainNotions.ColumnSystems.Pf.TF
theorem _root_.solution (hm : 1 ≤ m)
    (hthK : ∀ P, ((thK P : ↥(VS Kf m vec d)) : MvPolynomial (S × (Fin (m + 1) × Fin (m + 1))) Kf) =
      Th0 Kf m vec (P : MvPolynomial (S × Fin (m + 1)) Kf))
    (p κ : ℕ) (hMD : MultDiv O p κ (k := m + 1) d)
    (M : S → Matrix (Fin (m + 1)) (Fin (m + 1)) Kf) (hM : ∀ s, IsUnit (M s).det)
    (u y : ↥(VS Kf m vec d))
    (hu : (u : MvPolynomial (S × (Fin (m + 1) × Fin (m + 1))) Kf) ∈ LatM O vec d M)
    (hy : (y : MvPolynomial (S × (Fin (m + 1) × Fin (m + 1))) Kf) ∈ LatM O vec d (fun s => ((M s)⁻¹).transpose)) :
    TY thK ((p : Kf) ^ κ / (((∏ s, (d s).factorial : ℕ) : ℕ) : Kf)) y u ∈ Set.range (algebraMap O Kf) := by
  have hMt : ∀ s, IsUnit (((M s)⁻¹).transpose).det := by
    intro s
    rw [Matrix.det_transpose, Matrix.det_nonsing_inv]
    exact (hM s).ringInverse
  obtain ⟨G, hG, hu'⟩ := (mem_tens_nabla O Kf m hm vec d M hM _).1 hu
  obtain ⟨G', hG', hy'⟩ := (mem_tens_nabla O Kf m hm vec d _ hMt _).1 hy
  let P : ↥(Pol Kf (ι := S) (m + 1) d) :=
    ⟨Lin (fun s => Aa (vec s) (M s)⁻¹) (map (algebraMap O Kf) G), Lin_Pol _ _ (map_Pol _ G hG)⟩
  let Q : ↥(Pol Kf (ι := S) (m + 1) d) :=
    ⟨Lin (fun s => Aa (vec s) (((M s)⁻¹).transpose)⁻¹) (map (algebraMap O Kf) G'), Lin_Pol _ _ (map_Pol _ G' hG')⟩
  have eu : u = thK P := Subtype.ext (by rw [hthK, hu'])
  have ey : y = thK Q := Subtype.ext (by rw [hthK, hy'])
  rw [eu, ey, TY_apply]
  show _ * fockR (Lin _ _) (Lin _ _) ∈ _
  rw [fockR_Lin_dual _ _ (fun s => Aa_dual (vec s) (M s) (hM s))]
  obtain ⟨z, hz⟩ := int_pair (Kf := Kf) p κ hMD G hG G'
  exact ⟨z, hz.symm⟩
end Formalism.MainNotions.ColumnSystems.Pf.TF
