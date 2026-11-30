-- Prove2me | solution 1 for GlobalTheory.KeyBasis.transfer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T09:36:46.885019+00:00
-- url     : https://prove2.me/submissions/0f50ae5d-1475-4fdd-89f7-914538f4589f

import Mathlib
import Definitions.hex_ce.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_IsSquareDeterminantComparison
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_46.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_IsPluriharmonicSiegel
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_06.hex_93.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_PwIsoIsGen
import Definitions.hex_de.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueSecOfCompatible
import Definitions.hex_ac.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_BasisPowerSectionsLocalBaseChange
import Theorems.hex_b4.hex_bf.Thm_GlobalTheory_KeyBasis_gs_comb
import Theorems.hex_fd.hex_9f.Thm_GlobalTheory_KeyBasis_gs_congr
import Theorems.hex_8e.hex_3f.Thm_GlobalTheory_AbLaw_isLB_pw
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_7c.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sval_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.KeyBasis
open CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.AbLaw (pw isLB_pw)
open GlobalTheory.SectionLimit
variable {X Y Z : Scheme.{0}} {L : LB X} {M : LB Y} {C : Type} [CommRing C] {n N : ℕ}
namespace GlobalTheory.KeyBasis
theorem _root_.solution (hL : L.IsLB) (hM : M.IsLB) (φ : Y ⟶ X) (p : Y ⟶ Sp C) (β : Fin N → Out.H0 L n)
    (b : Fin N → ∀ i, Γ(Y, M.U i)) (a : ∀ i, Γ(Y, M.U i))
    (u : ∀ (Z : Scheme.{0}) (_ : Z ⟶ Y) (z : Z) (_ : L.ι) (_ : M.ι), (Z.presheaf.stalk z)ˣ)
    (hb : ∀ k (Z : Scheme.{0}) (r : Z ⟶ Y) (z : Z) (j : L.ι) (i : M.ι), φ (r z) ∈ L.U j → r z ∈ M.U i →
      gs (r ≫ φ) z (LB.wchart L (fun _ : Fin 1 => 𝟙 X) (fun _ => j)) ((β k).f fun _ => j) =
        (u Z r z j i).val * gs r z (M.U i) (b k i))
    (s : LB.Sec (LB.LinComb L (K := Fin 1) (fun _ => φ) (fun _ => (n : ℤ))))
    (hs : ∀ (Z : Scheme.{0}) (r : Z ⟶ Y) (z : Z) (j : L.ι) (i : M.ι), φ (r z) ∈ L.U j → r z ∈ M.U i →
      gs r z (LB.wchart L (fun _ : Fin 1 => φ) (fun _ => j)) (s.f fun _ => j) =
        (u Z r z j i).val * gs r z (M.U i) (a i)) (c : Fin N → C) :
    Rep φ p β s c ↔ ∀ i, a i = ∑ k, AbLaw.cst p (M.U i) (c k) * b k i := by
  have key : ∀ (Z : Scheme.{0}) (r : Z ⟶ Y) (z : Z) (J : (Z ⟶ X) → L.ι) (i : M.ι), Good L z J → r z ∈ M.U i →
      (sval s r z J = ∑ k, cst (r ≫ p) z (c k) * sval (β k) (r ≫ φ) z J ↔
        gs r z (M.U i) (a i) = gs r z (M.U i) (∑ k, AbLaw.cst p (M.U i) (c k) * b k i)) := by
    intro Z r z J i hJ hi
    have hj : φ (r z) ∈ L.U (J (r ≫ φ)) := hJ (r ≫ φ)
    have e : ∀ k, sval (β k) (r ≫ φ) z J = (u Z r z (J (r ≫ φ)) i).val * gs r z (M.U i) (b k i) := fun k =>
      (sval_of (β k) _ z J (fun _ => J (r ≫ φ)) fun _ => by rw [Category.comp_id]).trans (hb k Z r z _ i hj hi)
    have e' : sval s r z J = (u Z r z (J (r ≫ φ)) i).val * gs r z (M.U i) (a i) := hs Z r z _ i hj hi
    rw [e', gs_comb p _ r z hi]
    simp only [e, mul_left_comm _ (u Z r z (J (r ≫ φ)) i).val, ← Finset.mul_sum]
    exact Units.mul_right_inj _
  constructor
  · intro h i
    refine fn_ext fun y hy => ?_
    choose J hJ using fun χ : Y ⟶ X => exists_chart hL (χ y)
    exact (key Y (𝟙 Y) y J i hJ hy).1 (h Y (𝟙 Y) y J hJ)
  · intro h Z r z J hJ
    obtain ⟨i, hi⟩ := exists_chart hM (r z)
    exact (key Z r z J i hJ hi).2 (gs_congr r z (h i))
end GlobalTheory.KeyBasis
