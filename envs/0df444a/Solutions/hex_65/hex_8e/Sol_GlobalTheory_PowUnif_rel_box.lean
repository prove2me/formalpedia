-- Prove2me | solution 1 for GlobalTheory.PowUnif.rel_box
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:02:05.712142+00:00
-- url     : https://prove2.me/submissions/be13ec33-95c0-4c73-a3f9-b877a6ddd6d5

import Mathlib
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_46.hex_50.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdFam
import Definitions.hex_1a.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TWMain
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_46.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_QuadraticAlgebraValuation
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_ed.hex_91.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsBoxPullGen
import Definitions.hex_85.hex_db.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CompatAlongOfSquare
import Definitions.hex_3f.hex_42.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_BoxSymIsSymmetry
import Definitions.hex_35.hex_63.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ChangeChart
import Theorems.hex_14.hex_34.Thm_GlobalTheory_PowUnif_change_chart
import Theorems.hex_a1.hex_1f.Thm_GlobalTheory_PowUnif_alg
import Theorems.hex_9a.hex_49.Thm_GlobalTheory_BoxFamily_exists_good_at
import Theorems.hex_ea.hex_e8.Thm_GlobalTheory_UnifPullRig_pt_of_eq
import Theorems.hex_13.hex_5a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_good
import Theorems.hex_84.hex_65.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
noncomputable section
open GlobalTheory GlobalTheory.PowUnif
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.BoxFamily GlobalTheory.UnifPullRig
variable {B B' G G' T T' T₁ T₁' : Scheme.{0}} {M : LB B} {M' : LB B'} {L : LB G} {j : ℕ}
  {pr : Fin j → (B' ⟶ B)} {prG : Fin j → (G' ⟶ G)} {p : T ⟶ B} {p' : T' ⟶ B'} {f : T ⟶ G} {f' : T' ⟶ G'}
namespace GlobalTheory.PowUnif
theorem _root_.solution (hM : M.IsLB) (hM' : M'.IsLB) (hL : L.IsLB)
    {w : LB.Iso M' (LB.LinComb M pr (fun _ => 1))} {we : LB.Iso (L.pull f) (M.pull p)}
    {we' : LB.Iso ((LB.LinComb L prG (fun _ => 1)).pull f') (M'.pull p')} {h : Fin j → (T' ⟶ T)}
    (hwe : we.IsGen) (Q : BoxSquare w we we' h)
    (hF : ∀ i, h i ≫ f = f' ≫ prG i) (hE : ∀ i, p' ≫ pr i = h i ≫ p)
    {K : Type} [Fintype K] {ε : K → ℤ} {Z YL YM YM' : Scheme.{0}} (z : Z) (P : K → (Z ⟶ T'))
    {φ : K → (YL ⟶ G)} {ψ : K → (YM ⟶ B)} {ψ' : K → (YM' ⟶ B')}
    {tL : LB.Gen (LB.LinComb L φ ε)} (htL : tL.IsGen) (tM : LB.Gen (LB.LinComb M ψ ε))
    (tM' : LB.Gen (LB.LinComb M' ψ' ε)) (mB : Z ⟶ YM') (nB : Fin j → (Z ⟶ YM)) (nG : Fin j → (Z ⟶ YL))
    (c₁ : ∀ i k, (P k ≫ h i) ≫ f = nG i ≫ φ k) (c₂ : ∀ k, P k ≫ p' = mB ≫ ψ' k)
    (c₃ : ∀ i k, (P k ≫ h i) ≫ p = nB i ≫ ψ k)
    (HM : ∀ J J', Good M z J → Good M' z J' →
      (∏ k, om w z J J' (mB ≫ ψ' k) ^ ε k) * val tM' mB z J' = ∏ i, val tM (nB i) z J)
    (HU : ∀ i J N, Good M z J → Good L z N → val tM (nB i) z J =
      (∏ k, Geo.Tor.gw we (P k ≫ h i) z (J (nB i ≫ ψ k)) (fun _ => N (nG i ≫ φ k)) ^ ε k) * val tL (nG i) z N)
    (jL : K → Fin j → L.ι) (jM' : K → M'.ι) (coh : LB.Coh M' (fun k => mB ≫ ψ' k) jM')
    (mM : ∀ k, ψ' k (mB z) ∈ M'.U (jM' k)) (mL : ∀ k i, φ k (nG i z) ∈ L.U (jL k i)) :
    gm mB z (LB.wchart M' ψ' jM') (tM'.s jM') =
      (∏ k, Geo.Tor.gw we' (P k) z (jM' k) (fun _ => jL k) ^ ε k) *
        ∏ i, gm (nG i) z (LB.wchart L φ (fun k => jL k i)) (tL.s (fun k => jL k i)) := by
  obtain ⟨J', hJ', hJ'e⟩ := exists_good M' hM' z (fun k => mB ≫ ψ' k) jM' coh mM
  obtain ⟨J, hJ⟩ := exists_good_at hM z
  obtain ⟨N, hN⟩ := exists_good_at hL z
  have hQ : ∀ k, om w z J J' (mB ≫ ψ' k) * Geo.Tor.gw we' (P k) z (jM' k) (fun _ => jL k) =
      ∏ i, Geo.Tor.gw we (P k ≫ h i) z (J (nB i ≫ ψ k)) (fun _ => jL k i) := by
    intro k
    have hk : ∀ i, (mB ≫ ψ' k) ≫ pr i = nB i ≫ ψ k := fun i => by
      rw [← c₂ k, Category.assoc, hE i, ← Category.assoc, c₃ i k]
    have e := Q Z (P k) z (fun i => J (nB i ≫ ψ k)) (jM' k) (jL k)
      (fun i => by
        have eq : pr i (p' (P k z)) = (nB i ≫ ψ k) z := by
          rw [← hk i, ← c₂ k]
          rfl
        rw [eq]
        exact hJ (nB i ≫ ψ k))
      (by rw [pt_of_eq (c₂ k) z]; exact mM k)
      (fun i => by
        have := mL k i
        rw [← pt_of_eq (c₁ i k) z] at this
        rw [← pt_of_eq (hF i) (P k z)]
        exact this)
    unfold om
    rw [hJ'e k]
    simp only [hk]
    rw [← c₂ k]
    exact e
  have he₂ : ∀ i, val tM (nB i) z J = (∏ k, Geo.Tor.gw we (P k ≫ h i) z (J (nB i ≫ ψ k)) (fun _ => jL k i) ^ ε k) *
      gm (nG i) z (LB.wchart L φ (fun k => jL k i)) (tL.s (fun k => jL k i)) := fun i =>
    (HU i J N hJ hN).trans (change_chart hM hwe z (fun k => P k ≫ h i) htL (nG i) (c₁ i)
      (fun k => J (nB i ≫ ψ k)) (fun k => N (nG i ≫ φ k)) (fun k => jL k i)
      (fun k => by rw [pt_of_eq (c₃ i k) z]; exact hJ _) (fun k => hN _) (fun k => mL k i))
  refine (val_of tM' mB z J' jM' hJ'e).symm.trans ?_
  exact alg ε (fun k => om w z J J' (mB ≫ ψ' k)) (fun k => Geo.Tor.gw we' (P k) z (jM' k) (fun _ => jL k))
    (fun k i => Geo.Tor.gw we (P k ≫ h i) z (J (nB i ≫ ψ k)) (fun _ => jL k i)) hQ (HM J J' hJ hJ') he₂
end GlobalTheory.PowUnif
