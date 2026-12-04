-- Prove2me | solution 1 for GlobalTheory.PowUnif.compat_box
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T09:32:08.602696+00:00
-- url     : https://prove2.me/submissions/5db2c273-653a-4dd8-be21-3cdfbf33928a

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
import Theorems.hex_9a.hex_49.Thm_GlobalTheory_BoxFamily_exists_good_at
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk
import Theorems.hex_ea.hex_e8.Thm_GlobalTheory_UnifPullRig_pt_of_eq
import Theorems.hex_13.hex_c8.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_rp__e27165827f88
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_c1.hex_4c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_unit_ext
import Theorems.hex_3f.hex_8c.Thm_ReciprocityTheory_ChartRestriction_G_Pdiv_PullbackComparison_unit_ext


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
theorem _root_.solution (hM : M.IsLB) {p₁ : T₁ ⟶ B} {p₁' : T₁' ⟶ B'} {f₁ : T₁ ⟶ G} {f₁' : T₁' ⟶ G'}
    {w : LB.Iso M' (LB.LinComb M pr (fun _ => 1))} {we : LB.Iso (L.pull f) (M.pull p)}
    {we' : LB.Iso ((LB.LinComb L prG (fun _ => 1)).pull f') (M'.pull p')} {h : Fin j → (T' ⟶ T)}
    {we₁ : LB.Iso (L.pull f₁) (M.pull p₁)}
    {we₁' : LB.Iso ((LB.LinComb L prG (fun _ => 1)).pull f₁') (M'.pull p₁')} {h₁ : Fin j → (T₁' ⟶ T₁)}
    {m : T ⟶ T₁} {m' : T' ⟶ T₁'} (Q : BoxSquare w we we' h) (Q₁ : BoxSquare w we₁ we₁' h₁)
    (H : CompatAlong we₁ we m) (hf : m ≫ f₁ = f) (hp : m ≫ p₁ = p) (hf' : m' ≫ f₁' = f') (hp' : m' ≫ p₁' = p')
    (hF : ∀ i, h i ≫ f = f' ≫ prG i) (hE : ∀ i, p' ≫ pr i = h i ≫ p) (hm : ∀ i, m' ≫ h₁ i = h i ≫ m) :
    CompatAlong we₁' we' m' := by
  intro q V h₁ h₂
  apply unit_ext
  intro x hx
  refine (gm_rp₁ m' x _ V h₁ hx _).trans (Eq.trans ?_ (gm_res (𝟙 T') x h₂ hx _).symm)
  change Geo.Tor.gw we₁' m' x (q.1 ⟨⟩) (fun _ => q.2 ⟨⟩) = Geo.Tor.gw we' (𝟙 T') x (q.1 ⟨⟩) (fun _ => q.2 ⟨⟩)
  obtain ⟨J, hJ⟩ := exists_good_at hM x
  have x₂ := h₂ hx
  have a₁ : ∀ i, pr i (p' x) ∈ M.U (J (p' ≫ pr i)) := fun i => by simpa using hJ (p' ≫ pr i)
  have b₁ : p' x ∈ M'.U (q.1 ⟨⟩) := mem_pull.mp x₂.1
  have c₀ : f' x ∈ LB.wchart L prG (q.2 ⟨⟩) := by
    have := mem_pull.mp x₂.2
    exact (Scheme.Hom.mem_preimage f').mp this
  have c₁ : ∀ i, prG i (f' x) ∈ L.U (q.2 ⟨⟩ i) := fun i => LB.wchart_le L prG (q.2 ⟨⟩) i c₀
  have ep : p₁' (m' x) = p' x := by rw [← hp']; rfl
  have ef : f₁' (m' x) = f' x := by rw [← hf']; rfl
  have e1 := Q T' (𝟙 T') x (fun i => J (p' ≫ pr i)) (q.1 ⟨⟩) (q.2 ⟨⟩) (fun i => a₁ i) b₁ (fun i => c₁ i)
  have e2 := Q₁ T' m' x (fun i => J (p' ≫ pr i)) (q.1 ⟨⟩) (q.2 ⟨⟩) (fun i => by rw [ep]; exact a₁ i)
    (by rw [ep]; exact b₁) (fun i => by rw [ef]; exact c₁ i)
  have e3 : ∏ i, Geo.Tor.gw we₁ (h i ≫ m) x (J (p' ≫ pr i)) (fun _ => q.2 ⟨⟩ i) =
      ∏ i, Geo.Tor.gw we (h i) x (J (p' ≫ pr i)) (fun _ => q.2 ⟨⟩ i) := by
    refine Finset.prod_congr rfl fun i _ => H.stalk hf hp (h i) x _ _ ?_ ?_
    · rw [← pt_of_eq (hE i) x]; exact a₁ i
    · rw [pt_of_eq (hF i) x]; exact c₁ i
  simp only [Category.id_comp] at e1
  simp only [hp', hm] at e2
  exact _root_.mul_left_cancel (e2.trans (e3.trans e1.symm))
end GlobalTheory.PowUnif
