-- Prove2me | solution 1 for GlobalTheory.TorsionIntegral.exists_gen_extend
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T03:38:05.553594+00:00
-- url     : https://prove2.me/submissions/74453e3c-0e94-4f63-ab1c-d6c93db1704d

import Mathlib
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_99.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsUniqueSamePt
import Definitions.hex_86.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsCompleteDvrFiniteSubalgebra
import Definitions.hex_88.hex_20.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorsionPointsIntegral
import Theorems.hex_36.hex_e9.Thm_GlobalTheory_TorsionIntegral_exists_gen_of_chart
import Theorems.hex_8d.hex_c3.Thm_GlobalTheory_TorsionIntegral_val_trans
import Theorems.hex_1a.hex_df.Thm_GlobalTheory_WeilCube_exists_gen_of_chart
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open GlobalTheory
open GlobalTheory.TorsionIntegral
variable {X Y Y' Z : Scheme.{0}} {L : LB X} {K K' : Type} [Fintype K] [Fintype K']
namespace GlobalTheory.TorsionIntegral
theorem _root_.solution (hL : L.IsLB) (φ : Z ⟶ Y) (z : Z) (ψ : K → (Y ⟶ X)) (ε : K → ℤ) {ψ' : K → (Z ⟶ X)}
    (hψ : ∀ k, ψ' k = φ ≫ ψ k) {J₀ : (Z ⟶ X) → L.ι} (hJ₀ : Good L z J₀)
    (h₀ : ∀ (q : Y ⟶ X) (y : Y), q y ∈ L.U (J₀ (φ ≫ q))) (t : LB.Gen (LB.LinComb L ψ' ε)) (ht : t.IsGen)
    (hv : val t (𝟙 Z) z J₀ ∈ (gm φ z ⊤).range) :
    ∃ t' : LB.Gen (LB.LinComb L ψ ε), t'.IsGen ∧ ∀ J, Good L z J → val t' φ z J = val t (𝟙 Z) z J := by
  obtain rfl : ψ' = fun k => φ ≫ ψ k := funext hψ
  obtain ⟨u, hu⟩ := hv
  obtain ⟨t', ht', hv'⟩ := exists_gen_of_chart hL ψ ε (fun k => J₀ (φ ≫ ψ k))
    (fun y => Set.mem_iInter.2 fun k => h₀ _ y) u
  refine ⟨t', ht', fun J hJ => (hv' _ φ z _ (hJ.mem ψ φ)).trans ?_⟩
  rw [hu]
  exact (val_trans φ z ψ ε hJ hJ₀ t ht).symm
end GlobalTheory.TorsionIntegral
