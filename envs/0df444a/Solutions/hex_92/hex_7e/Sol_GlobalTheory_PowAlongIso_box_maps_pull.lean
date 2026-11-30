-- Prove2me | solution 1 for GlobalTheory.PowAlongIso.box_maps_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-25T14:53:13.916272+00:00
-- url     : https://prove2.me/submissions/3a7ba34d-a9a1-4664-a58f-9a75c92c94c0

import Mathlib
import Definitions.hex_72.hex_72.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SameUnifRefl
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_4d.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifPowOf3
import Definitions.hex_9e.hex_29.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_WeightedChartPullback_CancelSecAct
import Definitions.hex_21.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_UniformizationPowerGroup
import Theorems.hex_4f.hex_f9.Thm_GlobalTheory_PowAlongIso_gm_of_corr
import Theorems.hex_2f.hex_2f.Thm_GlobalTheory_PowAlongIso_box_maps_iff
import Theorems.hex_82.hex_d1.Thm_ReciprocityTheory_ChartRestriction_G_DVR_gm_linCombIso
import Theorems.hex_6a.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_DVR_mem_finf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PowAlongIso
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.TorsionFormCompare
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.DVR (bw gm_linCombIso mem_finf)
variable {X X' X'' Y Y' Y₀ Z : Scheme.{0}}
variable {M : LB X} {M' : LB X'} {M'' : LB X''} {j : ℕ} {pr : Fin j → (X' ⟶ X)}
namespace GlobalTheory.PowAlongIso
theorem _root_.solution (hM' : M'.IsLB) (w : LB.Iso M' (LB.LinComb M pr (fun _ => 1))) {K : Type} [Fintype K]
    {φ₁ : K → (Y ⟶ X')} {φ₂ : K → (Y' ⟶ X')} {φ : Fin j → K → (Y₀ ⟶ X)} {ε : K → ℤ} {ρ₁ : Fin j → (Y ⟶ Y₀)}
    {ρ₂ : Fin j → (Y' ⟶ Y₀)} {h : Y' ⟶ Y} (hφ : ∀ a, φ₂ a = h ≫ φ₁ a) (hρ : ∀ i, ρ₂ i = h ≫ ρ₁ i)
    (hψ₁ : ∀ i a, φ₁ a ≫ pr i = ρ₁ i ≫ φ i a) (hψ₂ : ∀ i a, φ₂ a ≫ pr i = ρ₂ i ≫ φ i a)
    {t₁ : LB.Gen (LB.LinComb M' φ₁ ε)} {t₂ : LB.Gen (LB.LinComb M' φ₂ ε)} (h₁ : t₁.IsGen) (h₂ : t₂.IsGen)
    (hc : LB.Gen.Corr M' _ _ _ _ t₂ (LB.pullGen M' φ₁ ε t₁ h)) (t : ∀ i, LB.Gen (LB.LinComb M (φ i) ε))
    (H : LB.Gen.Maps (LB.linCombIso w φ₁ ε) t₁
      (GeneratorPullback.boxGen M pr φ₁ ε (fun i => GeneratorPullback.pullAlong M (pr i) (ρ₁ i) (φ i) ε φ₁ (hψ₁ i) (t i)))) :
    LB.Gen.Maps (LB.linCombIso w φ₂ ε) t₂
      (GeneratorPullback.boxGen M pr φ₂ ε (fun i => GeneratorPullback.pullAlong M (pr i) (ρ₂ i) (φ i) ε φ₂ (hψ₂ i) (t i))) := by
  rw [box_maps_iff] at H ⊢
  intro Z r z jN jM hm
  rw [gm_of_corr hM' hφ h₁ h₂ hc r z hm.2]
  obtain rfl : φ₂ = fun k => h ≫ φ₁ k := funext hφ
  have := H Z (r ≫ h) z jN jM ⟨Set.mem_iInter.2 fun k => Set.mem_iInter.1 hm.1 k,
    Set.mem_iInter.2 fun k => Set.mem_iInter.1 hm.2 k⟩
  simpa only [hρ, Category.assoc] using this
end GlobalTheory.PowAlongIso
