-- Prove2me | solution 1 for GlobalTheory.DualPull.exists_dual_pullback
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T10:03:44.28557+00:00
-- url     : https://prove2.me/submissions/0f85183d-9625-4873-9287-1df10cc7efea

import Mathlib
import Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsionFreeOfForallExists
import Definitions.hex_67.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDualPullback
import Theorems.hex_e3.hex_de.Thm_GlobalTheory_DualPull_dualApp_theta
import Theorems.hex_80.hex_7e.Thm_GlobalTheory_DualPull_theta_naturality
import Theorems.hex_df.hex_b7.Thm_GlobalTheory_DualPull_isIso_theta
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_43.hex_8b.Thm_GlobalTheory_VB_ActsThrough_dual
import Theorems.hex_e5.hex_db.Thm_GlobalTheory_VB_IsEquivariant_dual
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.VB
set_option autoImplicit false
noncomputable section
open GlobalTheory.LB (resG_resG resG_self homOfLinear)
open GlobalTheory.Twist (resM resM_resM resM_self resM_smul app_resM)
open GlobalTheory.QCoh (pullbackSections)
open GlobalTheory GlobalTheory.DualPull
variable {X Y : Scheme.{0}}
variable {P : Y.Modules} {T : Y.Opens}
variable (f : Y ⟶ X)
variable {F G : X.Modules} {V : X.Opens}
namespace GlobalTheory.DualPull
theorem _root_.solution : ∀ (X Y : Scheme.{0}) (f : Y ⟶ X), ∃ θ : ∀ F : X.Modules, (Scheme.Modules.pullback f).obj (dual F) ⟶ dual ((Scheme.Modules.pullback f).obj F), (∀ (F G : X.Modules) (φ : F ⟶ G), (Scheme.Modules.pullback f).map (dualMap φ) ≫ θ F = θ G ≫ dualMap ((Scheme.Modules.pullback f).map φ)) ∧ (∀ (F : X.Modules) (V : X.Opens) (T : Y.Opens) (e : T ≤ f ⁻¹ᵁ V) (l : Γ(dual F, V)) (s : Γ(F, V)), dualApp ((θ F).app T (GlobalTheory.QCoh.pullbackSections f (dual F) e l)) le_rfl (GlobalTheory.QCoh.pullbackSections f F e s) = f.appLE V T e (dualApp l le_rfl s)) ∧ ∀ (F : X.Modules) (r : ℕ), IsVB F r → IsIso (θ F) :=
  fun _ _ f => ⟨theta f, fun _ _ φ => theta_naturality f φ,
    fun _ _ _ e l s => dualApp_theta f l le_rfl e le_rfl e s, fun _ _ h => isIso_theta f h⟩
end GlobalTheory.DualPull
