-- Prove2me | solution 1 for GlobalTheory.FrameGen.rel_one_of_lin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T05:29:02.925339+00:00
-- url     : https://prove2.me/submissions/3854844c-b760-4544-87f3-84c9d08906e1

import Mathlib
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_cc.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGenOfFrames
import Theorems.hex_31.hex_a7.Thm_GlobalTheory_FrameGen_lin_all
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_df.hex_e6.Thm_GlobalTheory_FrameGen_Rel_refl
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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.LN
noncomputable section
open GlobalTheory GlobalTheory.FrameGen
variable {Z : Scheme.{0}} (G : Over Z) (L : LB G.left) (N : ℕ)
variable {G L N}
variable {T T' T₁ T₂ T₃ : Over Z} {m n l : ℕ} {h₁ : T ⟶ T₁} {a : Fin m → LB.Sec (LPow G L (N : ℤ) T₁)} {h₂ : T ⟶ T₂}
  {b : Fin n → LB.Sec (LPow G L (N : ℤ) T₂)} {h₃ : T ⟶ T₃} {c : Fin l → LB.Sec (LPow G L (N : ℤ) T₃)}
namespace GlobalTheory.FrameGen
theorem _root_.solution (hL : L.IsLB) {b : Fin m → LB.Sec (LPow G L (N : ℤ) T₂)}
    (H : ∀ k, ∃ t, Lin G L N h₁ (fun _ : Fin 1 => a k) (fun _ => 1) t ∧ Lin G L N h₂ (fun _ : Fin 1 => b k) (fun _ => 1) t) :
    Rel G L N h₁ a h₂ b 1 ∧ Rel G L N h₂ b h₁ a 1 := by
  have key : ∀ (k : Fin m) (Y : Scheme.{0}) (r : Y ⟶ (T ⊗ G).left) (z : Y) (J), Good L z J →
      sv G L N (a k) (r ≫ (h₁ ▷ G).left) z J = sv G L N (b k) (r ≫ (h₂ ▷ G).left) z J := fun k Y r z J hJ => by
    obtain ⟨t, t₁, t₂⟩ := H k
    have e₁ := lin_all hL t₁ r z hJ
    have e₂ := lin_all hL t₂ r z hJ
    rw [Fin.sum_univ_one, map_one, _root_.one_mul] at e₁ e₂
    exact e₁.symm.trans e₂
  exact ⟨fun k Y r z J hJ => (key k Y r z J hJ).trans (Rel.refl k Y r z J hJ),
    fun k Y r z J hJ => (key k Y r z J hJ).symm.trans (Rel.refl k Y r z J hJ)⟩
end GlobalTheory.FrameGen
