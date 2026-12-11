-- Prove2me | solution 1 for GlobalTheory.CechInv.axis_coboundary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T17:49:07.431502+00:00
-- url     : https://prove2.me/submissions/21d9dab4-f34b-4dd4-9b01-28e6d5f4a36e

import Mathlib
import Definitions.hex_75.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualMapCompDualMap
import Definitions.hex_91.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsAffineOpenInfOfIsSeparated
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_c5.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivativeCechCocycleInvariantVectorFieldIsCobou
import Theorems.hex_05.hex_92.Thm_GlobalTheory_CechInv_valR_sub
import Theorems.hex_3a.hex_b3.Thm_GlobalTheory_CechInv_cocycle_at
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_80.hex_1f.Thm_GlobalTheory_AnalyticHom_le_preimage_mono
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_27.hex_3e.Thm_GlobalTheory_FlagMod_le_preimage_comp
import Theorems.hex_09.hex_92.Thm_GlobalTheory_FormalCocycle_cocycle_at
import Theorems.hex_ea.hex_f2.Thm_GlobalTheory_HolHom_valR_appLE
import Theorems.hex_5e.hex_74.Thm_GlobalTheory_HolHom_valR_res
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_67.hex_65.Thm_GlobalTheory_SecAff_cocycle_at
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_31.hex_97.Thm_GlobalTheory_UnifDifferential_le_preimage_comp
import Theorems.hex_97.hex_fb.Thm_GlobalTheory_ZH_CrdCalc_valR_res
import Theorems.hex_ab.hex_90.Thm_GlobalTheory_ZH_CrdMove_valR_appLE
import Theorems.hex_9f.hex_76.Thm_GlobalTheory_ZH_FormCount_valR_appLE
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.CechKS
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CechInv
variable {K : Type} [Field K] {A : Over (Sp K)} {J : Type}
variable [GrpObj A]
omit [GrpObj A]
namespace GlobalTheory.CechInv
theorem _root_.solution {I : Type} (V : J → A.left.Opens) (φ : ∀ a b, Γ(A.left, V a ⊓ V b))
    (hφ : ∀ (a b c : J) (P : GPt A), P.In (V a) → P.In (V b) → P.In (V c) →
      valR P.x _ (φ a b) + valR P.x _ (φ b c) = valR P.x _ (φ a c))
    (e : A.left ⟶ A.left) (c₀ : J) (he : ⊤ ≤ e ⁻¹ᵁ V c₀) (W : I → A.left.Opens) (p q r : I → J)
    (hp : ∀ t, W t ≤ V (p t)) (hq : ∀ t, W t ≤ V (q t)) (hr : ∀ t, W t ≤ e ⁻¹ᵁ V (r t)) :
    ∃ ψ : ∀ t, Γ(A.left, W t), ∀ (t t' : I) (C : Type) [CommRing C] (x : Sp C ⟶ A.left), ⊤ ≤ x ⁻¹ᵁ W t →
      ⊤ ≤ x ⁻¹ᵁ W t' → valR x _ (φ (p t) (p t')) - valR x _ (φ (q t) (q t')) - valR (x ≫ e) _ (φ (r t) (r t')) =
        valR x _ (ψ t) - valR x _ (ψ t') := by
  have h1 : ∀ t, W t ≤ V (p t) ⊓ V (q t) := fun t ↦ le_inf (hp t) (hq t)
  have h2 : ∀ t, W t ≤ e ⁻¹ᵁ (V (r t) ⊓ V c₀) := fun t _ h ↦ ⟨hr t h, he trivial⟩
  refine ⟨fun t ↦ (A.left.presheaf.map (homOfLE (h1 t)).op).hom (φ (p t) (q t)) -
    (e.appLE _ _ (h2 t)).hom (φ (r t) c₀), fun t t' C _ x ht ht' ↦ ?_⟩
  rw [valR_sub _ _ ht, valR_sub _ _ ht', GlobalTheory.Points.valR_res _ _ ht, GlobalTheory.Points.valR_res _ _ ht',
    GlobalTheory.Points.valR_appLE _ _ _ ht, GlobalTheory.Points.valR_appLE _ _ _ ht']
  have e1 := cocycle_at hφ x (GlobalTheory.Points.le_preimage_mono x (hp t) ht)
    (GlobalTheory.Points.le_preimage_mono x (hp t') ht') (GlobalTheory.Points.le_preimage_mono x (hq t') ht')
  have e2 := cocycle_at hφ x (GlobalTheory.Points.le_preimage_mono x (hp t) ht)
    (GlobalTheory.Points.le_preimage_mono x (hq t) ht) (GlobalTheory.Points.le_preimage_mono x (hq t') ht')
  have e3 := cocycle_at hφ (x ≫ e) (GlobalTheory.Points.le_preimage_comp x e (hr t) ht)
    (GlobalTheory.Points.le_preimage_comp x e (hr t') ht') (GlobalTheory.Points.le_preimage_comp x e he (GlobalTheory.Points.le_preimage_top x))
  linear_combination e1 - e2 - e3
end GlobalTheory.CechInv
