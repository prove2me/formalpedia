-- Prove2me | solution 1 for GlobalTheory.OmegaGlobal.toOmega_bijective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T06:02:46.697669+00:00
-- url     : https://prove2.me/submissions/2a632bfe-f20b-40d9-8935-6f29cfbf278c

import Mathlib
import Definitions.hex_95.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsIsoQuotToImOmegaLieOfSplit
import Definitions.hex_e6.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsoToBidualOfLocalFrames
import Theorems.hex_23.hex_be.Thm_GlobalTheory_OmegaGlobal_isIso_toBidual_of_local_frames
import Theorems.hex_33.hex_82.Thm_GlobalTheory_OmegaGlobal_isQuasicoherent_of_frames
import Theorems.hex_f7.hex_85.Thm_GlobalTheory_OmegaGlobal_dualApp_top_bijective
import Theorems.hex_52.hex_d0.Thm_GlobalTheory_OmegaGlobal_fst_mul
import Theorems.hex_9a.hex_16.Thm_GlobalTheory_OmegaGlobal_fst_scale
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_0b.hex_75.Thm_GlobalTheory_LieVB_IsEigenProj_dual
import Theorems.hex_53.hex_8f.Thm_GlobalTheory_LieVB_exists_isFrame_omega
import Theorems.hex_88.hex_a5.Thm_GlobalTheory_LieVB_toOmega_apply
import Theorems.hex_5d.hex_0c.Thm_GlobalTheory_SS_Model_le_refl
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_43.hex_8b.Thm_GlobalTheory_VB_ActsThrough_dual
import Theorems.hex_66.hex_3a.Thm_GlobalTheory_VB_IsCohSub_comp
import Theorems.hex_e5.hex_db.Thm_GlobalTheory_VB_IsEquivariant_dual
import Theorems.hex_0b.hex_16.Thm_GlobalTheory_VB_IsVB_isIso_toBidual_of_local_frames
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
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
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory TopologicalSpace Opposite
  CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Pdiv GlobalTheory.LieVB
open GlobalTheory.VB
open GlobalTheory.Twist (resM resM_self app_resM)
open GlobalTheory.QCoh (appLinear freeModule)
open GlobalTheory GlobalTheory.OmegaGlobal
variable {O : Type} [CommRing O] {G : Over (Sp O)} [GrpObj G]
namespace GlobalTheory.OmegaGlobal
theorem _root_.solution (O : Type) [CommRing O] (G : Over (Sp O)) [GrpObj G]
    [QuasiSeparated G.hom] [Smooth G.hom]
    (ht : Function.Bijective (tangent : LieG G → Γ(Lie G, ⊤))) :
    Function.Bijective (toOmega G) := by
  have h₁ := isIso_toBidual_of_local_frames (exists_isFrame_omega G)
  have h₂ : (Lie G).IsQuasicoherent := isQuasicoherent_of_frames fun x =>
    have ⟨U, n, _, hx, he⟩ := exists_isFrame_omega G x
    ⟨U, n, _, hx, he.dual⟩
  have h₃ := (dualApp_top_bijective (Lie G)).comp
    (ConcreteCategory.bijective_of_isIso ((cartierDualToBidual (LieVB.omega G)).app ⊤))
  have key (w : Γ(LieVB.omega G, ⊤)) (l : Γ(Lie G, ⊤)) :
      dualApp ((cartierDualToBidual (LieVB.omega G)).app ⊤ w) (le_refl ⊤) l = dualApp l le_top w := by
    rw [dualSheafSectionApply_toBidual, resM_self]
  have hc := ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of O)).hom
  have hc' := ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of O)).inv
  constructor
  · intro w w' e
    refine h₃.1 (LinearMap.ext fun l => ?_)
    obtain ⟨x, rfl⟩ := ht.2 l
    exact (key w _).trans ((hc.1 congr(($e).1 x)).trans (key w' _).symm)
  · rintro ⟨f, hf₁, hf₂⟩
    let t := Equiv.ofBijective _ ht
    have ht' (x : LieG G) : t.symm (tangent x) = x := t.symm_apply_apply x
    let g : Γ(Lie G, ⊤) →ₗ[Γ(Sp O, ⊤)] Γ(Sp O, ⊤) :=
      { toFun := fun l => cst O (f (t.symm l))
        map_add' := fun l l' => by
          obtain ⟨x, rfl⟩ := ht.2 l
          obtain ⟨y, rfl⟩ := ht.2 l'
          rw [← tangent_mul x y (fst_mul x y), ht' x, ht' y, ← map_add, ← hf₁ x y (fst_mul x y)]
          exact congrArg (fun y => cst O (f y)) (ht' _)
        map_smul' := fun a l => by
          obtain ⟨x, rfl⟩ := ht.2 l
          obtain ⟨a, rfl⟩ : ∃ b, cst O b = a := hc'.2 a
          rw [← tangent_scale a x (fst_scale a x), ht' x, RingHom.id_apply, smul_eq_mul, ← map_mul,
            ← hf₂ a x (fst_scale a x)]
          exact congrArg (fun y => cst O (f y)) (ht' _) }
    obtain ⟨w, hw⟩ := h₃.2 g
    refine ⟨w, Subtype.ext (funext fun x => ?_)⟩
    have e : dualApp (tangent x) le_top w = cst O (f x) :=
      (key w _).symm.trans (congr($hw (tangent x)).trans (congrArg (fun y => cst O (f y)) (ht' x)))
    rw [toOmega_apply, e]
    exact Iso.inv_hom_id_apply _ _
end GlobalTheory.OmegaGlobal
