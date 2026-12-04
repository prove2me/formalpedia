-- Prove2me | solution 1 for GlobalTheory.ZM.ProjCoord.exists_two_points
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T09:47:56.128326+00:00
-- url     : https://prove2.me/submissions/9f46da82-56a9-446b-b486-9211934ae1b8

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_e4.hex_05.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_ExistsTwoPoints
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_5b.hex_0c.Thm_GlobalTheory_ProjSpace_ptEquiv_mk
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.ProjSpace.ptEquiv_mk
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MvPolynomial TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ProjSpace GlobalTheory.QCoh.Qcqs GlobalTheory.Cartier GlobalTheory.ProjFrac
noncomputable section
open GlobalTheory GlobalTheory.ZM GlobalTheory.ZM.ProjCoord
variable {R : Type} [CommRing R] {N : ℕ} {A : Type} [CommRing A] {Y : Scheme.{0}}
namespace GlobalTheory.ZM.ProjCoord
theorem _root_.solution {g n N' M : ℕ} (e : Ix g (N' ^ 2) ≃ Fin (M + 1)) (a : Ix g (N' ^ 2)) (ha : a ≠ 0) :
    ∃ x y : Sp ℚ ⟶ (mmBot ℚ g n N' e).MM, x ≠ y := by
  classical
  have hin : ∀ v : Ix g (N' ^ 2) → ℚ, (∀ i, v i ≠ 0) → InMM n N' ⊥ (RingHom.id ℚ) v := fun v hv =>
    ⟨fun F hF => by rw [Ideal.mem_bot.1 hF, eval₂_zero], fun q hq b => ⟨0, fun hm =>
      hq.ne_top (Ideal.eq_top_of_isUnit_mem _ hm (hv _).isUnit)⟩⟩
  obtain ⟨x, hx, -⟩ := (mmBot ℚ g n N' e).pts ℚ _ _ (hin (fun _ => 1) fun _ => one_ne_zero)
  obtain ⟨y, hy, -⟩ := (mmBot ℚ g n N' e).pts ℚ _ _ (hin (fun i => if i = 0 then 2 else 1) fun i => by split_ifs <;> norm_num)
  refine ⟨x, y, ?_⟩
  rintro rfl
  obtain ⟨h1, e1⟩ := (secCoord_iff e _ (RingHom.id ℚ) x ((Category.assoc _ _ _).trans hx.1) _).1 hx.2
  obtain ⟨h2, e2⟩ := (secCoord_iff e _ (RingHom.id ℚ) x ((Category.assoc _ _ _).trans hy.1) _).1 hy.2
  obtain ⟨u, hu⟩ := (pt_eq_pt_iff _ h1 h2).1 (e1.symm.trans e2)
  have a0 := congrFun hu (e 0)
  have a1 := congrFun hu (e a)
  simp [ha, Units.smul_def] at a0 a1
  rw [← a1] at a0
  norm_num at a0
end GlobalTheory.ZM.ProjCoord
