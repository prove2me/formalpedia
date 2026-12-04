-- Prove2me | solution 1 for GlobalTheory.TateCharPoly.IsCharPoly.eq_of_id
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T06:06:27.631731+00:00
-- url     : https://prove2.me/submissions/09486b90-0232-463e-b653-6f3e66a9afcd

import Mathlib
import Definitions.hex_3e.hex_65.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_RosatiNormLEOfStarNormLE
import Definitions.hex_7f.hex_99.Def_Development_AbelianVarietyTheory_PublishedTheorems_RosatiTraces_TateCharPolyStIffIsCharPoly
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_c5.hex_96.Thm_GlobalTheory_ThetaDetCompare_int_eq_of_frames
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.TateCharPoly
open ThetaDetCompare ThetaCoord
variable {K : Type} [Field K] {P : PolAV (Sp K)}
variable [IsAlgClosed K]
namespace GlobalTheory.TateCharPoly
namespace IsCharPoly
theorem _root_.solution (hL : Laws) {χ : Polynomial ℤ} (h : IsCharPoly P (𝟙 _) χ) :
    χ = (Polynomial.X - 1) ^ (2 * P.g) :=
  Polynomial.ext fun n => int_eq_of_frames hL P fun l r hl hK y hy => by
    have : NeZero (l ^ r) := ⟨pow_ne_zero _ hl.ne_zero⟩
    have h₁ := h l r hl hK y hy 1 (repRing (endAct P) hy.1).one_mem
    have h₂ : (1 : Matrix (Fin (2 * P.g)) (Fin (2 * P.g)) (ZMod (l ^ r))).charpoly =
        ((Polynomial.X - 1) ^ (2 * P.g) : Polynomial ℤ).map (Int.castRingHom (ZMod (l ^ r))) := by
      simp [Matrix.charpoly_one]
    simpa only [Polynomial.coeff_map, eq_intCast] using congrArg (·.coeff n) (h₁.symm.trans h₂)
end IsCharPoly
end GlobalTheory.TateCharPoly
