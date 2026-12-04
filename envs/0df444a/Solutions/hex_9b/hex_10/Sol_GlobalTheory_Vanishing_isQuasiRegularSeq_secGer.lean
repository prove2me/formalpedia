-- Prove2me | solution 1 for GlobalTheory.Vanishing.isQuasiRegularSeq_secGer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T08:36:32.29048+00:00
-- url     : https://prove2.me/submissions/36c29398-5459-4901-a58c-11129c686fe9

import Mathlib
import Definitions.hex_3d.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ChainRuleAndJacobianCriterion
import Definitions.hex_27.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CommGroupMulMulEqMulInvMulMulMul
import Definitions.hex_ce.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsQuasiRegularSeqOfIsFreeGen
import Theorems.hex_e8.hex_cb.Thm_GlobalTheory_Vanishing_exists_affine
import Theorems.hex_4f.hex_83.Thm_GlobalTheory_Vanishing_isUnit_ger_jacFun
import Theorems.hex_be.hex_e2.Thm_GlobalTheory_Vanishing_isQuasiRegularSeq_of_isFreeGen
import Theorems.hex_fb.hex_db.Thm_GlobalTheory_Adelic_ideal_cutIdeal
import Theorems.hex_82.hex_94.Thm_GlobalTheory_Adelic_mem_support_cutIdeal
import Theorems.hex_c0.hex_40.Thm_GlobalTheory_CanonLB_isUnit_jacobian_iff
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_6d.hex_d5.Thm_GlobalTheory_IsQuasiRegularSeq_of_isLocalization
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_f5.hex_4a.Thm_ReciprocityTheory_AnForm_R_ds_stalkId_eq_map
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_a8.hex_4d.Thm_ReciprocityTheory_AnForm_R_mem_support_iff_stalkId
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart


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
open GlobalTheory GlobalTheory.Vanishing
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open ReciprocityTheory.AnForm.R (ds_stalkId_eq_map mem_support_iff_stalkId)
open ReciprocityTheory.AnForm.R.FinalTheorems (stalkId)
open GlobalTheory.LB GlobalTheory.CechPic GlobalTheory.TangentOrigin
open GlobalTheory.TopForm (le_preimage_inf)
open GlobalTheory.Adelic (cutIdeal ideal_cutIdeal mem_support_cutIdeal)
open H0
variable {k : Type} [CommRing k] {Y T : Scheme.{0}}
variable (I : Y.IdealSheafData)
variable {L : LB Y} (hL : L.IsLB) {ι : Type} (s : ι → L.Sec)
variable {p : Y ⟶ Sp k}
variable {D : ℕ} [SmoothOfRelativeDimension D p] (K : CanonLB p D) (s : Fin D → L.Sec)
omit K
namespace GlobalTheory.Vanishing
theorem _root_.solution (h : FormallyUnramified ((cutIdeal hL s).subschemeι ≫ p)) {y : Y}
    (hy : y ∈ (cutIdeal hL s).support) (j : L.ι) (hj : y ∈ L.U j) :
    IsQuasiRegularSeq (Y.presheaf.stalk y) (secGer s j y hj) := by
  let K := CanonLB.all p D
  obtain ⟨i, hi⟩ := exists_chart K.isLB y
  have hb : y ∈ Y.basicOpen (K.jacFun s i j) :=
    (Y.mem_basicOpen _ y (memInf hi hj)).2 (isUnit_ger_jacFun hL K s h hy i j _)
  obtain ⟨⟨V, hV⟩, hx, hle⟩ := exists_affine hb
  have h := HasRingHomProperty.appLE (@SmoothOfRelativeDimension D) p ‹_›
    ⟨⊤, isAffineOpen_top _⟩ ⟨V, hV⟩ le_top
  obtain ⟨σ, hs, h⟩ := (RingHom.locally_iff_isLocalization
    RingHom.isStandardSmoothOfRelativeDimension_respectsIso _).1 h
  obtain ⟨t, hxt⟩ : ∃ t : (σ : Set Γ(Y, V)), y ∈ Y.basicOpen (t : Γ(Y, V)) :=
    Opens.mem_iSup.1 (((IsAffineOpen.iSup_basicOpen_eq_self_iff hV).2 hs).ge hx)
  have := IsAffineOpen.isLocalization_basicOpen hV (t : Γ(Y, V))
  have h₁ := RingHom.isStandardSmoothOfRelativeDimension_respectsIso.2 _
    (Scheme.ΓSpecIso (CommRingCat.of k)).symm.commRingCatIsoToRingEquiv
    (h t t.2 Γ(Y, Y.basicOpen (t : Γ(Y, V))))
  have h₂ : (algX p (Y.basicOpen (t : Γ(Y, V)))).IsStandardSmoothOfRelativeDimension D := by
    rw [← TopForm.resG_comp_algX p (Y.basicOpen_le (t : Γ(Y, V)))]
    exact h₁
  have hW := IsAffineOpen.basicOpen hV (t : Γ(Y, V))
  have l₁ := (Y.basicOpen_le (t : Γ(Y, V))).trans hle
  have l₂ := l₁.trans (Y.basicOpen_le _)
  have hu : IsUnit (resG Y l₂ (K.jacFun s i j)) :=
    resG_resG (Y.basicOpen_le _) l₁ (K.jacFun s i j) ▸
      (Y.toRingedSpace.isUnit_res_basicOpen (K.jacFun s i j)).map (resG Y l₁)
  rw [K.resG_jacFun, K.isUnit_jacobian_iff i hW] at hu
  let := TopCat.Presheaf.algebra_section_stalk Y.presheaf (⟨y, hxt⟩ : Y.basicOpen (t : Γ(Y, V)))
  have := hW.isLocalization_stalk ⟨y, hxt⟩
  have hq := (isQuasiRegularSeq_of_isFreeGen h₂ _ hu.gen).of_isLocalization (Y.presheaf.stalk y)
    (hW.primeIdealOf ⟨y, hxt⟩).asIdeal.primeCompl
  exact (congrArg _ (funext fun a => ger_resG (l₂.trans inf_le_right) y hxt _)).mp hq
end GlobalTheory.Vanishing
