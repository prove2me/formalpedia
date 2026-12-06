-- Prove2me | solution 1 for GlobalTheory.CompHS.Resol.germ_adjEquiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T18:46:53.354731+00:00
-- url     : https://prove2.me/submissions/82208c37-714d-4cfa-ade4-5bb0322eb71e

import Mathlib
import Definitions.hex_47.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AevalEqZeroOfMemConeIdeal
import Definitions.hex_42.hex_24.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsoOverOfIsOpenImmersion
import Definitions.hex_fb.hex_17.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsResolProjSpace
import Theorems.hex_4b.hex_e8.Thm_GlobalTheory_CompHS_Resol_mulPole_adjEquiv
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_be.hex_1c.Thm_GlobalTheory_CompHS_Cartier_germ_pow
import Theorems.hex_96.hex_b7.Thm_GlobalTheory_HilbertSamuel_Data_MulStable_mem
import Theorems.hex_19.hex_aa.Thm_GlobalTheory_IsBig_tens
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e7.hex_d0.Thm_P2M_UpperTheory_Reformulated_B_Qe3b_measurePreserving_swapPi__572dad87e320
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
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
open GlobalTheory GlobalTheory.CompHS
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.LB GlobalTheory.CechPic GlobalTheory.TangentOrigin GlobalTheory.Vanishing GlobalTheory.Vanishing.H0 GlobalTheory.HermTools GlobalTheory.ChowHt
open GlobalTheory.Adelic GlobalTheory.HilbertSamuel
open scoped Matrix ComplexOrder
variable {F : Type} [Field F] [NumberField F]
variable {Y : Scheme.{0}} {p : Y ⟶ Sp F} {Λ : Type} [AddCommGroup Λ] {B : Λ → LB Y}
open GlobalTheory.CompHS.Resol
variable {C : Common B} {U : Y.Opens} {D : ℕ} {a₁ a₂ : Λ} {W₁ : Submodule F (H0 p (B a₁) ⊤)}
  {W₂ : Submodule F (H0 p (B a₂) ⊤)} (R : Resol C U D W₁ W₂)
variable {κ : Λ} (ω : H0 R.str (LB.div R.K.bundle (R.pb κ)) R.off)
namespace GlobalTheory.CompHS.Resol
theorem _root_.solution (hω : NowhereZero ω) (h₁ : NoBase (C.isLB a₁) W₁ U) (j : ℕ) {s : Λ}
    (h : κ + (a₂ + D • a₁ + j • a₁) = s) (m : H0 R.str (R.pb s) R.off) (t : R.K.bundle.ι × C.J × R.Δ₁.P.ι) (z : R.X)
    (hz : z ∈ R.off) (hP : z ∈ R.Δ₁.P.U t.2.2) (ha : z ∈ (R.adj j).U (R.adjIdx j t))
    (hω' : z ∈ (LB.div R.K.bundle (R.pb κ)).U (t.1, R.com.idx κ t.2.1)) (hs : z ∈ (R.pb s).U (R.com.idx s t.2.1)) :
    ger z hP (R.Δ₁.t.f t.2.2) ^ j * germ (R.adjIdx j t) z hz ha (R.adjEquiv ω hω h₁ j h m) =
      germ (B := LB.div R.K.bundle (R.pb κ)) (t.1, R.com.idx κ t.2.1) z hz hω' ω * germ (R.com.idx s t.2.1) z hz hs m := by
  have hc : z ∈ (tens R.K.bundle (R.pb (a₂ + D • a₁ + j • a₁))).U (t.1, R.com.idx _ t.2.1) :=
    ⟨hω'.1, (R.com.mem _ _ _).2 ((R.com.mem _ _ _).1 hs)⟩
  rw [← R.Δ₁.germ_pow R.str j _ z hz hP (mem_zpow_U.2 hP)]
  exact ((R.com.poleChart R.K.isLB R.Δ₁.isLB rfl).germ_mul _ _ t z hz _ ha hc).symm.trans
    ((congrArg _ (R.mulPole_adjEquiv ω hω h₁ j h m)).trans
      ((R.com.canChart R.K.isLB h).germ_mul _ _ (t.1, t.2.1) z hz hω' hs hc))
end GlobalTheory.CompHS.Resol
