-- Prove2me | solution 1 for GlobalTheory.CompHS.exists_resol_projSpace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:37:26.364483+00:00
-- url     : https://prove2.me/submissions/7ba3d243-c394-4b8d-8740-246d54fb6b5a

import Mathlib
import Definitions.hex_47.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AevalEqZeroOfMemConeIdeal
import Definitions.hex_42.hex_24.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsoOverOfIsOpenImmersion
import Definitions.hex_fb.hex_17.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsResolProjSpace
import Theorems.hex_16.hex_a5.Thm_GlobalTheory_Adelic_projSys_gen_mem
import Theorems.hex_e1.hex_2b.Thm_GlobalTheory_Adelic_projSys_isVariety
import Theorems.hex_0d.hex_67.Thm_GlobalTheory_ProjSpace_O1_isLB
import Theorems.hex_0e.hex_15.Thm_GlobalTheory_nonzeroLocus_secToPow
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
namespace GlobalTheory.CompHS
theorem _root_.solution (F : Type) [Field F] [NumberField F] {M : ℕ} (hM : 1 ≤ M) :
    ∃ (W₁ : Submodule F (H0 (PSpace.str F M) (lbZPow (ProjSpace.O1 F M) 1) ⊤))
      (W₂ : Submodule F (H0 (PSpace.str F M) (lbZPow (ProjSpace.O1 F M) 2) ⊤))
      (R : Resol (Common.powers (ProjSpace.O1_isLB F M)) (ProjSpace.chart F M (Fin.last M)) M W₁ W₂),
      nonzeroLocus R.Δ₁.t = R.opn ∧ nonzeroLocus R.Δ₂.t = R.opn ∧ R.opn ≠ ⊥ := by
  have hv := projSys.isVariety F M hM
  have : IsIntegral (PSpace F M) := hv.isIntegral
  have hg := projSys.gen_mem F M (Fin.last M)
  have e (n : ℕ) (hn : 1 ≤ n) := (nonzeroLocus_secToPow (ProjSpace.coord F M (Fin.last M)) hn).trans
    (ProjSpace.nonzeroLocus_coord F M (Fin.last M))
  let Δ (n : ℕ) (hn : 1 ≤ n) := Cartier.ofSec (Twist.isLB_lbZPow (ProjSpace.O1_isLB F M) n)
    (secToPow (ProjSpace.coord F M (Fin.last M)) n) ((e n hn).ge hg)
  exact ⟨_, _, ⟨Modif.refl hv.smooth hv.proj ((ProjSpace.chart F M _).isOpen.dense ⟨_, hg⟩),
    { Δ 1 le_rfl with cut := (baseIdeal_span _ _).symm.trans (Scheme.IdealSheafData.comap_id _).symm },
    { Δ 2 one_le_two with cut := (baseIdeal_span _ _).symm.trans (Scheme.IdealSheafData.comap_id _).symm }⟩,
    e 1 le_rfl, e 2 one_le_two, fun h => h.le hg⟩
end GlobalTheory.CompHS
