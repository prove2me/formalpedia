-- Prove2me | solution 1 for P2M_ChowFormHeightComparison__CF_P_germ_algX_175cc67bda7c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T20:42:38.748567+00:00
-- url     : https://prove2.me/submissions/b1ca4b81-7ab0-467d-8d32-5f6ff5f788e2

import Definitions.hex_fb.hex_4f.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_GenIdeal
import Definitions.hex_80.hex_5d.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_MemMinimalPrimesIff
import Definitions.hex_b7.hex_52.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_SpecializesIff
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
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
open CategoryTheory AlgebraicGeometry NumberField MvPolynomial IsDedekindDomain TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory GlobalTheory.Points GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.Cartier
open GroundTheory.Heights₂.Heights (IsProjPrime IsHomogIdeal relComps localMult)
open ChowFormHeightComparison₂ ChowFormHeightComparison₂.CF ChowFormHeightComparison₂.CF.P
open ChowFormHeightComparison₂.CF.A
variable {R : Type} [CommRing R] {Z : Scheme.{0}} {B : LB Z} {m : ℕ} {p : Z ⟶ Sp R} {s : Fin m → B.Sec}
variable {k : Fin m} {t : Fin m → Γ(Z, nonzeroLocus (s k))}
namespace ChowFormHeightComparison₂.CF.P
theorem _root_.solution {U W : Z.Opens} {z : Z} (hU : z ∈ U) (hW : z ∈ W) (r : R) :
    (Z.presheaf.germ _ z hU).hom (algX p U r) = (Z.presheaf.germ _ z hW).hom (algX p W r) := by
  have hUW : z ∈ U ⊓ W := ⟨hU, hW⟩
  have e1 : algX p (U ⊓ W) r = resG Z (inf_le_left : U ⊓ W ≤ U) (algX p U r) := by
    rw [← GlobalTheory.TopForm.resG_comp_algX p (inf_le_left : U ⊓ W ≤ U)]
    rfl
  have e2 : algX p (U ⊓ W) r = resG Z (inf_le_right : U ⊓ W ≤ W) (algX p W r) := by
    rw [← GlobalTheory.TopForm.resG_comp_algX p (inf_le_right : U ⊓ W ≤ W)]
    rfl
  have g1 := congrArg (Z.presheaf.germ _ z hUW).hom e1
  have g2 := congrArg (Z.presheaf.germ _ z hUW).hom e2
  have r1 := Z.presheaf.germ_res_apply (homOfLE (inf_le_left : U ⊓ W ≤ U)) z hUW (algX p U r)
  have r2 := Z.presheaf.germ_res_apply (homOfLE (inf_le_right : U ⊓ W ≤ W)) z hUW (algX p W r)
  exact r1.symm.trans ((g1.symm.trans g2).trans r2)
end ChowFormHeightComparison₂.CF.P
