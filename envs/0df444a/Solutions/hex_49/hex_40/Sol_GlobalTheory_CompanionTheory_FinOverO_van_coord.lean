-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FinOverO.van_coord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T19:04:56.115791+00:00
-- url     : https://prove2.me/submissions/9c91e637-e4b8-46dc-acdf-d87d423440ef

import Mathlib
import Definitions.hex_37.hex_7c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_BasisB
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_9d.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsChartFromCoordinatesStatement
import Definitions.hex_58.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartIsGoodStatement
import Definitions.hex_c5.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartDividedPowersGradedConstantStatement
import Definitions.hex_14.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SheafFiltrationPropertyStatement
import Definitions.hex_47.hex_60.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechRefinementCohomologyBijectiveStatement
import Definitions.hex_3c.hex_37.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoordinatesRestrictAffineOpenStatement
import Definitions.hex_d9.hex_59.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteModulesSerreClassStatement
import Definitions.hex_d6.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StableFamilyPropertiesStatement
import Definitions.hex_94.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CapOAffine
import Theorems.hex_eb.hex_b4.Thm_GlobalTheory_CompanionTheory_FinOverO_dividedPowerFiltration_bot
import Theorems.hex_b3.hex_fd.Thm_GlobalTheory_CompanionTheory_CoordRes_main
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_7d.hex_dd.Thm_GlobalTheory_T_chart_divided_powers_graded_constant
import Theorems.hex_05.hex_e5.Thm_GlobalTheory_T_chart_is_good
import Theorems.hex_dd.hex_50.Thm_GlobalTheory_T_exists_chart_from_coordinates
import Theorems.hex_db.hex_c2.Thm_GlobalTheory_T_sheaf_filtration_property
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul



set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FinOverO
variable {O : Type} [CommRing O]
namespace GlobalTheory.CompanionTheory.FinOverO
theorem _root_.solution (hLoc : KH.LocGr) (hPoly : KH.PolyTf) (l s : ℕ) (hb : TFBase (dividedPowersBot O) l s) {X : Scheme.{0}}
    (q : X ⟶ Spec (CommRingCat.of O)) {W : X.Opens} {d : ℕ} (c : Coord q W d) (r : ℕ) (hr : r < s) (b : ℕ) (hne : b ≠ r) :
    Subsingleton (HU (sq (thFil (smFun X q) r) (thFil (smFun X q) ((r : ℤ) + 1)))
      (St (γ := dividedPowersBot O) (p := 0) (q := q) (κ := Ideal.Quotient.mk ⊥) (TF l s) {W}) b) := by
  obtain ⟨c', e, hTF, -, -, -⟩ := GlobalTheory.T.exists_chart_from_coordinates (dividedPowersBot O) l s hb q (Ideal.Quotient.mk ⊥) (fun _ => rfl) c
  have hg := GlobalTheory.T.chart_is_good c'
  let Q : ObjectProperty (Thick (nlFun (dividedPowersBot O) 0 X q (Ideal.Quotient.mk ⊥))) := St (TF l s) {W}
  have hQ : ∀ T, Q T → InU W T := fun T hT => by
    obtain ⟨_, V, hV, h⟩ := hT
    rw [Set.mem_singleton_iff.1 hV] at h
    exact h
  have hD : Q c'.D := ⟨hTF, W, rfl, c'.inV⟩
  obtain ⟨hpd, hgc⟩ := GlobalTheory.T.chart_divided_powers_graded_constant c' hg Q hQ hD
  obtain ⟨P, hP⟩ := hPoly (dividedPowersBot O) q (Ideal.Quotient.mk ⊥) l s {W}
  let E := c'.frame hg Q hQ hD
  let σ : ∀ T, E.D ⟶ T := fun T => (E.ne T).some
  have main := hLoc P (GlobalTheory.T.sheaf_filtration_property Q) E σ hgc (r : ℤ) (fun r' hr' => (hP r' (by omega)).1) b
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, r = b + k := ⟨r - b, by omega⟩
    have hk1 : 1 ≤ k := by omega
    have hall : ∀ z : CH.H (gr (sFil Q) (r : ℤ)) b, z = 0 := by
      intro z
      obtain ⟨x, hx, f, hf, rfl, hfs⟩ := (main.2 k (by push_cast; omega)).1 z
      have hx0 : ∀ I, x I = 0 := fun I => by
        have h2 : x I ∈ c'.D.pdPow ((k : ℤ).toNat) := hx I
        rw [Int.toNat_natCast] at h2
        rw [hpd k, dividedPowerFiltration_bot O hk1, Ideal.map_bot] at h2
        exact h2
      have f0 : f = 0 := funext fun s => Subtype.ext (by
        rw [hfs s]
        simp [hx0, Frame.form])
      subst f0
      exact Submodule.Quotient.mk_zero _
    exact ⟨fun y z => (hall y).trans (hall z).symm⟩
  · exact main.1 (by exact_mod_cast hgt)
end GlobalTheory.CompanionTheory.FinOverO
