-- Prove2me | solution 1 for GlobalTheory.ArcLie.exists_frac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:55:35.456723+00:00
-- url     : https://prove2.me/submissions/55d76f29-3afc-40da-b6ed-d1bee2c8fb1b

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_ca.hex_23.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_EqZeroOfForallExistsLsumETwoPi
import Definitions.hex_99.hex_36.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HolomorphicHomDetermined
import Definitions.hex_9a.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_DerivativeAlongTangentCombinationModuli
import Definitions.hex_33.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsDerivAt0OfIsPullback
import Definitions.hex_90.hex_08.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FrameMatrixHasSum
import Theorems.hex_d3.hex_eb.Thm_GlobalTheory_ArcLie_le_basicOpen_iff_isUnit
import Theorems.hex_ae.hex_62.Thm_GlobalTheory_HolHom_valR_comp
import Theorems.hex_5e.hex_74.Thm_GlobalTheory_HolHom_valR_res
import Theorems.hex_40.hex_39.Thm_GlobalTheory_HolHom_valR_spMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArcLie
open AlgebraicGeometry CategoryTheory Limits ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.HolHom
variable {A : Type} [CommRing A] {X : Scheme.{0}}
namespace GlobalTheory.ArcLie
theorem _root_.solution (W : Sp A ⟶ X) (V : X.Opens) (f : Γ(X, V)) {K : Type} [Field K] (φ : A →+* K)
    (h : ⊤ ≤ (spMap φ ≫ W) ⁻¹ᵁ V) : ∃ H r : A, φ H ≠ 0 ∧ ∀ (B : Type) [CommRing B] (ψ : A →+* B), IsUnit (ψ H) →
      ⊤ ≤ (spMap ψ ≫ W) ⁻¹ᵁ V ∧ valR (spMap ψ ≫ W) V f * ψ H = ψ r := by
  have hP := isAffineOpen_top (Sp A)
  obtain ⟨s, hsU, hs₀⟩ := hP.exists_basicOpen_le (V := W ⁻¹ᵁ V)
    ⟨spMap φ (default : PrimeSpectrum K), h (x := (default : PrimeSpectrum K)) trivial⟩ trivial
  have hv : ∀ (B : Type) [CommRing B] (ψ : A →+* B) (g : Γ(Sp A, ⊤)), valR (spMap ψ) ⊤ g = ψ (valR (𝟙 _) ⊤ g) := by
    intro B _ ψ g
    rw [← valR_spMap ψ (𝟙 _) ⊤ le_top, Category.comp_id]
  have hs : IsUnit (φ (valR (𝟙 _) ⊤ s)) := by
    rw [← hv, ← le_basicOpen_iff_isUnit _ le_top]
    intro q _
    obtain rfl : q = (default : PrimeSpectrum K) := Subsingleton.elim (α := PrimeSpectrum K) _ _
    exact hs₀
  obtain ⟨n, g, hg⟩ := exists_eq_pow_mul_of_isAffineOpen (Sp A) ⊤ hP s
    (((Sp A).presheaf.map (homOfLE hsU).op).hom ((W.app V).hom f))
  refine ⟨valR (𝟙 _) ⊤ s ^ (n + 1), valR (𝟙 _) ⊤ g * valR (𝟙 _) ⊤ s, ?_, fun B _ ψ hu => ?_⟩
  · rw [map_pow]
    exact (hs.pow _).ne_zero
  rw [map_pow, isUnit_pow_succ_iff, ← hv, ← le_basicOpen_iff_isUnit _ le_top] at hu
  refine ⟨le_trans hu ((spMap ψ).preimage_mono hsU), ?_⟩
  have h1 := valR_res (spMap ψ) ((Sp A).basicOpen_le s) g hu
  have h2 := valR_res (spMap ψ) ((Sp A).basicOpen_le s) s hu
  have h3 := valR_res (spMap ψ) hsU ((W.app V).hom f) hu
  have hg' : ((Sp A).presheaf.map (homOfLE ((Sp A).basicOpen_le s)).op).hom g =
      ((Sp A).presheaf.map (homOfLE ((Sp A).basicOpen_le s)).op).hom s ^ n *
        ((Sp A).presheaf.map (homOfLE hsU).op).hom ((W.app V).hom f) := hg
  rw [valR_comp, map_pow, map_mul, ← hv, ← hv, ← h1, ← h2, ← h3, hg', valR_eq _ _ hu, valR_eq _ _ hu, valR_eq _ _ hu,
    map_mul, map_pow]
  ring
end GlobalTheory.ArcLie
