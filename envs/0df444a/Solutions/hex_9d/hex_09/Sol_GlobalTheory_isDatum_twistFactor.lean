-- Prove2me | solution 1 for GlobalTheory.isDatum_twistFactor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T19:33:39.543643+00:00
-- url     : https://prove2.me/submissions/771f4c04-1734-43e2-b6d4-9dd42ac5bcf6

import Mathlib
import Definitions.hex_9b.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsTateZero
import Definitions.hex_80.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTorsionFormCongrOfEventuallyEqStatement
import Definitions.hex_c3.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelActionPreservesFlatForm
import Definitions.hex_04.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapSymplecticTransform
import Definitions.hex_3c.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapRigidity
import Definitions.hex_b6.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MetricTranslationPullbackFlat
import Definitions.hex_f3.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatCoordsSymplecticPullbackForm
import Definitions.hex_fc.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcCompHolomorphic
import Definitions.hex_db.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteQuotientOfIsLatLe
import Definitions.hex_23.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelPeriodMapSimplyConnectedStatement
import Definitions.hex_c0.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DatumTwistByCharacter
import Theorems.hex_15.hex_56.Thm_GlobalTheory_IsPshC2On_const_mul
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_a7.hex_68.Thm_GlobalTheory_finite_quotient_of_isLat_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Set Matrix ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.ArInt GlobalTheory.TorsionForm GlobalTheory.ThetaRR
open GlobalTheory.LB (toMod)
open GlobalTheory.LieVB (omega)
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe (Fl Pt stdLat symMat tauU siegel symPart ChernIsFlat IsMetric InducesPolarisation cov)
open ReciprocityTheory.L2DbarEstimates (V)
open Filter Topology
open scoped ContDiff
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open GlobalTheory
open GlobalTheory.TorsionForm
namespace GlobalTheory
theorem _root_.solution : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (g : ℕ) (B : Set E) (τ : E → Matrix (Fin g) (Fin g) ℂ) (M M' : Submodule ℤ (Fl g)) (j : Fl g → Pt E g → ℂ) (h : Pt E g → ℝ), IsDatum B τ M' j h → IsLat M → M ≤ M' → ∀ χ : AddChar (M' ⧸ M.submoduleOf M') ℂ, IsDatum B τ M' (twistFactor M M' χ j) h := by
  intro E _ _ g B τ M M' j h hD hM hle χ
  obtain ⟨hP, hM', ⟨hd, hc⟩, hs, hpos, hinv⟩ := hD
  haveI : Finite (↥M' ⧸ M.submoduleOf M') := finite_quotient_of_isLat_le M M' hM hM' hle
  have hnorm : ∀ q, ‖χ q‖ = 1 := by
    intro q
    have hfin : IsOfFinAddOrder q := isOfFinAddOrder_of_finite q
    have hn : 0 < addOrderOf q := hfin.addOrderOf_pos
    have hpow : χ q ^ addOrderOf q = 1 := by
      rw [← AddChar.map_nsmul_eq_pow, addOrderOf_nsmul_eq_zero, AddChar.map_zero_eq_one]
    have : ‖χ q‖ ^ addOrderOf q = 1 := by rw [← norm_pow, hpow, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne').1 this
  have hval : ∀ l (hl : l ∈ M') (P : Pt E g),
      twistFactor M M' χ j l P = χ (Submodule.Quotient.mk ⟨l, hl⟩) * j l P := by
    intro l hl P; unfold twistFactor; rw [dif_pos hl]
  refine ⟨hP, hM', ⟨fun l hl => ⟨?_, ?_⟩, ?_⟩, hs, hpos, ?_⟩
  · have : twistFactor M M' χ j l = fun P => χ (Submodule.Quotient.mk ⟨l, hl⟩) * j l P :=
      funext (hval l hl)
    rw [this]; exact (hd l hl).1.const_mul _
  · intro P hP'
    rw [hval l hl]
    refine mul_ne_zero ?_ ((hd l hl).2 P hP')
    intro h0; have := hnorm (Submodule.Quotient.mk ⟨l, hl⟩); rw [h0, norm_zero] at this
    exact zero_ne_one this
  · intro l hl l' hl' P hP'
    rw [hval _ (M'.add_mem hl hl'), hval l hl, hval l' hl', hc l hl l' hl' P hP']
    have : (Submodule.Quotient.mk ⟨l + l', M'.add_mem hl hl'⟩ : ↥M' ⧸ M.submoduleOf M') =
        Submodule.Quotient.mk ⟨l, hl⟩ + Submodule.Quotient.mk ⟨l', hl'⟩ := by
      rw [← Submodule.Quotient.mk_add]; rfl
    rw [this, AddChar.map_add_eq_mul]; ring
  · intro l hl P hP'
    rw [hval l hl, norm_mul, hnorm, one_mul]
    exact hinv l hl P hP'
end GlobalTheory
