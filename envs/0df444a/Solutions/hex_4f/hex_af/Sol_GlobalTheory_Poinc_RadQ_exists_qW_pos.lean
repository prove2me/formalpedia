-- Prove2me | solution 1 for GlobalTheory.Poinc.RadQ.exists_qW_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T10:23:03.81348+00:00
-- url     : https://prove2.me/submissions/752c8b9b-fe16-4d1e-9218-f9149603c4b9

import Definitions.hex_8f.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsChartMemberP
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_d1.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeastVectorUniqueInClassModStatement
import Definitions.hex_21.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RangeAlgebraMapEqIInfDiscreteValuationSubring
import Definitions.hex_87.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FourierMonomialMemRadicalExtendedMaximalIdeal
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_20.hex_8d.Thm_GlobalTheory_Poinc_QWDom_qW_ge
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
open ReciprocityTheory.AnForm.R GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.Poinc.Sep
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.RadQ
variable {s : ℕ} {W : Matrix (Fin s) (Fin s) ℤ} {X : Type} [AddCommGroup X]
namespace GlobalTheory.Poinc.RadQ
theorem _root_.solution (hW : PosW W) {m : ℕ} (δ : Fin m → LinearMap.BilinForm ℤ X)
    (hs : ∀ k a b, δ k a b = δ k b a) (hn : ∀ k y, 0 ≤ δ k y y) (hp : ∀ x, x ≠ 0 → ∃ k, 0 < δ k x x)
    {mu : Fin s → X} (hmu : mu ≠ 0) : ∃ k, 0 < qW W (δ k) mu := by
  obtain ⟨u, hu⟩ : ∃ u, mu u ≠ 0 := by
    by_contra h
    push_neg at h
    exact hmu (funext h)
  obtain ⟨k, hk⟩ := hp _ hu
  obtain ⟨c, hc0, hc⟩ := QWDom.qW_ge s W hW
  refine ⟨k, ?_⟩
  have h1 : δ k (mu u) (mu u) ≤ ∑ v, δ k (mu v) (mu v) :=
    Finset.single_le_sum (f := fun v => δ k (mu v) (mu v)) (fun v _ => hn k _) (Finset.mem_univ u)
  have h2 := hc X (δ k) (hs k) (hn k) mu
  have h3 : (0 : ℝ) < c * ((∑ v, δ k (mu v) (mu v) : ℤ) : ℝ) := by
    apply mul_pos hc0
    exact_mod_cast hk.trans_le h1
  exact_mod_cast h3.trans_le h2
end GlobalTheory.Poinc.RadQ
