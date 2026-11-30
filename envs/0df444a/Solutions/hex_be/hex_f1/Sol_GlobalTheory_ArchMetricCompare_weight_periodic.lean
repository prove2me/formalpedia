-- Prove2me | solution 1 for GlobalTheory.ArchMetricCompare.weight_periodic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:57:46.619462+00:00
-- url     : https://prove2.me/submissions/660532ae-de54-4c45-90a2-484001d538ce

import Mathlib
import Definitions.hex_b8.hex_e7.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_ArchimedeanUniqueness_MetricDef
import Definitions.hex_33.hex_36.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_L2SquaredNorms
import Definitions.hex_b2.hex_22.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_ExistsIsAddFundamentalDomain
import Definitions.hex_6e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TangentBijectionOfValues
import Definitions.hex_be.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAbelianSchemeOfIsGrpPullback
import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_DimSplitPf
import Definitions.hex_52.hex_87.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsValLineLogNormAtIffEmbedding
import Theorems.hex_a4.hex_92.Thm_GlobalTheory_ArchMetricCompare_ex_add_period
import Theorems.hex_ab.hex_34.Thm_GlobalTheory_ArchMetricCompare_hermSq_add
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArchMetricCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.Pj.QAt.Arch GlobalTheory.IndefiniteRowSideFullHecke.L2SquaredNorms
open Filter Topology
attribute [local instance] Over.cartesianMonoidalCategory
variable {A : Over (Sp ℂ)} [GrpObj A] {L M : LB A.left} {g : ℕ}
namespace GlobalTheory.ArchMetricCompare
theorem _root_.solution {u : HolUnif A L g} (hL : L.IsLB) {Hm : Matrix (Fin g) (Fin g) ℂ} {χ : u.Λ → ℂ}
    (h : u.IsAH Hm χ) {s : L.Sec} {θ : (Fin g → ℂ) → ℂ} (hs : u.IsFn s θ) (l : u.Λ) (z : Fin g → ℂ) :
    ‖θ (z + l)‖ ^ 2 * Real.exp (-Real.pi * hermSq Hm (z + l)) = ‖θ z‖ ^ 2 * Real.exp (-Real.pi * hermSq Hm z) := by
  obtain ⟨i, hz⟩ := exists_chart_at hL (u.ex z).left
  have e := ex_add_period u z l
  have hz' : ⊤ ≤ (u.ex (z + l)).left ⁻¹ᵁ L.U i := by rw [e]; exact hz
  have a := hs i _ hz'
  rw [e, hs i _ hz, h.2.2.2 l i z hz, ← _root_.mul_assoc] at a
  rw [← mul_right_cancel₀ (u.fr_ne i _ hz') a, norm_mul, norm_mul, h.2.2.1, Complex.norm_exp, hermSq_add h.1,
    _root_.one_mul, mul_pow, _root_.mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
  congr 2
  have : ((Real.pi : ℂ) / 2) = ((Real.pi / 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [this, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  simp only [hermSq]
  push_cast
  ring
end GlobalTheory.ArchMetricCompare
