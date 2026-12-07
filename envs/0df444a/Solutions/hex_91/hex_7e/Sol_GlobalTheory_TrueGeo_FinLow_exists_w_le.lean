-- Prove2me | solution 1 for GlobalTheory.TrueGeo.FinLow.exists_w_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-07T18:55:55.303073+00:00
-- url     : https://prove2.me/submissions/bc90c412-0224-4a7d-975d-dcd43e25f9ff

import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_e4.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBoundAffine
import Definitions.hex_d2.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeneratedSectionsFiniteMetricBound
import Theorems.hex_0c.hex_67.Thm_GlobalTheory_ChowHt_IsChowFormInt_pos
import Theorems.hex_68.hex_aa.Thm_GlobalTheory_TrueGeo_ExtConj_valuation_lt_one_iff
import Theorems.hex_6a.hex_41.Thm_GlobalTheory_TrueGeo_SmallSec_valuation_lt_one_iff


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
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Cartier GlobalTheory.ProjVar Formalism.BasicNotions GlobalTheory.TrueGeo
open GlobalTheory GlobalTheory.TrueGeo GlobalTheory.TrueGeo.FinLow
open SmallSec
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.TrueGeo.FinLow
theorem _root_.solution {v : HeightOneSpectrum (𝓞 F)} (e : Ext v) {ι : Type} [Fintype ι] (c b : ι → e.O)
    (h0 : ((∑ j, c j * b j : e.O) : AlgebraicClosure F) ≠ 0) :
    ∃ j, e.w (∑ j, c j * b j : e.O) ≤ e.w (b j) := by
  by_contra hne
  push Not at hne
  have h₁ (j) : e.O.valuation (c j * b j : e.O) < e.O.valuation (∑ j, c j * b j : e.O) := by
    have h₂ : e.w ((b j : AlgebraicClosure F) / (∑ j, c j * b j : e.O)) < 1 := by
      rw [map_div₀, div_lt_one (e.w.pos h0)]
      exact hne j
    rw [← valuation_lt_one_iff, map_div₀, div_lt_one₀ ((Valuation.pos_iff _).2 h0)] at h₂
    rw [MulMemClass.coe_mul, map_mul]
    exact (mul_le_of_le_one_left' (e.O.valuation_le_one _)).trans_lt h₂
  have h₃ := e.O.valuation.map_sum_lt ((Valuation.ne_zero_iff _).2 h0) (s := Finset.univ) fun j _ => h₁ j
  rw [← AddSubmonoidClass.coe_finset_sum] at h₃
  exact h₃.false
end GlobalTheory.TrueGeo.FinLow
