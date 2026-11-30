-- Prove2me | solution 1 for GlobalTheory.RingCls.tendsto_pow_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T04:01:24.048128+00:00
-- url     : https://prove2.me/submissions/1e75ec9f-e587-4702-b79d-c86f2b02e382

import Mathlib
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_ce.hex_b6.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_GlintPrincRelIndexNeZero
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_8d.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteIndexUnitIdlSup
import Definitions.hex_2a.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdeleCharacterTrivialOnLocalUnits
import Definitions.hex_da.hex_84.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsProdInfMulFinPart
import Definitions.hex_c9.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRingClassHost
import Theorems.hex_83.hex_4c.Thm_GlobalTheory_RingCls_dvd_pow_pow_sub_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.Mem.Chr
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions GlobalTheory.HeckeGal Filter Topology
open GlobalTheory GlobalTheory.RingCls
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.RingCls
theorem _root_.solution (v : HeightOneSpectrum (𝓞 E)) {M : ℕ} (hM : Valued.v ((M : ℕ) : v.adicCompletion E) < 1)
    {x : v.adicCompletion E} (hx : Valued.v (x - 1) < 1) :
    Tendsto (fun k : ℕ => x ^ (M ^ k)) atTop (𝓝 1) := by
  have hx1 : Valued.v x ≤ 1 := by
    have := Valuation.map_add_le (Valued.v : Valuation (v.adicCompletion E) _) hx.le (le_of_eq (map_one _))
    rwa [sub_add_cancel] at this
  let y : v.adicCompletionIntegers E := ⟨x, hx1⟩
  have hI := Valuation.integer.integers (Valued.v : Valuation (v.adicCompletion E) _)
  obtain ⟨t, ht, h1, h2⟩ : ∃ t : v.adicCompletionIntegers E, Valued.v (t : v.adicCompletion E) < 1 ∧
      t ∣ (M : v.adicCompletionIntegers E) ∧ t ∣ y - 1 := by
    rcases le_total (Valued.v ((M : ℕ) : v.adicCompletion E)) (Valued.v (x - 1)) with h | h
    · exact ⟨y - 1, hx, hI.dvd_of_le h, dvd_rfl⟩
    · exact ⟨M, hM, dvd_rfl, hI.dvd_of_le h⟩
  have h0 : Tendsto (fun k : ℕ => (t : v.adicCompletion E) ^ (k + 1)) atTop (𝓝 0) :=
    (Valued.tendsto_zero_pow_of_v_lt_one ht).comp (tendsto_add_atTop_nat 1)
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm (fun k => ?_) (tendsto_zero_iff_norm_tendsto_zero.1 h0)
  obtain ⟨c, hc⟩ := dvd_pow_pow_sub_one h1 h2 k
  have e : x ^ (M ^ k) - 1 = (t : v.adicCompletion E) ^ (k + 1) * c := congrArg Subtype.val hc
  rw [e, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (Valued.toNormedField.norm_le_one_iff.2 c.2)
end GlobalTheory.RingCls
