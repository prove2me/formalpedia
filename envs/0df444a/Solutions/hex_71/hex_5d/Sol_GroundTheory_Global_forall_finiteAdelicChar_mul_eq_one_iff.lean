-- Prove2me | solution 1 for GroundTheory.Global.forall_finiteAdelicChar_mul_eq_one_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:16:23.502182+00:00
-- url     : https://prove2.me/submissions/51c89b8c-d9f8-48df-a4f3-7ed4ffaa0949

import Mathlib
import Definitions.hex_aa.hex_e5.Def_GroundTheory_GlobalFields_TateThesis_AdeleIdealMeasure
import Definitions.hex_1a.hex_7c.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharDual
import Definitions.hex_eb.hex_e4.Def_GroundTheory_GlobalFields_TateThesis_TraceDualLattice
import Definitions.hex_85.hex_e9.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatDual
import Theorems.hex_6f.hex_1a.Thm_GroundTheory_Global_mem_localInvDifferent_iff_valued
import Theorems.hex_7b.hex_52.Thm_GroundTheory_Global_finiteAdelicChar_eq_one_of_mem
import Theorems.hex_f1.hex_de.Thm_GroundTheory_Global_finiteAdelicChar_finiteAdeleSingleAdd
import Theorems.hex_79.hex_7a.Thm_GroundTheory_Global_finiteAdeleSingleAdd_mul
import Theorems.hex_d4.hex_de.Thm_GroundTheory_Global_count_traceDualIdeal
import Theorems.hex_b7.hex_a6.Thm_GroundTheory_Global_IdeleClassGroup_ideleModule_mk
import Theorems.hex_00.hex_9b.Thm_GroundTheory_Global_IdeleGroup_coe_finiteEmbedding
import Theorems.hex_16.hex_4a.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj
import Theorems.hex_04.hex_92.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj_diagonal
import Theorems.hex_4e.hex_63.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteEmbedding
import Theorems.hex_f3.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj
import Theorems.hex_cb.hex_99.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj_diagonal
import Theorems.hex_a4.hex_30.Thm_GroundTheory_Global_IdeleGroup_finiteAdeleSingle_apply_self
import Theorems.hex_01.hex_52.Thm_GroundTheory_Global_IdeleGroup_finiteProj_finiteEmbedding
import Theorems.hex_75.hex_53.Thm_GroundTheory_Global_IdeleGroup_finiteUnitsEquiv_apply
import Theorems.hex_c6.hex_e8.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_infiniteEmbedding
import Theorems.hex_df.hex_db.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_fst
import Theorems.hex_13.hex_87.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_snd
import Theorems.hex_58.hex_1c.Thm_GroundTheory_Global_RestrictedProduct_continuousUnitsEquiv_apply
import Theorems.hex_f8.hex_84.Thm_GroundTheory_Global_adeleRing_mul_fst
import Theorems.hex_18.hex_00.Thm_GroundTheory_Global_adeleRing_mul_snd
import Theorems.hex_0c.hex_34.Thm_GroundTheory_Global_coe_finiteSingleUnits
import Theorems.hex_0d.hex_5b.Thm_GroundTheory_Global_finiteAdeleEval_apply
import Theorems.hex_e2.hex_48.Thm_GroundTheory_Global_finiteAdeleInr_fst
import Theorems.hex_ad.hex_96.Thm_GroundTheory_Global_finiteAdeleInr_snd
import Theorems.hex_67.hex_8e.Thm_GroundTheory_Global_finiteAdeleSingleAdd_apply_of_ne
import Theorems.hex_05.hex_c8.Thm_GroundTheory_Global_finiteAdeleSingleAdd_apply_self
import Theorems.hex_97.hex_0b.Thm_GroundTheory_Global_forall_localAdelicChar_mul_eq_one_iff
import Theorems.hex_f4.hex_5f.Thm_GroundTheory_Global_infiniteAdeleInl_fst
import Theorems.hex_d3.hex_d5.Thm_GroundTheory_Global_infiniteAdeleInl_snd
import Theorems.hex_73.hex_db.Thm_GroundTheory_Global_infinitePlaceIncl_snd
import Theorems.hex_1e.hex_fc.Thm_GroundTheory_Global_mem_idealFiniteAdeles
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
import Theorems.hex_80.hex_09.Thm_GroundTheory_Global_valued_uniformizerUnit_zpow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.Global.IdeleClassGroup.ideleModule_mk
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteAdeleSingle_apply_self
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_snd
attribute [local simp] GroundTheory.Global.RestrictedProduct.continuousUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.adeleRing_mul_fst
attribute [local simp] GroundTheory.Global.adeleRing_mul_snd
attribute [local simp] GroundTheory.Global.coe_finiteSingleUnits
attribute [local simp] GroundTheory.Global.finiteAdeleEval_apply
attribute [local simp] GroundTheory.Global.finiteAdeleInr_fst
attribute [local simp] GroundTheory.Global.finiteAdeleInr_snd
attribute [local simp] GroundTheory.Global.finiteAdeleSingleAdd_apply_self
attribute [local simp] GroundTheory.Global.infiniteAdeleInl_fst
attribute [local simp] GroundTheory.Global.infiniteAdeleInl_snd
attribute [local simp] GroundTheory.Global.infinitePlaceIncl_snd
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk



set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum MeasureTheory Measure WithZero
open scoped NumberField.AdeleRing ENNReal NNReal Pointwise nonZeroDivisors
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
namespace GroundTheory.Global
theorem _root_.solution (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (y : 𝔸ᶠ[K]) :
    (∀ x ∈ idealFiniteAdeles I, finiteAdelicChar K (x * y) = 1) ↔
      y ∈ idealFiniteAdeles (traceDualIdeal K I) := by
  simp only [mem_idealFiniteAdeles, count_traceDualIdeal, neg_neg]
  constructor
  · intro h v
    set i := FractionalIdeal.count K v (I : FractionalIdeal (𝓞 K)⁰ K)
    set δ := FractionalIdeal.count K v ((differentIdeal ℤ (𝓞 K) : Ideal (𝓞 K)) :
      FractionalIdeal (𝓞 K)⁰ K)
    set t : v.adicCompletion K := ((uniformizerUnit v ^ i : (v.adicCompletion K)ˣ) :
      v.adicCompletion K) with ht
    have htv : Valued.v t = exp (-i) := valued_uniformizerUnit_zpow v i
    have hloc : t * y v ∈ localInvDifferent v := by
      refine (forall_localAdelicChar_mul_eq_one_iff v _).mp fun a ha ↦ ?_
      have hx : finiteAdeleSingleAdd v (a * t) ∈ idealFiniteAdeles I := by
        intro u
        rcases eq_or_ne u v with rfl | hu
        · rw [finiteAdeleSingleAdd_apply_self, Valuation.map_mul, htv]
          exact mul_le_of_le_one_left' ((mem_adicCompletionIntegers _ _ _).mp ha)
        · rw [finiteAdeleSingleAdd_apply_of_ne hu, Valuation.map_zero]
          exact zero_le
      have := h _ hx
      rwa [finiteAdeleSingleAdd_mul, finiteAdelicChar_finiteAdeleSingleAdd, mul_assoc] at this
    rw [mem_localInvDifferent_iff_valued, Valuation.map_mul, htv] at hloc
    calc Valued.v (y v) = exp i * (exp (-i) * Valued.v (y v)) := by
            rw [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]
      _ ≤ exp i * exp δ := by gcongr
      _ = exp (i + δ) := by rw [exp_add]
  · intro hy x hx
    refine finiteAdelicChar_eq_one_of_mem fun v ↦ ?_
    change x v * y v ∈ localInvDifferent v
    rw [mem_localInvDifferent_iff_valued, Valuation.map_mul]
    calc Valued.v (x v) * Valued.v (y v) ≤
          exp (-FractionalIdeal.count K v (I : FractionalIdeal (𝓞 K)⁰ K)) *
            exp (FractionalIdeal.count K v (I : FractionalIdeal (𝓞 K)⁰ K) +
              FractionalIdeal.count K v ((differentIdeal ℤ (𝓞 K) : Ideal (𝓞 K)) :
                FractionalIdeal (𝓞 K)⁰ K)) := mul_le_mul' (hx v) (hy v)
      _ = _ := by rw [← exp_add, neg_add_cancel_left]
end GroundTheory.Global
