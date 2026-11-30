-- Prove2me | solution 1 for GroundTheory.Global.integral_indicator_mul_finiteAdelicChar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:27:00.223452+00:00
-- url     : https://prove2.me/submissions/ad20b281-7cf4-480a-9180-15b8bddade48

import Mathlib
import Definitions.hex_85.hex_e9.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatDual
import Definitions.hex_2d.hex_6b.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatFinite
import Theorems.hex_96.hex_48.Thm_GroundTheory_Global_measurableSet_idealFiniteAdeles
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
import Theorems.hex_05.hex_c8.Thm_GroundTheory_Global_finiteAdeleSingleAdd_apply_self
import Theorems.hex_71.hex_5d.Thm_GroundTheory_Global_forall_finiteAdelicChar_mul_eq_one_iff
import Theorems.hex_f4.hex_5f.Thm_GroundTheory_Global_infiniteAdeleInl_fst
import Theorems.hex_d3.hex_d5.Thm_GroundTheory_Global_infiniteAdeleInl_snd
import Theorems.hex_73.hex_db.Thm_GroundTheory_Global_infinitePlaceIncl_snd
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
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
  Topology Filter
open scoped NumberField.AdeleRing ENNReal NNReal Pointwise nonZeroDivisors
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
namespace GroundTheory.Global
theorem _root_.solution (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (w : 𝔸ᶠ[K]) :
    ∫ x, (idealFiniteAdeles I : Set 𝔸ᶠ[K]).indicator (1 : 𝔸ᶠ[K] → ℂ) x *
        (finiteAdelicChar K (x * w) : ℂ) ∂finiteAdeleMeasure K =
      ((finiteAdeleMeasure K (idealFiniteAdeles I)).toReal : ℂ) *
        (idealFiniteAdeles (traceDualIdeal K I) : Set 𝔸ᶠ[K]).indicator 1 w := by
  classical
  set H : Set 𝔸ᶠ[K] := ((idealFiniteAdeles I : AddSubgroup 𝔸ᶠ[K]) : Set 𝔸ᶠ[K]) with hH
  by_cases hw : w ∈ idealFiniteAdeles (traceDualIdeal K I)
  · have h1 := (forall_finiteAdelicChar_mul_eq_one_iff I w).mpr hw
    have : (fun x ↦ H.indicator (1 : 𝔸ᶠ[K] → ℂ) x * (finiteAdelicChar K (x * w) : ℂ)) =
        H.indicator 1 := by
      funext x
      by_cases hx : x ∈ H
      · rw [Set.indicator_of_mem hx, h1 x hx]
        simp
      · rw [Set.indicator_of_notMem hx, zero_mul]
    rw [this]
    refine (integral_indicator_const (μ := finiteAdeleMeasure K) (1 : ℂ)
      (by rw [hH]; exact measurableSet_idealFiniteAdeles I)).trans ?_
    rw [Set.indicator_of_mem (SetLike.mem_coe.mpr hw), Pi.one_apply, mul_one, measureReal_def,
      Complex.real_smul, mul_one]
  · obtain ⟨h₀, hh₀, hne⟩ : ∃ h₀ ∈ idealFiniteAdeles I, finiteAdelicChar K (h₀ * w) ≠ 1 := by
      by_contra hcon
      exact hw ((forall_finiteAdelicChar_mul_eq_one_iff I w).mp fun x hx ↦
        by_contra fun h ↦ hcon ⟨x, hx, h⟩)
    set F : 𝔸ᶠ[K] → ℂ := fun x ↦ H.indicator 1 x * (finiteAdelicChar K (x * w) : ℂ)
    have hshift : ∀ x, F (x + h₀) = (finiteAdelicChar K (h₀ * w) : ℂ) * F x := by
      intro x
      have hmem : x + h₀ ∈ H ↔ x ∈ H := AddSubgroup.add_mem_cancel_right _ hh₀
      simp only [F, Set.indicator_apply, hmem, add_mul, AddChar.map_add_eq_mul, Circle.coe_mul,
        Pi.one_apply]
      split_ifs <;> ring
    have hint : ∫ x, F x ∂finiteAdeleMeasure K =
        (finiteAdelicChar K (h₀ * w) : ℂ) * ∫ x, F x ∂finiteAdeleMeasure K := by
      rw [← integral_const_mul, ← integral_add_right_eq_self F h₀]
      simp only [hshift]
    have hne' : (finiteAdelicChar K (h₀ * w) : ℂ) ≠ 1 := by
      rwa [Ne, Circle.coe_eq_one]
    have h0 : ∫ x, F x ∂finiteAdeleMeasure K = 0 := by
      have : ((finiteAdelicChar K (h₀ * w) : ℂ) - 1) * ∫ x, F x ∂finiteAdeleMeasure K = 0 := by
        rw [sub_mul, ← hint, one_mul, sub_self]
      exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hne')
    rw [show (∫ x, H.indicator (1 : 𝔸ᶠ[K] → ℂ) x * (finiteAdelicChar K (x * w) : ℂ)
        ∂finiteAdeleMeasure K) = ∫ x, F x ∂finiteAdeleMeasure K from rfl, h0,
      Set.indicator_of_notMem (by simpa using hw), mul_zero]
end GroundTheory.Global
