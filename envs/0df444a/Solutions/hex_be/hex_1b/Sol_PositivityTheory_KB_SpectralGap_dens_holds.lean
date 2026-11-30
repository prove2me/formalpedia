-- Prove2me | solution 1 for PositivityTheory.KB.SpectralGap.dens_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:43:02.480878+00:00
-- url     : https://prove2.me/submissions/c9938d2c-e9c4-4ae0-a21b-44a5d6f49fd1

import Definitions.hex_6c.hex_09.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_Arith
import Definitions.hex_ad.hex_04.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_PDensG
import Definitions.hex_18.hex_bf.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_PDensM
import Definitions.hex_0b.hex_be.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_IntegralTransvectionMemSlIntegersConjugateZero
import Theorems.hex_2f.hex_48.Thm_PositivityTheory_KB_SpectralGap_WordTransvectionCongruences_mem_sup
import Theorems.hex_5f.hex_a0.Thm_PositivityTheory_KB_SpectralGap_WordTransvectionCongruences_jS_tv
import Theorems.hex_c3.hex_82.Thm_PositivityTheory_KB_SpectralGap_WordTransvectionCongruences_continuous_tv
import Theorems.hex_2f.hex_cc.Thm_PositivityTheory_KB_SpectralGap_WordTransvectionCongruences_dense_pow
import Theorems.hex_96.hex_2b.Thm_PositivityTheory_KB_SpectralGap_WordTransvectionCongruences_sl_top


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SpectralGap
open WordTransvectionCongruences
namespace PositivityTheory.KB.SpectralGap
theorem _root_.solution : Dens := by
  classical
  intro L _ _ hL π hp N hN
  haveI : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have hπ : (π : L) ≠ 0 := by exact_mod_cast hp.ne_zero
  set H := Subgroup.map (jS L N) (Kg L N π 0 ⊔ Kg L N π 1) with hH
  have hv : ∀ {i j : Fin N} (h : i ≠ j) (v : InfinitePlace L → ℂ),
      (fun w => SpecialLinearGroup.transvection h (v w)) ∈ H.topologicalClosure := by
    intro i j h v
    have hc : Continuous fun u : InfinitePlace L → ℂ => (fun w => SpecialLinearGroup.transvection h (u w) : Sp L N) :=
      continuous_pi fun w => (continuous_tv h).comp (continuous_apply w)
    have hd := WordTransvectionCongruences.dense_pow π hp.not_unit hp.ne_zero
    have hr := hc.range_subset_closure_image_dense hd ⟨v, rfl⟩
    rw [← SetLike.mem_coe, Subgroup.topologicalClosure_coe]
    refine closure_mono ?_ hr
    rintro _ ⟨z, ⟨t, k, rfl⟩, rfl⟩
    refine ⟨_, mem_sup π hπ hN k h t, ?_⟩
    rw [jS_tv]
  have htop : H.topologicalClosure = ⊤ := by
    rw [eq_top_iff, ← Subgroup.pi_top Set.univ, Subgroup.pi_le_iff]
    intro w₀
    rw [Subgroup.map_le_iff_le_comap]
    have hs := WordTransvectionCongruences.sl_top (Subgroup.comap
        (MonoidHom.mulSingle (fun _ : InfinitePlace L => Matrix.SpecialLinearGroup (Fin N) ℂ) w₀)
        H.topologicalClosure) (by
      intro i j h c
      rw [Subgroup.mem_comap]
      convert hv h (Pi.single w₀ c) using 1
      funext w
      rw [MonoidHom.mulSingle_apply]
      by_cases hw : w = w₀
      · subst hw
        simp
      · rw [Pi.mulSingle_eq_of_ne hw, Pi.single_eq_of_ne hw]
        ext a b
        simp [SpecialLinearGroup.transvection_coe, Matrix.transvection])
    rw [hs]
  rw [dense_iff_closure_eq, ← Subgroup.topologicalClosure_coe, htop, Subgroup.coe_top]
end PositivityTheory.KB.SpectralGap
