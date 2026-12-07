-- Prove2me | solution 1 for GlobalTheory.MixPer.Decomp.mem_stabX_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-07T21:10:09.198822+00:00
-- url     : https://prove2.me/submissions/1745beac-67ad-4d90-914f-41ef93455a21

import Mathlib
import Definitions.hex_1b.hex_34.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittSmallGroupEmbeddingMemPointwiseStabilizerIso
import Definitions.hex_bd.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlagUnipotentFourierJacobiGroupStructure
import Theorems.hex_42.hex_ee.Thm_GlobalTheory_MixPer_Decomp_stab_split
import Theorems.hex_9d.hex_b9.Thm_GlobalTheory_BesselChar_mt_mul
import Theorems.hex_97.hex_dd.Thm_GlobalTheory_BesselChar_mt_mul_inv
import Theorems.hex_67.hex_b6.Thm_GlobalTheory_BesselCompare_mt_mul
import Theorems.hex_ac.hex_1a.Thm_GlobalTheory_MixModel_HypDec_mem_NFlag
import Theorems.hex_8a.hex_32.Thm_GlobalTheory_MixModel_HypDec_one_mem_upperUni
import Theorems.hex_3e.hex_c9.Thm_GlobalTheory_MixModel_HypDec_wittDecomp_anisotropicEmbedding_inclAnisotropic
import Theorems.hex_c0.hex_6f.Thm_GlobalTheory_MixModel_HypDec_wittDecomp_anisotropicEmbedding_inclX
import Theorems.hex_f3.hex_07.Thm_GlobalTheory_MixModel_mt_mul
import Theorems.hex_70.hex_fb.Thm_GlobalTheory_MixModel_mt_mul_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.MixModel GlobalTheory.MixPer
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.MixPer GlobalTheory.MixPer.Decomp
variable {D : D7} {S S₀ : HSp D} {ρ : ℕ} (d : HypDec S S₀ ρ)
namespace GlobalTheory.MixPer.Decomp
theorem _root_.solution {g : GA D S} : g ∈ stabX d ↔ ∃ n ∈ radX d, ∃ h, g = n * d.emb0 h := by
  constructor
  · intro hg
    have hg' : mt S g ⬝ d.jX = d.jX := hg
    obtain ⟨B, h, eM⟩ := stab_split d hg'
    have hX : mt S (g * (d.emb0 h)⁻¹) ⬝ d.jX = d.jX := by
      rw [← map_inv, GlobalTheory.MixModel.mt_mul, Matrix.mul_assoc, d.wittDecomp_anisotropicEmbedding_inclX, hg']
    have h0 : mt S (g * (d.emb0 h)⁻¹) ⬝ d.j0 = d.j0 + d.jX ⬝ (B ⬝ mt S₀ h⁻¹) := by
      rw [← map_inv, GlobalTheory.MixModel.mt_mul, Matrix.mul_assoc, d.wittDecomp_anisotropicEmbedding_inclAnisotropic, ← Matrix.mul_assoc, eM, Matrix.add_mul,
        Matrix.mul_assoc, Matrix.mul_assoc d.j0, GlobalTheory.MixModel.mt_mul_inv, Matrix.mul_one, add_comm]
    refine ⟨g * (d.emb0 h)⁻¹, Subgroup.mem_inf.2 ⟨d.mem_NFlag HypDec.one_mem_upperUni ?_ h0, hX⟩, h,
      (inv_mul_cancel_right g _).symm⟩
    rw [hX, Units.val_one, Matrix.mul_one]
  · rintro ⟨n, hn, h, rfl⟩
    show mt S (n * d.emb0 h) ⬝ d.jX = d.jX
    rw [GlobalTheory.MixModel.mt_mul, Matrix.mul_assoc, d.wittDecomp_anisotropicEmbedding_inclX]
    exact (Subgroup.mem_inf.1 hn).2
end GlobalTheory.MixPer.Decomp
