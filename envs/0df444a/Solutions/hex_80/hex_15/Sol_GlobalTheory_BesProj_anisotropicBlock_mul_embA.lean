-- Prove2me | solution 1 for GlobalTheory.BesProj.anisotropicBlock_mul_embA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-07T21:08:28.535873+00:00
-- url     : https://prove2.me/submissions/011c2abe-f53b-4adc-a527-5afcfac0e890

import Mathlib
import Definitions.hex_1b.hex_34.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittSmallGroupEmbeddingMemPointwiseStabilizerIso
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselFlagStabilizerAnisotropicBlockExists
import Theorems.hex_66.hex_75.Thm_GlobalTheory_BesProj_flagN_le_goodSub
import Theorems.hex_c0.hex_8f.Thm_GlobalTheory_BesProj_bessel_flag_stabilizer_anisotropic_block_exists
import Theorems.hex_03.hex_26.Thm_GlobalTheory_BesProj_pA_emb_jA
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_9d.hex_b9.Thm_GlobalTheory_BesselChar_mt_mul
import Theorems.hex_67.hex_b6.Thm_GlobalTheory_BesselCompare_mt_mul
import Theorems.hex_3e.hex_c9.Thm_GlobalTheory_MixModel_HypDec_wittDecomp_anisotropicEmbedding_inclAnisotropic
import Theorems.hex_f3.hex_07.Thm_GlobalTheory_MixModel_mt_mul
import Theorems.hex_8e.hex_8e.Thm_GlobalTheory_MixPer_embA_apply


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
open GlobalTheory GlobalTheory.BesProj
variable {D : D7} {S S₀ A L : HSp D} {ρ : ℕ} (d : HypDec S S₀ ρ) (o : OrthDec S₀ A L)
namespace GlobalTheory.BesProj
theorem _root_.solution (n : flagN d) (h : GA D A) : matP d o (n.1 * embA d o h) = mt A h := by
  obtain ⟨h', hh', hn⟩ := bessel_flag_stabilizer_anisotropic_block_exists d o (flagN_le_goodSub d o ⊥ n.2)
  rw [Subgroup.mem_bot] at hh'
  rw [hh', mt_emb_one] at hn
  have : d.p0 ⬝ mt S (n.1 * embA d o h) ⬝ d.j0 = mt S₀ (o.emb (h, 1)) := by
    rw [mt_mul, Matrix.mul_assoc, Matrix.mul_assoc, embA_apply, d.wittDecomp_anisotropicEmbedding_inclAnisotropic, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hn,
      Matrix.one_mul]
  rw [matP, this, pA_emb_jA]
end GlobalTheory.BesProj
