-- Prove2me | solution 1 for GroundTheory.Global.HeckeCharacter.coeff_mul_cpow_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T05:33:49.709492+00:00
-- url     : https://prove2.me/submissions/968d07fc-0e3e-42c3-aaa2-d7c71edd0dc6

import Mathlib
import Definitions.hex_ca.hex_a0.Def_GroundTheory_GlobalFields_TateThesis_DedekindZetaContinuation
import Definitions.hex_3f.hex_95.Def_GroundTheory_GlobalFields_LocalFieldAtPlace
import Definitions.hex_b6.hex_60.Def_GroundTheory_GlobalFields_TateThesis_NonvanishingPrimes
import Theorems.hex_72.hex_d8.Thm_GroundTheory_Global_one_lt_absNorm_asIdeal
import Theorems.hex_ba.hex_25.Thm_GroundTheory_Global_ideleModule_finiteEmbedding_of_uniformizer
import Theorems.hex_8c.hex_8b.Thm_GroundTheory_Global_HeckeCharacter_coeff_asIdeal_eq_toIdele
import Theorems.hex_3e.hex_bd.Thm_GroundTheory_Global_ofReal_inv_cpow_of_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Complex Topology Filter
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup
open GroundTheory.Global.HeckeCharacter
variable (χ : HeckeCharacter K)
namespace GroundTheory.Global.HeckeCharacter
theorem _root_.solution {v : HeightOneSpectrum (𝓞 K)} (hv : ¬ v.asIdeal ∣ χ.conductor)
    {π : (v.adicCompletion K)ˣ} (hπ : Valued.v (π : v.adicCompletion K) = WithZero.exp (-1 : ℤ))
    (t : ℝ) :
    χ.coeff v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (-((t : ℂ) * I)) =
      χ.toIdele (finiteEmbedding v π) *
        ((ideleModule K (finiteEmbedding v π) : ℝ) : ℂ) ^ ((t : ℂ) * I) := by
  have hN : (0 : ℝ) < Ideal.absNorm v.asIdeal :=
    Nat.cast_pos.2 (zero_lt_one.trans (one_lt_absNorm_asIdeal v))
  rw [χ.coeff_asIdeal_eq_toIdele hv hπ, ideleModule_finiteEmbedding_of_uniformizer hπ,
    ofReal_inv_cpow_of_pos hN, ofReal_natCast]
end GroundTheory.Global.HeckeCharacter
