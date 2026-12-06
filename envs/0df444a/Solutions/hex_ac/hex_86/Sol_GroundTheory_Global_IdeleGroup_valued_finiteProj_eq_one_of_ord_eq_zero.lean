-- Prove2me | solution 1 for GroundTheory.Global.IdeleGroup.valued_finiteProj_eq_one_of_ord_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:24:07.788404+00:00
-- url     : https://prove2.me/submissions/9d609f87-6f6f-4c2c-a128-4ca8394436c8

import Mathlib
import Definitions.hex_02.hex_cc.Def_GroundTheory_GlobalFields_ExistenceTheorem_KummerNorm
import Definitions.hex_a4.hex_3d.Def_GroundTheory_GlobalFields_ClassFieldConsequences_OpenSubgroup
import Definitions.hex_53.hex_b2.Def_GroundTheory_GlobalFields_ExistenceTheorem_Kummer
import Theorems.hex_16.hex_4a.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj



set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IdeleGroup IntermediateField
  GroundTheory.ProfCoh
open scoped NumberField.AdeleRing
noncomputable section
universe u
variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]
namespace GroundTheory.Global
namespace IdeleGroup
theorem _root_.solution {v : HeightOneSpectrum (𝓞 K)}
    {x : IdeleGroup K} (h : ord v x = 0) :
    Valued.v ((finiteProj v x : (v.adicCompletion K)ˣ) : v.adicCompletion K) = 1 := by
  rw [coe_finiteProj, ← WithZero.exp_log (valued_ne_zero v x)]
  have h' : WithZero.log (Valued.v ((x : 𝔸[K]).2 v)) = 0 := by
    rw [ord] at h
    omega
  rw [h', WithZero.exp_zero]
end IdeleGroup
end GroundTheory.Global
