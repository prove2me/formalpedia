-- Prove2me | solution 1 for GlobalTheory.QSA.Grp.nrm_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T03:33:42.94804+00:00
-- url     : https://prove2.me/submissions/18fe37ec-1bf9-430a-b50e-78a719d7f30d

import Mathlib
import Definitions.hex_a3.hex_60.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OneMemH0WeightZero
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_48.hex_43.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms
import Definitions.hex_13.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosureNormOneProductsSubgroupProperties
import Theorems.hex_82.hex_e2.Thm_GlobalTheory_QSA_nrm_mul
import Theorems.hex_0d.hex_6f.Thm_GlobalTheory_QSA_nrm_rat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.QSA GlobalTheory.Published
open Matrix
open scoped Quaternion Topology TensorProduct
open GlobalTheory GlobalTheory.QSA GlobalTheory.QSA.Grp
variable {F : Type} [Field F] [NumberField F] {a b : F}
namespace GlobalTheory.QSA.Grp
theorem _root_.solution {ε : AF F} {x : DA F a b} (hx : x ∈ H0 ε) : nrm x = 1 := by
  obtain ⟨γ, hγ, h, hh, -, rfl⟩ := hx
  rw [nrm_mul, nrm_rat, hγ, hh, map_one, one_mul]
end GlobalTheory.QSA.Grp
