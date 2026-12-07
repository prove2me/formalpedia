-- Prove2me | solution 1 for GlobalTheory.SchurLin.latt_mem_nhds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:10:04.545709+00:00
-- url     : https://prove2.me/submissions/eb760a76-cfda-4416-985c-7deb3b3b97cf

import Mathlib
import Definitions.hex_a2.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MatchingOfParts
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_c9.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPairOfIsTriple
import Definitions.hex_be.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExistsStatement
import Definitions.hex_ac.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerPreservesSchwartzBruhat
import Definitions.hex_43.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdelicCharacterNontrivialAtPlaces
import Definitions.hex_3a.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsComplementaryAdelicSchwartzRestFunctionStatement
import Definitions.hex_2c.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveHomogeneousOperatorLinear
import Theorems.hex_93.hex_0a.Thm_GlobalTheory_SchurLin_dualBall_mem_nhds
import Theorems.hex_ef.hex_1f.Thm_GlobalTheory_Cont_IsExtAt_eventually
import Theorems.hex_61.hex_19.Thm_GlobalTheory_HasQExpansion_tendsto
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun
open scoped Matrix
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open Filter Topology
open GlobalTheory GlobalTheory.SchurLin
variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable (n m : ℕ)
variable {n m}
namespace GlobalTheory.SchurLin
theorem _root_.solution {ψ : AddChar K ℂ} (hψc : Continuous ψ) (t : K) :
    (latt n m ψ t : Set (Matrix (Fin n) (Fin m) K)) ∈ 𝓝 0 := by
  have h : ∀ i j, ∀ᶠ Y in 𝓝 (0 : Matrix (Fin n) (Fin m) K), Y i j ∈ dualBall ψ t := by
    intro i j
    have hc : Continuous (fun Y : Matrix (Fin n) (Fin m) K => Y i j) := by fun_prop
    have := hc.tendsto 0
    rw [Matrix.zero_apply] at this
    exact this.eventually (dualBall_mem_nhds hψc t)
  filter_upwards [Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => h i j] with Y hY
    using hY
end GlobalTheory.SchurLin
