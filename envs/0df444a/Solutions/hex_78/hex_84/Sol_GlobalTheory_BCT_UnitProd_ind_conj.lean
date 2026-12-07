-- Prove2me | solution 1 for GlobalTheory.BCT.UnitProd.ind_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T16:26:13.467482+00:00
-- url     : https://prove2.me/submissions/3ee75aa8-b4cb-41a9-93a2-c29ecedb00d7

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_20.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitLemmaGroup
import Definitions.hex_25.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteTwistedClassesCharpoly
import Definitions.hex_5b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalTwistContinuousInvolutionIntegralProperties
import Definitions.hex_db.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralTwistedConjInvariant
import Definitions.hex_69.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralProductGroupStatement
import Definitions.hex_6c.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularTwistedOrbitLocalFinitenessStatement
import Definitions.hex_92.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharpolyNrmLConj
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.BCT GlobalTheory.BCT.UnitProd
namespace GlobalTheory.BCT.UnitProd
theorem _root_.solution {G : Type} [Group G] (θ : G →* G) (K : Subgroup G) (hK : ∀ k ∈ K, θ k ∈ K) (δ x k : G) (hk : k ∈ K) :
    (x * k)⁻¹ * δ * θ (x * k) ∈ K ↔ x⁻¹ * δ * θ x ∈ K := by

  have e : (x * k)⁻¹ * δ * θ (x * k) = k⁻¹ * (x⁻¹ * δ * θ x) * θ k := by
    rw [map_mul]; group
  rw [e, K.mul_mem_cancel_right (hK k hk), K.mul_mem_cancel_left (K.inv_mem hk)]
end GlobalTheory.BCT.UnitProd
