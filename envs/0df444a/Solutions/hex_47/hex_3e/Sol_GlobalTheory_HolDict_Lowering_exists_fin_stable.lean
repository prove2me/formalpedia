-- Prove2me | solution 1 for GlobalTheory.HolDict.Lowering.exists_fin_stable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T20:20:22.425304+00:00
-- url     : https://prove2.me/submissions/d6ee66dc-312b-4fcd-8f3d-39a2f5d5f3b9

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_86.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothVectorsSubspaceStableSobolevFormDerivStatement
import Definitions.hex_a1.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexifiedDerivedActionIsLieActionStatement
import Definitions.hex_22.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompactTypeInCompactStableSubmoduleStatement
import Definitions.hex_dc.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VoganNormSqHolomorphicLowestKTypeSubRootLtStatement
import Definitions.hex_71.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowestKtypeHolomorphicKilledByLoweringRoots
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HolDict GlobalTheory.HolDict.Lowering
open Formalism.REAL
variable {n : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ε : Fin n → Bool} {σ : Mt n → (H →L[ℂ] H)}
namespace GlobalTheory.HolDict.Lowering
theorem _root_.solution (lam : Fin n → ℝ) {v : H} (hv : v ∈ lowKSub ε lam σ) :
    ∃ W : Submodule ℂ H, FiniteDimensional ℂ W ∧ IsKStableOn ε σ W ∧ W ≤ lowKSub ε lam σ ∧ v ∈ W := by
  unfold lowKSub at hv
  rw [sSup_eq_iSup'] at hv
  refine Submodule.iSup_induction (motive := fun v => ∃ W : Submodule ℂ H, FiniteDimensional ℂ W ∧
    IsKStableOn ε σ W ∧ W ≤ lowKSub ε lam σ ∧ v ∈ W) _ hv ?_ ?_ ?_
  · rintro ⟨S, hS⟩ x hx
    exact ⟨S, hS.1, hS.2.1, le_sSup hS, hx⟩
  · refine ⟨⊥, inferInstance, fun g _ w hw => ?_, bot_le, Submodule.zero_mem _⟩
    rw [(Submodule.mem_bot ℂ).1 hw, map_zero]
    exact Submodule.zero_mem _
  · rintro x y ⟨W, h1, h2, h3, h4⟩ ⟨W', h1', h2', h3', h4'⟩
    refine ⟨W ⊔ W', inferInstance, fun g hg w hw => ?_, sup_le h3 h3', Submodule.add_mem_sup h4 h4'⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hw
    rw [map_add]
    exact Submodule.add_mem_sup (h2 g hg a ha) (h2' g hg b hb)
end GlobalTheory.HolDict.Lowering
