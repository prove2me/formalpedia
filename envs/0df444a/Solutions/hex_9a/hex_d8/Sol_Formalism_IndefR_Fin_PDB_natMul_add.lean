-- Prove2me | solution 1 for Formalism.IndefR.Fin.PDB.natMul_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T16:09:45.1675+00:00
-- url     : https://prove2.me/submissions/05929353-5ad6-4d3e-a971-7d539a9d7f10

import Definitions.hex_b4.hex_bc.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceDualBSt
import Definitions.hex_d5.hex_aa.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsFurtherLast
import Definitions.hex_f4.hex_39.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceDualB

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Datum
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 160000
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.PDB
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {S T : HSp D} {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)}
  {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)}
namespace Formalism.IndefR.Fin.PDB
theorem _root_.solution {A : Type*} [AddCommGroup A] {L : AddSubgroup A} {a b : A}
    (ha : ∃ k : ℕ, 0 < k ∧ k • a ∈ L) (hb : ∃ k : ℕ, 0 < k ∧ k • b ∈ L) : ∃ k : ℕ, 0 < k ∧ k • (a + b) ∈ L := by
  obtain ⟨k₁, hk₁, m₁⟩ := ha
  obtain ⟨k₂, hk₂, m₂⟩ := hb
  refine ⟨k₁ * k₂, Nat.mul_pos hk₁ hk₂, ?_⟩
  have e : (k₁ * k₂) • (a + b) = k₂ • (k₁ • a) + k₁ • (k₂ • b) := by
    rw [smul_add, ← mul_smul, ← mul_smul, mul_comm k₂ k₁]
  rw [e]
  exact add_mem (L.nsmul_mem m₁ _) (L.nsmul_mem m₂ _)
end Formalism.IndefR.Fin.PDB
