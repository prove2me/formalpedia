-- Prove2me | solution 1 for UpperTheory.V.Hi.mem_ord_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:33:45.098937+00:00
-- url     : https://prove2.me/submissions/24c567f6-fa80-4e48-a5f8-db33a818c2ba

import Definitions.hex_1d.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_ContinuousTorusCharacter
import Definitions.hex_33.hex_ec.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_SpStab
import Definitions.hex_a4.hex_4c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsOrdinaryProjectorOfEventuallyPeriodic
import Definitions.hex_f0.hex_ba.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsLinearPreimageOfSuccessiveApproximation
import Definitions.hex_c6.hex_b7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsAdicLimitMemAutomorphicSpace
import Definitions.hex_39.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_UOperatorPowEventuallyInvariantModPow
import Definitions.hex_bc.hex_41.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsFiniteIwahoriDoubleCosetRepresentatives
import Definitions.hex_82.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_MemValInOfInvariantAndValuesMemPow
import Definitions.hex_19.hex_fc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsSectionAutomorphicSpaceWithPrescribedValue
import Definitions.hex_ea.hex_80.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_OrdFree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open IsLocalRing Matrix UpperTheory.V.Hi
private theorem ordFree_pow {A M : Type} [CommRing A] [AddCommGroup M] [Module A M] (V : Submodule A M)
    (T : Module.End A M) (hT : ∀ v ∈ V, T v ∈ V) (n j : ℕ) (v : M) (hv : (T ^ n) v - v ∈ V) :
    (T ^ (n * j)) v - v ∈ V := by
  have hTk : ∀ k : ℕ, ∀ w ∈ V, (T ^ k) w ∈ V := by
    intro k
    induction k with
    | zero => intro w hw; simpa using hw
    | succ k ih =>
      intro w hw
      rw [pow_succ', Module.End.mul_apply]
      exact hT _ (ih w hw)
  induction j with
  | zero => simp
  | succ j ih =>
    have e : (T ^ (n * (j + 1))) v - v = (T ^ (n * j)) ((T ^ n) v - v) + ((T ^ (n * j)) v - v) := by
      rw [map_sub, ← Module.End.mul_apply, ← pow_add, mul_add, mul_one]
      abel
    rw [e]
    exact V.add_mem (hTk _ _ hv) ih
section
variable {Γ Ga Gp : Type} [Group Γ] [Group Ga] [Group Gp] (X : Frame Γ Ga Gp) {A : Type} [CommRing A] [IsCNL A] {m : ℕ}
private theorem ordFree_val (k : ℕ) (f : X.Fn A m) : f ∈ X.valIn A m k ↔ ∀ g i, f g i ∈ maximalIdeal A ^ k := by
  simp only [Frame.valIn, Submodule.mem_pi, Set.mem_univ, true_implies]
private theorem ordFree_valU (k : ℕ) {a : Gp} (ha : a ∈ X.I.P) (f : X.Fn A m) (hf : f ∈ X.valIn A m k) :
    X.U A m a f ∈ X.valIn A m k := by
  have hterm : ∀ y : Gp, X.rp A m y f ∈ X.valIn A m k := by
    intro y
    rw [ordFree_val] at hf ⊢
    intro g i
    exact hf _ i
  show X.I.uOp (X.rp A m) a f ∈ X.valIn A m k
  unfold Iwa.uOp
  exact finsum_induction (fun φ : Module.End A (X.Fn A m) => φ f ∈ X.valIn A m k)
    (by simp) (fun φ ψ hφ hψ => by simpa using Submodule.add_mem _ hφ hψ) (fun q => hterm _)
end
end

set_option autoImplicit false
open IsLocalRing Matrix UpperTheory.V.Hi
variable {Γ Ga Gp : Type} [Group Γ] [Group Ga] [Group Gp] (X : Frame Γ Ga Gp) {A : Type} [CommRing A] [IsCNL A] {m : ℕ}
namespace UpperTheory.V.Hi
theorem _root_.solution (τ : X.Ub →* GL (Fin m) A) (θ : X.I.T →* Aˣ) (U : Subgroup X.Ub) (f : X.Fn A m) :
    f ∈ X.Ord τ θ U ↔ f ∈ X.Sp τ θ U ∧ ∀ k, ∃ n : ℕ, (X.U A m X.I.z ^ (n + 1)) f - f ∈ X.valIn A m k := by
  have hT : ∀ k, ∀ v ∈ X.valIn A m k, X.U A m X.I.z v ∈ X.valIn A m k :=
    fun k v hv => ordFree_valU X k X.I.z_mem v hv
  have hmem : ∀ k n, f ∈ Submodule.comap (X.U A m X.I.z ^ (n + 1) - 1) (X.valIn A m k) ↔
      (X.U A m X.I.z ^ (n + 1)) f - f ∈ X.valIn A m k := by
    intro k n
    simp [Submodule.mem_comap]
  have hdir : ∀ k, Directed (· ≤ ·)
      (fun n : ℕ => Submodule.comap (X.U A m X.I.z ^ (n + 1) - 1) (X.valIn A m k)) := by
    intro k n n'
    refine ⟨(n + 1) * (n' + 1) - 1, ?_, ?_⟩
    · intro v hv
      simp only [Submodule.mem_comap, LinearMap.sub_apply, Module.End.one_apply] at hv ⊢
      have e : (n + 1) * (n' + 1) - 1 + 1 = (n + 1) * (n' + 1) := by
        have : 1 ≤ (n + 1) * (n' + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
        omega
      rw [e]
      exact ordFree_pow _ _ (hT k) (n + 1) (n' + 1) v hv
    · intro v hv
      simp only [Submodule.mem_comap, LinearMap.sub_apply, Module.End.one_apply] at hv ⊢
      have e : (n + 1) * (n' + 1) - 1 + 1 = (n' + 1) * (n + 1) := by
        have : 1 ≤ (n + 1) * (n' + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
        rw [Nat.mul_comm (n' + 1)]
        omega
      rw [e]
      exact ordFree_pow _ _ (hT k) (n' + 1) (n + 1) v hv
  simp only [Frame.Ord, Submodule.mem_inf, Submodule.mem_iInf]
  refine and_congr_right fun _ => forall_congr' fun k => ?_
  rw [Submodule.mem_iSup_of_directed _ (hdir k)]
  exact exists_congr fun n => hmem k n
end UpperTheory.V.Hi
