-- Prove2me | solution 1 for GlobalTheory.TateTop.finite_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T15:05:26.286189+00:00
-- url     : https://prove2.me/submissions/09571379-017f-440e-a0b1-a3e172edb816

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_f3.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousFixingSubgroupEquiv
import Definitions.hex_1e.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_H2EquivOfTorsionCharacter
import Theorems.hex_20.hex_0b.Thm_GlobalTheory_TateTop_smul_eq_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc GlobalTheory.Cyc.TwistLift
open Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.TateTop
variable {l : ℕ} [Fact l.Prime] {G : Type} [Group G] [TopologicalSpace G]
variable {χ : G →* ℤ_[l]ˣ} {M : Type} [AddCommGroup M] [Module ℤ_[l] M] {r : ℕ}
namespace GlobalTheory.TateTop
theorem _root_.solution (htor : ∀ a : M, ∃ r : ℕ, (l : ℤ_[l]) ^ r • a = 0) {S : Set M} (hS : S.Finite) :
    ∃ r : ℕ, Finite (Submodule.span ℤ_[l] S) ∧
      ∀ m : Submodule.span ℤ_[l] S, (l : ℤ_[l]) ^ r • m = 0 := by
  choose e he using htor
  obtain ⟨r, hr⟩ := (hS.image e).bddAbove
  have hM : ∀ m : Submodule.span ℤ_[l] S, (l : ℤ_[l]) ^ r • m = 0 := fun m => by
    have h1 : Submodule.span ℤ_[l] S ≤ Submodule.torsionBy ℤ_[l] M ((l : ℤ_[l]) ^ r) :=
      Submodule.span_le.2 fun a ha => by
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (hr ⟨a, ha, rfl⟩)
        rw [SetLike.mem_coe, Submodule.mem_torsionBy_iff, hk, pow_add, mul_smul, he, smul_zero]
    exact Subtype.ext (h1 m.2)
  refine ⟨r, ?_, hM⟩
  have : NeZero (l ^ r) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
  have := Module.Finite.span_of_finite ℤ_[l] hS
  let : Module (ZMod (l ^ r)) (Submodule.span ℤ_[l] S) := AddCommGroup.zmodModule fun m => by
    rw [← Nat.cast_smul_eq_nsmul ℤ_[l], Nat.cast_pow, hM]
  let f : Submodule.span ℤ_[l] S →ₛₗ[(PadicInt.toZModPow r : ℤ_[l] →+* ZMod (l ^ r))]
      Submodule.span ℤ_[l] S :=
    { toFun := id
      map_add' := fun _ _ => rfl
      map_smul' := fun a m => by
        rw [id, id, smul_eq_val hM, ← Nat.cast_smul_eq_nsmul (ZMod (l ^ r)), ZMod.natCast_zmod_val] }
  have : Module.Finite (ZMod (l ^ r)) (Submodule.span ℤ_[l] S) :=
    Module.Finite.of_surjective f Function.surjective_id
  exact @Module.finite_of_finite (ZMod (l ^ r)) _ _ _ _ _ this
end GlobalTheory.TateTop
