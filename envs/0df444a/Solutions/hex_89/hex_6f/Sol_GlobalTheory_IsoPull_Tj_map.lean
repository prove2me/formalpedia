-- Prove2me | solution 1 for GlobalTheory.IsoPull.Tj_map
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:06:45.847345+00:00
-- url     : https://prove2.me/submissions/590ac6e6-75fe-463c-a6c5-7f7d8ea83ed8

import Mathlib
import Definitions.hex_af.hex_80.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RingEquivPlaceCorrespondencePlaceUnder
import Definitions.hex_ce.hex_29.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_BaseChangeIsomorphicFields
import Definitions.hex_48.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsSplitChartOfBasis
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false


section
noncomputable section
namespace GlobalTheory.LFun.ConjPlace
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.PRep GlobalTheory.AdelicU
open Formalism.MainNotions.SchurIrreducible (IsSplit)
open GlobalTheory.LGrp (bcParam)
section Doset
variable {K K' : Type} [Field K] [Field K'] {n : ℕ}
open Classical
private theorem portHelper2b6b09af098d (O : Subring K) (ϖ : Kˣ) (j : ℕ) (g : GL (Fin n) K) : Tj ℂ n O ϖ j g =
    if ∃ a ∈ GLint (Fin n) O, ∃ b ∈ GLint (Fin n) O, g = a * dGL n ϖ j * b then 1 else 0 := by
  simp only [Tj, Set.indicator_apply, Set.mem_setOf_eq, Units.ext_iff, Units.val_mul, Pi.one_apply]
  rfl
end Doset
end GlobalTheory.LFun.ConjPlace
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Topology Matrix
open GlobalTheory.CuspRep
open scoped ContDiff
open GlobalTheory GlobalTheory.IsoPull
open Formalism.UG GlobalTheory.LFun GlobalTheory.PRep

theorem solution {F F' : Type} [Field F] [Field F'] {n : ℕ} (c : F ≃+* F') {O : Subring F} {O' : Subring F'}
    (hK : ∀ g, g ∈ GLint (Fin n) O ↔ Units.mapEquiv c.mapMatrix.toMulEquiv g ∈ GLint (Fin n) O') (ϖ : Fˣ) (j : ℕ)
    (g : GL (Fin n) F) : Tj ℂ n O' (c ϖ) j (Units.mapEquiv c.mapMatrix.toMulEquiv g) = Tj ℂ n O ϖ j g := by
  classical
  set G : GL (Fin n) F ≃* GL (Fin n) F' := Units.mapEquiv c.mapMatrix.toMulEquiv with hG
  have hGv : ∀ g i j, (G g).1 i j = c (g.1 i j) := fun _ _ _ => rfl
  have e : G (ConjPlace.dGL n ϖ j) = ConjPlace.dGL n (Units.map (c : F →* F') ϖ) j :=
    Units.ext (Matrix.ext fun a b => by
      rw [hGv]
      simp only [ConjPlace.dGL, diagJ, Matrix.diagonal_apply]
      split_ifs <;> simp)
  refine (GlobalTheory.LFun.ConjPlace.portHelper2b6b09af098d O' (Units.map (c : F →* F') ϖ) j _).trans ?_
  rw [GlobalTheory.LFun.ConjPlace.portHelper2b6b09af098d, ← e]
  refine if_congr ⟨?_, ?_⟩ rfl rfl
  · rintro ⟨a, ha, b, hb, H⟩
    obtain ⟨a, rfl⟩ := G.surjective a
    obtain ⟨b, rfl⟩ := G.surjective b
    rw [← map_mul, ← map_mul, G.apply_eq_iff_eq] at H
    exact ⟨a, (hK a).2 ha, b, (hK b).2 hb, H⟩
  · rintro ⟨a, ha, b, hb, H⟩
    exact ⟨_, (hK a).1 ha, _, (hK b).1 hb, by rw [H, map_mul, map_mul]⟩
