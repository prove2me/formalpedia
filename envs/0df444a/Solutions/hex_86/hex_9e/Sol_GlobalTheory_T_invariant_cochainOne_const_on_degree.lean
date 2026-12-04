-- Prove2me | solution 1 for GlobalTheory.T.invariant_cochainOne_const_on_degree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T22:58:35.939043+00:00
-- url     : https://prove2.me/submissions/d9072786-c46b-4c7d-9016-2d6fdf513fc0

import Mathlib
import Definitions.hex_e5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantCochainOneConstOnDegree
import Definitions.hex_76.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EllFamNontrivial
import Definitions.hex_67.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FstTszeSec
import Definitions.hex_79.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantCochainOneConstOnDegreeStatement
import Theorems.hex_65.hex_07.Thm_GlobalTheory_AnPer_Charts_invCochain_const


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory GlobalTheory.CatCoh GlobalTheory.AnPer GlobalTheory.AnPer.Charts TopologicalSpace
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {I : Type} [Fintype I] {g : ℕ} {Λ : Type} [AddCommGroup Λ] {F : Fam I g Λ} (K : Charts F), K.Rich → ∀ (h : C1 K.Oc) (l : Λ), (∀ (T T' T'' : K.Obj) (φ : T ⟶ T') (ψ : T' ⟶ T''), φ.deg = l → ψ.deg = 0 → h T T'' (φ ≫ ψ) = ψ.φ (h T T' φ)) → (∀ (T T' T'' : K.Obj) (φ : T ⟶ T') (ψ : T' ⟶ T''), φ.deg = 0 → ψ.deg = l → h T T'' (φ ≫ ψ) = h T' T'' ψ) → ∃ p : Hol F.V, ∀ (T T' : K.Obj) (φ : T ⟶ T'), φ.deg = l → h T T' φ = algebraMap (Hol F.V) T'.C p := by
  first | exact @GlobalTheory.AnPer.Charts.invCochain_const | exact GlobalTheory.AnPer.Charts.invCochain_const | (intros; apply GlobalTheory.AnPer.Charts.invCochain_const <;> assumption)
end _root_.GlobalTheory.T
