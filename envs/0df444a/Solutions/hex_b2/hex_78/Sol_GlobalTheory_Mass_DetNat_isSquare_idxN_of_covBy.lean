-- Prove2me | solution 1 for GlobalTheory.Mass.DetNat.isSquare_idxN_of_covBy
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T02:49:12.51414+00:00
-- url     : https://prove2.me/submissions/52042d49-666b-4301-a145-e01b866f40df

import Mathlib
import Definitions.hex_85.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsPrimitiveSub
import Definitions.hex_81.hex_54.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianLatticeDiscriminantOrderNeZeroUnimodula
import Definitions.hex_fb.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsLatticeLatIn
import Definitions.hex_ff.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsSquareIdxNOfCovBy
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c5.hex_6e.Thm_Formalism_MainNotions_G_EpDef_lt
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_bd.hex_68.Thm_GlobalTheory_Mass_DiscOrder_exists_covBy
import Theorems.hex_18.hex_95.Thm_GlobalTheory_Mass_DiscOrder_idxN_eq_one
import Theorems.hex_23.hex_e4.Thm_GlobalTheory_Mass_DiscOrder_idxN_mul
import Theorems.hex_c0.hex_01.Thm_GlobalTheory_Mass_DiscOrder_idxN_ne_zero
import Theorems.hex_75.hex_0a.Thm_GlobalTheory_Mass_DiscOrder_lattice_between


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S.Lat GlobalTheory.Mass GlobalTheory.Mass.DiscOrder Formalism.HermitianLatticesTheory
open scoped Classical
open GlobalTheory GlobalTheory.Mass GlobalTheory.Mass.DetNat
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
omit [StarRing K] [FiniteDimensional K V]
namespace GlobalTheory.Mass.DetNat
theorem _root_.solution {X : Submodule (𝓞 K) V} (hX : Submodule.IsLattice K X) : ∀ (n : ℕ)
    (Y : Submodule (𝓞 K) V), Submodule.IsLattice K Y → X ≤ Y → idxN Y X = n →
    (∀ Z Z' : Submodule (𝓞 K) V, X ≤ Z → Z ⋖ Z' → Z' ≤ Y → IsSquare (idxN Z' Z)) → IsSquare n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro Y hY hXY hn hsq
    by_cases hYX : Y ≤ X
    · rw [← hn, GlobalTheory.Mass.DiscOrder.idxN_eq_one.2 hYX]
      exact ⟨1, rfl⟩
    · have hlt : X < Y := lt_of_le_of_ne hXY (fun h => hYX (h ▸ le_rfl))
      obtain ⟨Z, hXZ, hZY⟩ := GlobalTheory.Mass.DiscOrder.exists_covBy hY.fg hlt
      have hZ : Submodule.IsLattice K Z := GlobalTheory.Mass.DiscOrder.lattice_between hX hY hXZ hZY.le
      have hmul : idxN Z X * idxN Y Z = idxN Y X := GlobalTheory.Mass.DiscOrder.idxN_mul hXZ hZY.le
      have hne : idxN Y X ≠ 0 := GlobalTheory.Mass.DiscOrder.idxN_ne_zero hX hY.fg
      have h1 : idxN Y Z ≠ 1 := fun h => not_le_of_gt hZY.lt (GlobalTheory.Mass.DiscOrder.idxN_eq_one.1 h)
      have ha : idxN Z X ≠ 0 := fun h0 => hne (by rw [← hmul, h0, zero_mul])
      have hb : idxN Y Z ≠ 0 := fun h0 => hne (by rw [← hmul, h0, mul_zero])
      have hlt' : idxN Z X < n := by
        rw [← hn, ← hmul]
        have ha1 : 1 ≤ idxN Z X := Nat.one_le_iff_ne_zero.2 ha
        have hb2 : 2 ≤ idxN Y Z := by omega
        nlinarith
      have hsZ := ih _ hlt' Z hZ hXZ rfl (fun A B h1 h2 h3 => hsq A B h1 h2 (h3.trans hZY.le))
      have hsY := hsq Z Y hXZ hZY le_rfl
      rw [← hn, ← hmul]
      exact hsZ.mul hsY
end GlobalTheory.Mass.DetNat
