-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.DVR.wu_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T07:57:22.919639+00:00
-- url     : https://prove2.me/submissions/91b224af-cf5c-410d-8250-24107fcc4014

import Definitions.hex_59.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_AppCompatGeneric
import Definitions.hex_dc.hex_d0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_CubicalStructures_CubicalPullBaseChangeSt
import Definitions.hex_c8.hex_89.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdIso
import Theorems.hex_48.hex_9f.Thm_ReciprocityTheory_ChartRestriction_G_DVR_tu_def
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
namespace ReciprocityTheory.ChartRestriction.G.DVR
open ReciprocityTheory.ChartRestriction.G.Semi
section TU
variable {X Y Z : Scheme.{0}} {ι : Type} (U : ι → X.Opens) (u : ∀ p, Γ(X, U p)ˣ)
variable {U u}
end TU
section TrPull
variable {X Y Z : Scheme.{0}} (L : LB X)
end TrPull
section IsoUnits
variable {X Y : Scheme.{0}} {L M : LB X}
private lemma res_pullU_mul_inv_mul_of_res_eq {T S : Scheme.{0}} (f : S ⟶ T) {O A B C D : T.Opens} {V : S.Opens}
    (hA : O ≤ A) (hB : O ≤ B) (hC : O ≤ C) (hD : O ≤ D) (hV : V ≤ f ⁻¹ᵁ O)
    (s : Γ(T, A)ˣ) (m : Γ(T, B)ˣ) (l : Γ(T, C)ˣ) (s' : Γ(T, D)ˣ)
    (H : res hA s = res hB m * (res hC l)⁻¹ * res hD s') :
    res (hV.trans (preimage_le_preimage_of_le f hA)) (pullU f A s) =
      res (hV.trans (preimage_le_preimage_of_le f hB)) (pullU f B m) *
        (res (hV.trans (preimage_le_preimage_of_le f hC)) (pullU f C l))⁻¹ *
        res (hV.trans (preimage_le_preimage_of_le f hD)) (pullU f D s') := by
  have H2 := congrArg (fun z => res hV (pullU f O z)) H
  simp only [map_mul, map_inv, pullU_res_eq_res_map_homOfLE, res_res_eq_res_trans'] at H2
  exact H2
end IsoUnits
section LinCombIsoGen
variable {X Y : Scheme.{0}} {L M : LB X}
end LinCombIsoGen
section SecIso
variable {Y : Scheme.{0}} {A B : LB Y} (u : LB.Iso A B) (t : LB.Sec B)
variable {u}
end SecIso
section BoxSec
variable {X X' : Scheme.{0}} (L : LB X) {j : ℕ} (pr : Fin j → (X' ⟶ X)) (k : ℤ)
end BoxSec
end ReciprocityTheory.ChartRestriction.G.DVR
end
end

set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.DVR
open ReciprocityTheory.ChartRestriction.G.Semi
variable {X Y : Scheme.{0}} {L M : LB X}
namespace ReciprocityTheory.ChartRestriction.G.DVR
theorem _root_.solution (w : LB.Iso L M) (hw : w.IsGen) {V : Y.Opens} {ψ : Y ⟶ X} {a a' : M.ι} {b b' : L.ι}
    (hV : V ≤ ψ ⁻¹ᵁ ((M.U a ⊓ L.U b) ⊓ (M.U a' ⊓ L.U b'))) :
    wu w V ψ a b = tr M V ψ a a' * (tr L V ψ b b')⁻¹ * wu w V ψ a' b' := by
  have c0 : V ≤ ψ ⁻¹ᵁ (LB.div M L).U (a, b) := hV.trans (preimage_le_preimage_of_le ψ inf_le_left)
  have c0' : V ≤ ψ ⁻¹ᵁ (LB.div M L).U (a', b') := hV.trans (preimage_le_preimage_of_le ψ inf_le_right)
  have c1 : V ≤ ψ ⁻¹ᵁ (M.U a ⊓ M.U a') :=
    hV.trans (preimage_le_preimage_of_le ψ (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left)))
  have c2 : V ≤ ψ ⁻¹ᵁ (L.U b ⊓ L.U b') :=
    hV.trans (preimage_le_preimage_of_le ψ (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right)))
  have K := res_pullU_mul_inv_mul_of_res_eq ψ (O := (LB.div M L).U (a, b) ⊓ (LB.div M L).U (a', b')) inf_le_left
    (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left))
    (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right)) inf_le_right hV
    (w.s (a, b)) (M.g a a') (L.g b b') (w.s (a', b')) (hw (a, b) (a', b'))
  have e1 : wu w V ψ a b = res c0 (pullU ψ _ (w.s (a, b))) := tu_def (U := (LB.div M L).U) (u := w.s) c0
  have e2 : wu w V ψ a' b' = res c0' (pullU ψ _ (w.s (a', b'))) :=
    tu_def (U := (LB.div M L).U) (u := w.s) c0'
  have e3 : tr M V ψ a a' = res c1 (pullU ψ _ (M.g a a')) := by
    unfold tr
    exact dif_pos c1
  have e4 : tr L V ψ b b' = res c2 (pullU ψ _ (L.g b b')) := by
    unfold tr
    exact dif_pos c2
  calc wu w V ψ a b = _ := e1
    _ = _ := K
    _ = tr M V ψ a a' * (tr L V ψ b b')⁻¹ * wu w V ψ a' b' := by
      rw [e2, e3, e4]
      all_goals exact rfl
end ReciprocityTheory.ChartRestriction.G.DVR
