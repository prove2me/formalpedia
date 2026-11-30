-- Prove2me | solution 1 for NetworkEquilibriumCLS.LinearNash.Diss.decoder_poly
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T05:07:14.459619+00:00
-- url     : https://prove2.me/submissions/14998141-8187-44ff-bd37-8ee41e6540d2

import Definitions.hex_f6.hex_56.Def_LinearChoresCLS_LinearNashCodec
import Definitions.hex_e1.hex_1e.Def_NetworkEquilibriumCLS_LinearNash_DissNet
import Theorems.hex_81.hex_8d.Thm_NadlerCLS_decoder_of_clib
set_option autoImplicit false

namespace K345Dec
open Turing.MultiTapeTM
open LinearChoresCLS.Codec

def mOf (x : List Bool) : ℕ := min x.length (natVal x)

theorem mOf_poly : ComputableInPolyTime mOf encBits encUnary := by
  unfold mOf
  exact ComputableInPolyTime.binary_min_unary' (by fun_prop) (.of_tidy natVal_poly)

def Hd (p : List Bool × List Bool) : List Bool :=
  (List.range (mOf p.1)).map (fun q => p.2.getD (6 + q) false != p.2.getD 1 false)

attribute [local irreducible] mOf in
theorem Hd_poly : ComputableInPolyTime Hd (encPair encBits encBits) encBits := by
  have h1 := mOf_poly
  unfold Hd
  fun_prop

end K345Dec

namespace K345Dec
open NetworkEquilibriumCLS.LinearNash NetworkEquilibriumCLS.LinearNash.Diss LinearChoresCLS.Codec

theorem len_flatMap_ge {α : Type} (f : α → List Bool) (hf : ∀ a, 1 ≤ (f a).length) (l : List α) :
    l.length ≤ (l.flatMap f).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    have := hf a
    omega

theorem n_le_len (D : NorCkt) (hW : D.WF) : D.n ≤ (encNor D).length := by
  have h1 := hW.1
  have h2 := len_flatMap_ge (fun p : ℕ × ℕ => encNat p.1 ++ encNat p.2)
    (fun p => by simp [encNat]; omega) D.gates
  have h3 : D.N = D.gates.length := rfl
  unfold encNor encList
  simp only [List.length_append] at h2 ⊢
  omega

theorem mOf_spec (D : NorCkt) (hW : D.WF) : mOf (encNor D) = D.n := by
  have h1 : natVal (encNor D) = D.n := by
    unfold encNor; rw [List.append_assoc]; exact natVal_spec _ _
  unfold mOf; rw [h1]; exact min_eq_right (n_le_len D hW)

theorem getD_ofFn (H : BNet) (b : Fin H.size → Bool) (i : ℕ) :
    (List.ofFn b).getD i false = H.restrict b i := by
  unfold BNet.restrict
  split
  · rename_i h
    rw [List.getD_eq_getElem _ _ (by simpa using h)]
    simp
  · rename_i h
    rw [List.getD_eq_default _ _ (by simp; omega)]

theorem Hd_spec (D : NorCkt) (hW : D.WF) (b : Fin (dissNet D).size → Bool) :
    Hd (encNor D, List.ofFn b) = dissDecode D ((dissNet D).restrict b) := by
  unfold Hd dissDecode
  rw [mOf_spec D hW]
  apply List.map_congr_left
  intro q _
  rw [getD_ofFn (dissNet D), getD_ofFn (dissNet D)]
  have : vx D 0 (q + 1) = 6 + q := by simp [vx, base]
  rw [this]

end K345Dec

open K345Dec in
theorem solution :
    ∃ g : List (Option (Bool ⊕ Bool)) → List Bool, CookPvsNP.PolyTimeComputable g ∧
      ∀ D : NetworkEquilibriumCLS.LinearNash.NorCkt, D.WF →
        ∀ b : Fin (NetworkEquilibriumCLS.LinearNash.Diss.dissNet D).size → Bool,
          g ((NetworkEquilibriumCLS.LinearNash.encNor D).map (some ∘ Sum.inl) ++
              none :: (List.ofFn b).map (some ∘ Sum.inr)) =
            NetworkEquilibriumCLS.LinearNash.Diss.dissDecode D
              ((NetworkEquilibriumCLS.LinearNash.Diss.dissNet D).restrict b) := by
  obtain ⟨g, hg, sg⟩ := NadlerCLS.decoder_of_clib Hd Hd_poly
  refine ⟨g, hg, fun D hW b => ?_⟩
  rw [sg]
  exact Hd_spec D hW b
