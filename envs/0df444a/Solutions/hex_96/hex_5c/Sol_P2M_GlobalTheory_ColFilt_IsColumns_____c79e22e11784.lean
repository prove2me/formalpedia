-- Prove2me | solution 1 for P2M_GlobalTheory_ColFilt_IsColumns_____c79e22e11784
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:14:36.451272+00:00
-- url     : https://prove2.me/submissions/fcb779cf-e9c1-4150-b26a-23e0e5f76ec7

import Mathlib
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_d5.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveTotalOfColumns
import Theorems.hex_19.hex_bf.Thm_GlobalTheory_ColFilt_restr_v

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits CochainComplex CochainComplex.HomComplex
open GlobalTheory GlobalTheory.ColFilt
universe v u
variable {C : Type u} [Category.{v} C] [Preadditive C]
variable {K : CochainComplex C ℤ} {Col : ℤ → CochainComplex C ℤ} (ι : ∀ p k t, p + k = t → ((Col p).X k ⟶ K.X t))
  (I : CochainComplex C ℤ)
variable {ι}
namespace GlobalTheory.ColFilt
namespace IsColumns
theorem _root_.solution (hK : IsColumns K Col ι) {p n m n' m' : ℤ} (hn : n + p = n') (hm : m + p = m') (h : n + 1 = m)
    {α : Cochain K I n} {p₀ : ℤ} (hp : p₀ ≤ p) (hα : α ∈ van ι I p₀ n) :
    restr ι I p m m' hm (δ n m α) = δ n' m' (restr ι I p n n' hn α) := by
  ext k q hq
  rw [restr_v ι I p m m' hm _ k (p + k) q rfl hq (by omega),
    δ_v n m h α (p + k) q _ (q - 1) (p + k + 1) rfl rfl,
    δ_v n' m' (by omega) _ k q hq (q - 1) (k + 1) rfl rfl,
    restr_v ι I p n n' hn _ k (p + k) (q - 1) rfl _ (by omega),
    restr_v ι I p n n' hn _ (k + 1) (p + k + 1) q (by omega) _ (by omega),
    Preadditive.comp_add, Linear.comp_units_smul,
    hK.diff p k (p + k) (k + 1) (p + k + 1) rfl (by omega) rfl _ (fun c l h'' hc => hα c l _ h'' _ _ (by omega)),
    smul_smul, ← Int.negOnePow_add, hm, Category.assoc]
end IsColumns
end GlobalTheory.ColFilt
