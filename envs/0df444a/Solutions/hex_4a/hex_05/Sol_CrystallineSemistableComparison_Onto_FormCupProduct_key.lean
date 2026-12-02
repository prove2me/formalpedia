-- Prove2me | solution 1 for CrystallineSemistableComparison.Onto.FormCupProduct.key
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T11:27:09.534154+00:00
-- url     : https://prove2.me/submissions/8a0441ee-94db-4f8c-be7b-dc7f2aa2ea57

import Definitions.hex_d8.hex_5a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FirstChernCoboundary
import Definitions.hex_08.hex_b0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_TotPairing
import Definitions.hex_d0.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StCocycle
import Definitions.hex_a9.hex_39.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_FormCup
import Theorems.hex_b2.hex_b0.Thm_CrystallineSemistableComparison_Onto_FormCupProduct_lift_mul_mem
import Theorems.hex_b3.hex_f9.Thm_CrystallineSemistableComparison_Onto_FormCupProduct_lv_last
import Theorems.hex_92.hex_9b.Thm_CrystallineSemistableComparison_Onto_FormCupProduct_form_map
import Theorems.hex_d8.hex_1f.Thm_CrystallineSemistableComparison_Pb_pdPow_eq
import Theorems.hex_16.hex_8f.Thm_GlobalTheory_LogCris_Thick_J_le_pdPow_one
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto CrystallineSemistableComparison.Onto.FormCupProduct
open CrystallineSemistableComparison.Onto Pb HT
variable {K : Type} [Field K] {Z : Scheme.{0}} {q : Z ⟶ Spec (CommRingCat.of K)} {V : Z.Opens}
namespace CrystallineSemistableComparison.Onto.FormCupProduct
theorem _root_.solution (Λ : Lifts q V) {a a' : ℕ} (g₀ h₀ : Sec q V) (g : Fin a → Sec q V) (h : Fin a' → Sec q V)
    (s : ComposableArrows (inU q V).FullSubcategory (a + a')) :
    (s.map (homOfLE (Fin.le_last (CH.front (rfl : a + a' = a + a') (Fin.last a))))).hom.φ
        (Λ.form g₀ g ((CH.front_mono (rfl : a + a' = a + a')).functor ⋙ s)) *
      (s.map (homOfLE (Fin.le_last (CH.back (rfl : a + a' = a + a') (Fin.last a'))))).hom.φ
        (Λ.form h₀ h ((CH.back_mono (rfl : a + a' = a + a')).functor ⋙ s)) -
      Λ.form (g₀ * h₀) (Fin.append g h) s ∈ (s.obj (Fin.last (a + a'))).obj.pdPow (a + a' + 1) := by
  rw [form_map Λ s _ (CH.front_mono rfl), form_map Λ s _ (CH.back_mono rfl), form_eq Λ s, Fin.prod_univ_add]
  have e1 : ∀ k : Fin a, (Fin.castAdd a' k).succ = CH.front (rfl : a + a' = a + a') k.succ :=
    fun k => Fin.ext (by simp [CH.front])
  have e2 : ∀ k : Fin a, (Fin.castAdd a' k).castSucc = CH.front (rfl : a + a' = a + a') k.castSucc :=
    fun k => Fin.ext (by simp [CH.front])
  have e3 : ∀ k : Fin a', (Fin.natAdd a k).succ = CH.back (rfl : a + a' = a + a') k.succ :=
    fun k => Fin.ext (by simp [CH.back]; omega)
  have e4 : ∀ k : Fin a', (Fin.natAdd a k).castSucc = CH.back (rfl : a + a' = a + a') k.castSucc :=
    fun k => Fin.ext (by simp [CH.back])
  have e5 : CH.back (rfl : a + a' = a + a') (Fin.last a') = Fin.last (a + a') := Fin.ext (by simp [CH.back])
  simp only [Fin.append_left, Fin.append_right, e1, e2, e3, e4, e5, lv_last]
  have hF := prod_mem_pdPow (s.obj (Fin.last (a + a'))).obj a
    (fun k => lv Λ s (CH.front rfl k.succ) (g k) - lv Λ s (CH.front rfl k.castSucc) (g k))
    fun k => lv_diff_mem Λ s _ _ _
  have hB := prod_mem_pdPow (s.obj (Fin.last (a + a'))).obj a'
    (fun k => lv Λ s (CH.back rfl k.succ) (h k) - lv Λ s (CH.back rfl k.castSucc) (h k))
    fun k => lv_diff_mem Λ s _ _ _
  have hl : lv Λ s (CH.front rfl (Fin.last a)) g₀ * Λ.v _ h₀ - Λ.v _ (g₀ * h₀) ∈
      (s.obj (Fin.last (a + a'))).obj.J := by
    have := add_mem (Ideal.mul_mem_right (Λ.v _ h₀) _ (lv_sub_mem Λ s (CH.front rfl (Fin.last a)) g₀))
      (lift_mul_mem Λ _ g₀ h₀)
    convert this using 1
    ring
  have := dividedPowerFiltration_mul (s.obj (Fin.last (a + a'))).obj.δ 1 (a + a')
    ((s.obj (Fin.last (a + a'))).obj.J_le_pdPow_one hl) (dividedPowerFiltration_mul (s.obj (Fin.last (a + a'))).obj.δ a a' hF hB)
  rw [show 1 + (a + a') = a + a' + 1 by omega] at this
  rw [Pb.pdPow_eq]
  convert this using 1
  ring
end CrystallineSemistableComparison.Onto.FormCupProduct
