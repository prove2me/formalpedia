-- Prove2me | solution 1 for CrystallineSemistableComparison.D.powers_abs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T18:16:23.202743+00:00
-- url     : https://prove2.me/submissions/8535a264-1900-4185-8ca8-4e886bf53d57

import Mathlib
import Definitions.hex_82.hex_bf.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_PfFrom
import Definitions.hex_9b.hex_32.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_TestOfPre
import Definitions.hex_6e.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_ExactUpToSpan
import Theorems.hex_d4.hex_24.Thm_CrystallineSemistableComparison_D_injUpTo_span
import Theorems.hex_7f.hex_d9.Thm_CrystallineSemistableComparison_D_exactUpTo_span
import Theorems.hex_9c.hex_8a.Thm_CrystallineSemistableComparison_D_mkPowers_dK
import Theorems.hex_1d.hex_60.Thm_CrystallineSemistableComparison_D_Leaf_cech_tens
import Theorems.hex_f7.hex_68.Thm_CrystallineSemistableComparison_D_Leaf_wp_cof
import Theorems.hex_7e.hex_c5.Thm_CrystallineSemistableComparison_D_Leaf_wp_ex
import Theorems.hex_4f.hex_f1.Thm_CrystallineSemistableComparison_D_Leaf_wp_pf
import Theorems.hex_f4.hex_c2.Thm_CrystallineSemistableComparison_D_Leaf_wp_rel
import Theorems.hex_e1.hex_5f.Thm_CrystallineSemistableComparison_D_cech_tens
import Theorems.hex_72.hex_5f.Thm_GlobalTheory_CompanionTheory_PerfectRing_wp_pf
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory TensorProduct GroundTheory.PAdicHodge CrystallineSemistableComparison.CH
universe v' u'
open CrystallineSemistableComparison CrystallineSemistableComparison.D
namespace CrystallineSemistableComparison.D
theorem _root_.solution {R : Type} [CommRing R] [IsDomain R] [ValuationRing R] (p : ℕ) [Fact p.Prime]
    {T : Type u'} [Category.{v'} T] (j : T ⥤ PfC p R)
    (r : ℕ → R) (hr : IsRt p r) (hdiv : ∀ a : R, a ≠ 0 → ∃ M : ℕ, a ∣ r 0 ^ M)
    (N : Type) [AddCommGroup N] [Module R N]
    (A : PfC p R) (B : Type) [CommRing B] [Algebra R B] [Algebra A.obj B] [IsScalarTower R A.obj B] (hB : Pf p B)
    (hC : Cov p (fun k => algebraMap R A.obj (r k)) B)
    (H1 : ∀ (t : T) (x : A ⟶ j.obj t), ∃ y : pfOb (R := R) B hB ⟶ j.obj t, pfFrom A B hB ≫ y = x)
    (H3 : ∃ (t₀ : T) (g : pfOb (R := R) B hB ⟶ j.obj t₀),
      (∀ (t : T) (y : pfOb (R := R) B hB ⟶ j.obj t), ∃! φ : t₀ ⟶ t, g ≫ j.map φ = y) ∧
      Almost (Ideal.span (Set.range r)) ((tensF p R N).map g).hom) :
    ∃ P : Powers j A, P.Good j (tensF p R N) (Ideal.span (Set.range r)) := by
  choose K iK aK ι hι using fun n => Leaf.wp_ex A.obj B n
  let _ : ∀ n, Algebra R (K n) := fun n => ((algebraMap A.obj (K n)).comp (algebraMap R A.obj)).toAlgebra
  have _ : ∀ n, IsScalarTower R A.obj (K n) := fun n => IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨h0, h1, δ, hδ⟩ := Leaf.wp_cof A.obj B K ι hι
  have hrel := Leaf.wp_rel A.obj B K ι δ hι hδ
  have hK : ∀ n, Pf p (K n) := fun n => Leaf.wp_pf p A.obj B (K n) n (ι n) (hι n) A.property hB
  obtain ⟨hc1, hc2⟩ := Leaf.cech_tens p R r N A.obj B K ι δ hr hdiv A.property hB hC hι hδ
  refine ⟨mkPowers j A B hB K hK ι hι δ hδ hrel h0 h1, H1, fun s hs => ⟨?_, fun n => ?_⟩, H3⟩
  · refine injUpTo_span _ _ (fun s' hs' => ?_) s hs
    obtain ⟨k, rfl⟩ := hs'
    intro w hw
    rw [mkPowers_dK] at hw
    exact hc1 w hw k
  · refine exactUpTo_span _ _ _ (fun s' hs' => ?_) s hs
    obtain ⟨k, rfl⟩ := hs'
    intro w hw
    rw [mkPowers_dK] at hw
    obtain ⟨x, hx⟩ := hc2 n w hw k
    exact ⟨x, (mkPowers_dK j A B hB K hK ι hι δ hδ hrel h0 h1 N n x).trans hx⟩
end CrystallineSemistableComparison.D
