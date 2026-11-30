-- Prove2me | solution 1 for GlobalTheory.ThetaPtDet.isThetaPt_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T05:33:16.35628+00:00
-- url     : https://prove2.me/submissions/3085328e-2cbe-41ee-a886-c31c1da3b429

import Mathlib
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_f6.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_RosatiAdj
import Definitions.hex_e4.hex_05.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_Theta1
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_7f.hex_70.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_ExistsGeneratorOfIsField
import Definitions.hex_71.hex_89.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_EndDeterminedOnTorsion
import Theorems.hex_1c.hex_b1.Thm_GlobalTheory_ThetaPtDet_corr_of_one
import Theorems.hex_c2.hex_48.Thm_GlobalTheory_ThetaPtDet_one_pullGen
import Theorems.hex_5b.hex_05.Thm_GlobalTheory_ThetaPtDet_one_mulGen
import Theorems.hex_1f.hex_56.Thm_GlobalTheory_ThetaPtDet_one_invGen
import Theorems.hex_d2.hex_9c.Thm_GlobalTheory_ThetaPtDet_one_powGen
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open GlobalTheory.ThetaPtDet
open scoped CategoryTheory.Obj
open Inh InhVV
variable (S : Scheme.{0})
namespace GlobalTheory.ThetaPtDet
theorem _root_.solution (k : ℕ) (hk : Odd k) {T : Over S} (hu : IsUnit (k : Γ(T.left, ⊤))) {I : Type}
    (x : I → (T ⟶ (zeroPolAV S).A)) : IsThetaPt (zeroPolAV S) k x (fun _ => 1) := by
  refine ⟨hk, hu, fun p => ⟨⊤, trivial, oneSec S 1 _, oneSec S _ _, ⟨fun _ => 1⟩, ⟨fun _ => 1⟩,
    fun _ => theta1 S _ _, fun _ => oneSec S _ _, fun _ => 1, 1, ?_, ?_, ?_, ?_, fun i => ⟨?_, ?_, ?_⟩,
    ?_, ?_, ?_⟩⟩
  · intro s
    haveI : IsIso (fst (overRes (T := T) ⊤) (zeroPolAV S).A) := by
      show IsIso (fst _ (𝟙_ (Over S)))
      rw [← rightUnitor_hom]; infer_instance
    haveI : IsIso (fst (overRes (T := T) ⊤) (zeroPolAV S).A).left :=
      inferInstanceAs (IsIso ((Over.forget S).map (fst (overRes (T := T) ⊤) (zeroPolAV S).A)))
    obtain ⟨r, hr⟩ := surj_appLE (fst (overRes (T := T) ⊤) (zeroPolAV S).A).left
      ((LPow (zeroPolAV S).A (zeroPolAV S).L 1 (overRes (T := T) ⊤)).U fun _ => PUnit.unit)
      (top_unique fun y _ => Set.mem_iInter.2 fun _ => trivial) le_top (s.f fun _ => PUnit.unit)
    exact ⟨r, fun j => hr.symm.trans (_root_.mul_one _).symm⟩
  · intro i j
    erw [linComb_triv_g, _root_.one_mul]; repeat erw [map_one]
  · intro i j
    erw [linComb_triv_g, _root_.one_mul]; repeat erw [map_one]
  · intro j
    simp only [oneSec, Units.val_one]
    (repeat erw [map_one]); (try erw [_root_.one_mul])
  · exact toUnit_unique _ _
  · intro j j' _ _ _
    exact corr_of_one (one_powGen _ _ fun _ => rfl) (fun _ => rfl) j j' ‹_› ‹_› ‹_›
  · refine ⟨⟨fun _ => 1⟩, ?_, ?_⟩
    · intro i j
      erw [linComb_triv_g, _root_.one_mul]; repeat erw [map_one]
    · intro j j' _ _ _
      exact corr_of_one (one_mulGen (one_mulGen (one_pullGen (fun _ => rfl) _) fun _ => rfl)
        (one_mulGen (one_pullGen (fun _ => rfl) _) (one_invGen (one_pullGen (fun _ => rfl) _))))
        (fun _ => rfl) j j' ‹_› ‹_› ‹_›
  · intro i j
    refine (map_one _).trans (Eq.symm ?_)
    exact (_root_.one_mul _).trans ((congrArg _ (map_one _)).trans (map_one _))
  · intro i j
    exact ((congrArg _ (map_one _)).trans (map_one _)).trans
      ((_root_.mul_one _).trans ((congrArg _ rfl).trans (map_one _))).symm
  · intro i
    simp
end GlobalTheory.ThetaPtDet
