-- Prove2me | solution 1 for Formalism.MainNotions.G.Inhab.funMod_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:37:30.946143+00:00
-- url     : https://prove2.me/submissions/3be016de-c354-4226-aade-81985f5f5d23

import Definitions.hex_8d.hex_5a.Def_Formalism_SharpRestriction_GrowthBounds_TensorLatticeBounds_DataRank
import Definitions.hex_ee.hex_87.Def_Formalism_SharpRestriction_GrowthBounds_TensorLatticeBounds_ExampleFunctionModuleEqSpan
import Theorems.hex_bd.hex_0f.Thm_Formalism_MainNotions_G_Inhab_mem_funMod
import Theorems.hex_84.hex_b0.Thm_Formalism_MainNotions_G_Inhab_zero_tuple_isLattice
import Theorems.hex_a0.hex_e0.Thm_Formalism_MainNotions_G_Inhab_tup_eq_smul
import Theorems.hex_bc.hex_db.Thm_Formalism_MainNotions_G_Inhab_oneFn_mem
import Theorems.hex_f7.hex_6f.Thm_Formalism_MainNotions_G_Inhab_oneFn_neg
import Theorems.hex_e0.hex_87.Thm_Formalism_MainNotions_G_Inhab_oneFn_pos
import Theorems.hex_fb.hex_a6.Thm_P2M_Formalism_MainNotions_G_Inhab_natAct_one__272d2e55828d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Inhab
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility MvPolynomial
variable {p n' : ℕ} {W Qq O Kf : Type} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Field Qq]
    [Algebra W Qq] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
    {ι : Qq →+* Kf} {σ : Qq ≃+* Qq} {j : W →+* O} {w : O}
namespace Formalism.MainNotions.G.Inhab
theorem _root_.solution (h : HidaSetting p n' W Qq O Kf ι σ j w) (Hv : (places1 h).Tup → Submodule O (places1 h).Xsp)
    (h1 : ∀ L, (1 : (places1 h).Xsp) ∈ Hv L)
    (h2 : ∀ L, (places1 h).IsLatTup L → Hv L ≤ Submodule.span O {1}) :
    (level1 h).funMod Hv = Submodule.span O {oneFn (places1 h)} := by
  apply le_antisymm
  · intro F hF
    obtain ⟨a1, a2, a3⟩ := (mem_funMod (level1 h) Hv F).1 hF
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (h2 _ (zero_tuple_isLattice h) (a1 _ (zero_tuple_isLattice h)))
    refine Submodule.mem_span_singleton.2 ⟨c, ?_⟩
    funext L
    by_cases hL : (places1 h).IsLatTup L
    · obtain ⟨γ, rfl⟩ := tup_eq_smul h L hL
      rw [a3, ← hc, Pi.smul_apply, oneFn_pos _ hL, LinearMap.map_smul_of_tower]
      have hx : (level1 h).actX γ 1 = 1 := natAct_one' (places1 h) (fun _ => rfl) _
      rw [hx]
      show c • (1 : (places1 h).Xsp) = (((1 : Oˣ) : O)) • c • (1 : (places1 h).Xsp)
      rw [Units.val_one, one_smul]
    · rw [a2 L hL, Pi.smul_apply, oneFn_neg _ hL, smul_zero]
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact oneFn_mem (places1 h) (level1 h) (fun _ => rfl) rfl Hv h1
end Formalism.MainNotions.G.Inhab
