-- Prove2me | solution 1 for GlobalTheory.FramePull.exists_thr_up
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T04:05:32.356054+00:00
-- url     : https://prove2.me/submissions/6b2f3121-421c-4026-b39f-2e2e9ea2b2c9

import Mathlib
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_e3.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LinearIndependentOfIsExtension
import Definitions.hex_b1.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SectionFramesMoveToCoverAndRingExtension
import Theorems.hex_34.hex_33.Thm_GlobalTheory_FramePull_exists_pull
import Theorems.hex_5c.hex_cb.Thm_GlobalTheory_ConstFam_exists_sec_up
import Theorems.hex_c5.hex_c6.Thm_GlobalTheory_UU_exists_pull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.LN
noncomputable section
open GlobalTheory GlobalTheory.FramePull
open GlobalTheory.ConstFam
variable {S Z : Scheme.{0}} {G₀ : Over S} {G : Over Z} {L₀ : LB G₀.left} {L : LB G.left} {F : G.left ⟶ G₀.left}
  {π : Z ⟶ S} {N : ℕ}
variable {w : LB.Iso L (L₀.pull F)}
namespace GlobalTheory.FramePull
theorem _root_.solution (hw : w.IsGen) (hL₀ : L₀.IsLB) (hL : L.IsLB) {T : Over Z} {T₀ : Over S}
    {Φ : (T ⊗ G).left ⟶ (T₀ ⊗ G₀).left} {Ψ : (T₀ ⊗ G₀).left ⟶ (T ⊗ G).left}
    (hΨ : Ψ ≫ (snd T G).left ≫ F = (snd T₀ G₀).left) (h : Φ ≫ Ψ = 𝟙 _)
    (a : LB.Sec (LPow G L (N : ℤ) T)) : ∃ t, TransportedAlt w Φ a t := by
  obtain ⟨t, ht⟩ := exists_sec_up (φ' := fun _ : Fin 1 => (snd T G).left) (ε := fun _ => (N : ℤ))
    ((isGen_iff w).1 hw) hL₀ hL a
  have H : SecThrough w (fun _ : Fin 1 => (snd T G).left) (fun _ => (snd T G).left ≫ F) (fun _ => (N : ℤ)) a t (𝟙 _) :=
    fun Z r z p q hp hq => by
      rw [Category.comp_id]
      exact ht Z r z p q (Set.mem_iInter.2 hp) (Set.mem_iInter.2 hq)
  obtain ⟨t', ht'⟩ := exists_pull t Ψ (φ' := fun _ : Fin 1 => (snd T₀ G₀).left) (fun _ => hΨ)
  refine ⟨t', fun W r z J₀ J h₀ hJ => (ht' W _ z J₀ h₀).trans ?_⟩
  rw [Category.assoc, h]
  exact (H.sval (fun _ => (Category.id_comp _).symm) r h₀ hJ).trans (by rw [Fin.prod_univ_one])
end GlobalTheory.FramePull
