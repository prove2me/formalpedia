-- Prove2me | solution 1 for GlobalTheory.BesselCompare.besChar_eq_valOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T23:05:47.128452+00:00
-- url     : https://prove2.me/submissions/f38ab6ac-f568-4390-b0b9-ae3da7ec0b14

import Mathlib
import Definitions.hex_c8.hex_bb.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedBessel
import Definitions.hex_10.hex_d8.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_BesselDatum
import Definitions.hex_cc.hex_90.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_BesselPeriodPositionOneEqZero
import Definitions.hex_0c.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MemberDatumOfFlagTie
import Theorems.hex_9d.hex_c5.Thm_GlobalTheory_BesselCompare_subOne_iff
import Theorems.hex_d2.hex_b1.Thm_GlobalTheory_BesselCompare_NFlag_eMat
import Theorems.hex_04.hex_5c.Thm_GlobalTheory_BesselCompare_closure_prop
import Theorems.hex_03.hex_01.Thm_GlobalTheory_BesselCompare_isBesVal_unique
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.IndefiniteRowSideFullHecke.BesselData
open scoped TensorProduct
open GlobalTheory GlobalTheory.BesselCompare
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.BesselCompare
theorem _root_.solution (ψ : AddChar (AF D.host.F) ℂ) {A B : HSp D} {ι : A.V →ₗ[D.host.E] B.V} (b : BesDat A B ι)
    (e f : Fin b.ρ → B.V) (z : B.V) (he : b.e = eMat B e) (hz : b.z = co B z)
    (ef : ∀ i j, B.hD (e i) (f j) = if i = j then 1 else 0) (zf : ∀ i, B.hD z (f i) = 0)
    (n : GA D B) (hn : n ∈ NFlag B b.e) : besChar ψ b n = valOf ψ B e f z b.c n := by
  have hze : ∀ i, B.hD z (e i) = 0 := fun i => by
    have := congrFun b.z_perpE i
    rwa [he, hz, cT_mulVec] at this
  have hee : ∀ j i, B.hD (e j) (e i) = 0 := fun j i => by
    have := congrFun (congrFun b.e_iso.2 i) j
    rwa [he, cT_mul] at this
  rw [he, NFlag_eMat] at hn
  have key : ∀ x, (∀ i, B.hD x (e i) = 0) →
      ∃ a, (subOne B n).mulVec (ratV (co B x)) = ((eMat B e).map (incA D)).mulVec a := by
    intro x hx
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 ((closure_prop B e n hn).2 x hx)
    exact ⟨a, (subOne_iff B e n x a).2 (by rw [ha, add_sub_cancel])⟩
  have hex : ∃ v, IsBesVal ψ b n v := by
    choose a ha using fun j => key (e j) (hee j)
    obtain ⟨a', ha'⟩ := key z hze
    refine ⟨_, a, a', ?_, ?_, rfl⟩
    · rw [he]; exact ha
    · rw [he, hz]; exact ha'
  unfold besChar
  rw [dif_pos hex]
  exact isBesVal_unique ψ b e f z he hz ef zf n _ hex.choose_spec
end GlobalTheory.BesselCompare
