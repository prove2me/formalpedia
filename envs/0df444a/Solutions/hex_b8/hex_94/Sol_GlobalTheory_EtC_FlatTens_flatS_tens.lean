-- Prove2me | solution 1 for GlobalTheory.EtC.FlatTens.flatS_tens
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:50:24.004239+00:00
-- url     : https://prove2.me/submissions/b128cd14-e8ff-4e27-9e98-0e3c84f97443

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_96.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocForallFinset
import Definitions.hex_a7.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatTensorOfFlatComplexes
import Theorems.hex_dd.hex_c4.Thm_GlobalTheory_EtC_FlatTens_loc_trans
import Theorems.hex_39.hex_e8.Thm_GlobalTheory_EtC_FlatTens_lift_res
import Theorems.hex_e2.hex_ef.Thm_GlobalTheory_EtC_FlatTens_nat_apply
import Theorems.hex_f4.hex_49.Thm_GlobalTheory_EtC_FlatTens_tens_locIm
import Theorems.hex_78.hex_2a.Thm_GlobalTheory_EtC_FlatTens_tens_locZero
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
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open scoped DirectSum TensorProduct
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.FlatTens
open TensorProduct
variable {R : Type} [CommRing R]
namespace GlobalTheory.EtC.FlatTens
theorem _root_.solution : ∀ (R : Type) [CommRing R] {I J T : Cx R} (τ : Pair I J T), τ.IsTensor → (∀ t, FlatS (I.X t)) →
    (∀ t, FlatS (J.X t)) → ∀ w, FlatS (T.X w) := by
  intro R _ I J T τ hτ hI hJ w
  choose PI φI sI iI fI using hI
  choose PJ φJ sJ iJ fJ using hJ
  refine ⟨tensP (fun p : {p : ℤ × ℤ // p.1 + p.2 = w} => PI p.1.1) (fun p => PJ p.1.2),
    tensMap (fun p => φI p.1.1) (fun p => φJ p.1.2) ≫ liftN τ w, ?_, ?_, ?_⟩
  · intro U y
    refine loc_trans (loc_mono (fun V g h => ?_) (hτ.1 U w y))
    obtain ⟨x, hx⟩ := h
    refine loc_mono (fun W k h' => ?_) (tens_locIm (fun p : {p : ℤ × ℤ // p.1 + p.2 = w} => φI p.1.1)
      (fun p => φJ p.1.2) (fun p => sI p.1.1) (fun p => sJ p.1.2) V x)
    obtain ⟨z, hz⟩ := h'
    refine ⟨z, ?_⟩
    rw [NatTrans.comp_app, ModuleCat.hom_comp, LinearMap.comp_apply, hz]
    change τ.lift W w (Tens.res k w x) = _
    rw [lift_res, hx]
    simp [Sec.res]
  · intro U x hx
    refine loc_trans (loc_mono (fun V g h => ?_) (hτ.2 U w _ hx))
    have h' : ((tensMap (fun p : {p : ℤ × ℤ // p.1 + p.2 = w} => φI p.1.1) (fun p => φJ p.1.2)).app (op V)).hom
        (((tensP (fun p : {p : ℤ × ℤ // p.1 + p.2 = w} => PI p.1.1) (fun p => PJ p.1.2)).map g.op).hom x) = 0 := by
      rw [nat_apply]
      exact h
    refine loc_mono (fun W k h'' => ?_) (tens_locZero (fun p : {p : ℤ × ℤ // p.1 + p.2 = w} => φI p.1.1)
      (fun p => φJ p.1.2) (fun p => sI p.1.1) (fun p => sJ p.1.2) (fun p => iI p.1.1) (fun p => iJ p.1.2) V _ h')
    rw [op_comp, Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply]
    exact h''
  · intro U hU
    haveI : ∀ p : {p : ℤ × ℤ // p.1 + p.2 = w}, Module.Flat (ULift.{1} R) ((PI p.1.1).obj (op U)) := fun p => fI _ U hU
    haveI : ∀ p : {p : ℤ × ℤ // p.1 + p.2 = w}, Module.Flat (ULift.{1} R) ((PJ p.1.2).obj (op U)) := fun p => fJ _ U hU
    haveI : ∀ p : {p : ℤ × ℤ // p.1 + p.2 = w},
        Module.Flat (ULift.{1} R) ((PI p.1.1).obj (op U) ⊗[ULift.{1} R] (PJ p.1.2).obj (op U)) := fun p => inferInstance
    exact Module.Flat.directSum
end GlobalTheory.EtC.FlatTens
