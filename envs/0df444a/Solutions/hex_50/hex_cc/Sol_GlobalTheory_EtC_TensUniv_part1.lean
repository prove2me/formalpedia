-- Prove2me | solution 1 for GlobalTheory.EtC.TensUniv.part1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:11:11.981131+00:00
-- url     : https://prove2.me/submissions/69a75aa9-812c-4743-aafe-9a0798a9ff5d

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_5c.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPropertyCalculusRules
import Definitions.hex_f9.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafSectionsExtAndGlue
import Definitions.hex_dd.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SheafComplexPairingTensorUniversalPropertyStatement
import Definitions.hex_96.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTensorUniversalProperty
import Theorems.hex_cd.hex_8a.Thm_GlobalTheory_EtC_TensUniv_tens_ind
import Theorems.hex_e7.hex_c3.Thm_GlobalTheory_EtC_TensUniv_lift_tof
import Theorems.hex_8a.hex_fc.Thm_P2M_GlobalTheory_EtC_TensUniv_map_comp__c51c64b969a9
import Theorems.hex_43.hex_6f.Thm_GlobalTheory_EtC_TensUniv_res_map
import Theorems.hex_0c.hex_05.Thm_GlobalTheory_EtC_TensUniv_shv_ext
import Theorems.hex_67.hex_2f.Thm_GlobalTheory_EtC_TensUniv_eq_of_lift
import Theorems.hex_df.hex_d3.Thm_GlobalTheory_EtC_TensUniv_exists_hom
import Theorems.hex_e9.hex_0f.Thm_P2M_GlobalTheory_EtC_TensUniv_map_add__8e42af80567e
import Theorems.hex_46.hex_b9.Thm_GlobalTheory_EtC_TensUniv_map_usmul
import Theorems.hex_11.hex_36.Thm_GlobalTheory_EtC_TensUniv_lin_nat
import Theorems.hex_85.hex_cd.Thm_GlobalTheory_EtC_TensUniv_compat_of
import Theorems.hex_2a.hex_03.Thm_GlobalTheory_EtC_TensUniv_map_d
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
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open scoped DirectSum TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.TensUniv
variable {R : Type} [CommRing R]
namespace GlobalTheory.EtC.TensUniv
theorem _root_.solution {I J K : Cx R} (τ : Pair I J K) (hτ : τ.IsTensor) {I' J' K' : Cx R} (ν : Pair I' J' K')
    (f : I ⟶ I') (g : J ⟶ J') : ∃! u : K ⟶ K', τ.Compat ν f g u := by
  have hex : ∀ w, ∃ m : K.X w ⟶ K'.X w, ∀ U x, Sec.map m (τ.lift U w x) = (ν.lift U w ∘ₗ tmap f g U w) x :=
    fun w => exists_hom hτ w (K'.X w) (fun U => ν.lift U w ∘ₗ tmap f g U w) (lin_nat ν f g w)
  choose m hm using hex
  have hc : ∀ w U s t (h : s + t = w) a b,
      Sec.map (m w) (τ.mul U s t w h a b) = ν.mul U s t w h (Sec.map (f.f s) a) (Sec.map (g.f t) b) :=
    fun w U s t h a b => compat_of τ ν f g (m w) (hm w) U s t h a b
  let u : K ⟶ K' :=
    { f := m
      comm' := by
        rintro i j (rfl : i + 1 = j)
        apply shv_ext
        intro U y
        rw [map_comp', map_comp']
        refine eq_of_lift hτ (fun U y => Sec.map (K'.d i (i + 1)) (Sec.map (m i) y))
          (fun U y => Sec.map (m (i + 1)) (Sec.map (K.d i (i + 1)) y)) ?_ ?_ ?_ U y
        · intro V U k y
          rw [res_map, res_map]
        · intro V U k y
          rw [res_map, res_map]
        · intro V x
          induction x using tens_ind with
          | h0 => simp
          | hadd x y hx hy => simp only [map_add]; exact congrArg₂ (· + ·) hx hy
          | ht p a b =>
            simp only [lift_tof]
            rw [hc, ν.leibniz, τ.leibniz, map_add', map_usmul, hc, hc, map_d f, map_d g] }
  refine ⟨u, fun U s t w h a b => hc w U s t h a b, fun u' hu' => ?_⟩
  apply HomologicalComplex.hom_ext
  intro w
  apply shv_ext
  intro U y
  refine eq_of_lift hτ (fun U y => Sec.map (u'.f w) y) (fun U y => Sec.map (m w) y)
    (fun V U k y => res_map _ k y) (fun V U k y => res_map _ k y) ?_ U y
  intro V x
  induction x using tens_ind with
  | h0 => simp
  | hadd x y hx hy => simp only [map_add]; exact congrArg₂ (· + ·) hx hy
  | ht p a b =>
    simp only [lift_tof]
    rw [hu', hc]
end GlobalTheory.EtC.TensUniv
