-- Prove2me | solution 1 for GlobalTheory.EtC.TensUniv.part2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:53:28.910623+00:00
-- url     : https://prove2.me/submissions/2424798c-8fad-4fa5-a03d-a26c32c6025a

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_5c.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPropertyCalculusRules
import Definitions.hex_f9.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafSectionsExtAndGlue
import Definitions.hex_dd.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SheafComplexPairingTensorUniversalPropertyStatement
import Definitions.hex_96.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTensorUniversalProperty
import Theorems.hex_cd.hex_8a.Thm_GlobalTheory_EtC_TensUniv_tens_ind
import Theorems.hex_0c.hex_05.Thm_GlobalTheory_EtC_TensUniv_shv_ext
import Theorems.hex_00.hex_fb.Thm_GlobalTheory_EtC_TensUniv_sec_zero_of_isZero
import Theorems.hex_49.hex_c6.Thm_GlobalTheory_EtC_loc_mono
import Theorems.hex_f3.hex_a2.Thm_GlobalTheory_EtC_sec_ext_glue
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
theorem _root_.solution {I J K : Cx R} (τ : Pair I J K) (hτ : τ.IsTensor) (hI : I.IsStrictlyGE 0) (hJ : J.IsStrictlyGE 0) :
    K.IsStrictlyGE 0 := by
  rw [CochainComplex.isStrictlyGE_iff] at hI hJ ⊢
  intro w hw
  have hz : ∀ (V : Scheme.{0}) (x : Tens I J V w), x = 0 := by
    intro V x
    induction x using tens_ind with
    | h0 => rfl
    | hadd x y hx hy => rw [hx, hy, add_zero]
    | ht p a b =>
      rcases lt_or_ge p.1.1 0 with h1 | h1
      · rw [sec_zero_of_isZero (hI _ h1) a]
        simp [tof]
      · have h2 : p.1.2 < 0 := by have := p.2; omega
        rw [sec_zero_of_isZero (hJ _ h2) b]
        simp [tof]
  have hsec : ∀ U (y : Sec (K.X w) U), y = 0 := by
    intro U y
    refine (sec_ext_glue R _ U).1 _ _ (loc_mono U _ _ (hτ.1 U w y) ?_)
    rintro V g ⟨x, hx⟩
    rw [← hx, hz V x, map_zero]
    simp
  rw [IsZero.iff_id_eq_zero]
  apply shv_ext
  intro U a
  rw [hsec U a]
  simp
end GlobalTheory.EtC.TensUniv
