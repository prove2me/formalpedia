-- Prove2me | solution 1 for GlobalTheory.EtC.InjFlat.div_of_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:29:57.523215+00:00
-- url     : https://prove2.me/submissions/2e2a1db6-d0e3-46c0-a3ef-99f0dc3ffe47

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_29.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMulEqZeroOfSmulEqZero
import Definitions.hex_df.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatSectionsOfInjectiveZmodEtaleSheaf
import Theorems.hex_16.hex_92.Thm_GlobalTheory_EtC_InjFlat_zmod_mul_eq_zero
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
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.InjFlat
namespace GlobalTheory.EtC.InjFlat
theorem _root_.solution (q : ℕ) [NeZero q] (N : ModuleCat.{1} (ULift.{1} (ZMod q))) [Injective N] :
    ∀ d e : ℕ, d * e = q → ∀ x : N, d • x = 0 → ∃ y : N, x = e • y := by
  intro d e hde x hx
  let R := ULift.{1} (ZMod q)
  let I : Submodule R R := Submodule.span R {(d : R)}
  have hI : I ≤ LinearMap.ker (LinearMap.lsmul R R (e : R)) := by
    rw [Submodule.span_le, Set.singleton_subset_iff]
    change (e : R) • (d : R) = 0
    rw [smul_eq_mul, ← Nat.cast_mul, mul_comm, hde]
    ext; simp
  have hJ : I ≤ LinearMap.ker (LinearMap.toSpanSingleton R N x) := by
    rw [Submodule.span_le, Set.singleton_subset_iff]
    change (d : R) • x = 0
    rw [Nat.cast_smul_eq_nsmul, hx]
  let i : (R ⧸ I) →ₗ[R] R := I.liftQ _ hI
  let f : (R ⧸ I) →ₗ[R] N := I.liftQ _ hJ
  have hmono : Mono (ModuleCat.ofHom i) := by
    rw [ModuleCat.mono_iff_injective]
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro r hr
    obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective I r
    rw [LinearMap.mem_ker] at hr
    change (e : R) • r = 0 at hr
    rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero]
    obtain ⟨c, hc⟩ := zmod_mul_eq_zero q d e hde r.down (by
      have := congrArg ULift.down hr
      rw [smul_eq_mul, ULift.mul_down, ULift.down_natCast] at this
      exact this)
    rw [Submodule.mem_span_singleton]
    refine ⟨ULift.up c, ?_⟩
    apply ULift.down_injective
    rw [hc]
    change (ULift.up c * (d : R)).down = _
    rw [ULift.mul_down, ULift.down_natCast]
  let g := Injective.factorThru (ModuleCat.ofHom f) (ModuleCat.ofHom i)
  have hg := Injective.comp_factorThru (ModuleCat.ofHom f) (ModuleCat.ofHom i)
  refine ⟨g.hom 1, ?_⟩
  have h2 := congrArg (fun φ => φ.hom (Submodule.Quotient.mk (p := I) (1 : R))) hg
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom] at h2
  have hi1 : i (Submodule.Quotient.mk 1) = (e : R) := by
    simp only [i]
    erw [Submodule.liftQ_apply]
    simp
  have hf1 : f (Submodule.Quotient.mk 1) = x := by
    simp only [f]
    erw [Submodule.liftQ_apply]
    simp
  rw [hi1, hf1] at h2
  rw [← h2, ← Nat.cast_smul_eq_nsmul R, ← map_smul, smul_eq_mul, mul_one]
end GlobalTheory.EtC.InjFlat
