-- Prove2me | solution 1 for GlobalTheory.EtC.GalSec.Tens.lcRing_universal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T11:16:31.611215+00:00
-- url     : https://prove2.me/submissions/22f3dc67-ed36-4409-907c-e8f88190d890

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_67.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyConstantApply
import Definitions.hex_f4.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdSubConjEqZero
import Definitions.hex_ee.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisLocallyConstantTupleRingTensorPowerUnivers
import Theorems.hex_4d.hex_9f.Thm_GlobalTheory_EtC_GalSec_Tens_lem_ref
import Theorems.hex_02.hex_5a.Thm_GlobalTheory_EtC_GalSec_Tens_lem_mono
import Theorems.hex_bd.hex_b5.Thm_GlobalTheory_EtC_GalSec_Tens_lem_dep
import Theorems.hex_f4.hex_da.Thm_GlobalTheory_EtC_GalSec_Tens_lem_hom
import Theorems.hex_ab.hex_34.Thm_GlobalTheory_EtC_GalSec_Tens_lem_indep
import Theorems.hex_9e.hex_f7.Thm_GlobalTheory_EtC_GalSec_Tens_lem_legs
import Theorems.hex_be.hex_6a.Thm_GlobalTheory_EtC_GalSec_Tens_lem_uniq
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
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open GlobalTheory.EtC.GalSec
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.GalSec GlobalTheory.EtC.GalSec.Tens
namespace GlobalTheory.EtC.GalSec.Tens
theorem _root_.solution : ∀ (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω] (k : ℕ) (B : Type) [CommRing B] (g : Fin (k + 1) → (Ω →+* B)) (c : K →+* B), (∀ i, (g i).comp (algebraMap K Ω) = c) → ∃! u : GlobalTheory.EtC.GalSec.LCRing K Ω k →+* B, u.comp (GlobalTheory.EtC.GalSec.baseHom K Ω k) = c ∧ ∀ i, u.comp (GlobalTheory.EtC.GalSec.legHom K Ω k i) = g i := by
  intro K Ω _ _ _ _ k B _ g c hg
  classical
  set g₀ := g 0 with hg₀
  set gs : Fin k → (Ω →+* B) := fun i => g i.succ with hgsd
  have hgs : ∀ i, (gs i).comp (algebraMap K Ω) = g₀.comp (algebraMap K Ω) :=
    fun i => (hg i.succ).trans (hg 0).symm
  choose θf hθf using fun φ : LCRing K Ω k => lem_dep K Ω k φ
  have hwd : ∀ (φ : LCRing K Ω k) (θ : Ω), DependsOn K Ω k θ φ →
      lev g₀ gs θ φ = lev g₀ gs (θf φ) φ := by
    intro φ θ hθ
    obtain ⟨η, h1, h2⟩ := lem_ref K Ω θ (θf φ)
    rw [lem_indep K Ω B k g₀ gs hgs θ η φ h1 hθ, lem_indep K Ω B k g₀ gs hgs (θf φ) η φ h2 (hθf φ)]
  have hcommon : ∀ φ ψ : LCRing K Ω k, ∃ η, DependsOn K Ω k η φ ∧ DependsOn K Ω k η ψ := by
    intro φ ψ
    obtain ⟨η, h1, h2⟩ := lem_ref K Ω (θf φ) (θf ψ)
    exact ⟨η, lem_mono K Ω k _ η φ h1 (hθf φ), lem_mono K Ω k _ η ψ h2 (hθf ψ)⟩
  have hdmul : ∀ η (φ ψ : LCRing K Ω k), DependsOn K Ω k η φ → DependsOn K Ω k η ψ →
      DependsOn K Ω k η (φ * ψ) := by
    intro η φ ψ h1 h2 x x' h
    simp only [LocallyConstant.coe_mul, Pi.mul_apply, h1 x x' h, h2 x x' h]
  have hdadd : ∀ η (φ ψ : LCRing K Ω k), DependsOn K Ω k η φ → DependsOn K Ω k η ψ →
      DependsOn K Ω k η (φ + ψ) := by
    intro η φ ψ h1 h2 x x' h
    simp only [LocallyConstant.coe_add, Pi.add_apply, h1 x x' h, h2 x x' h]
  obtain ⟨u, hu⟩ : ∃ u : LCRing K Ω k →+* B, ∀ φ, u φ = lev g₀ gs (θf φ) φ := by
    refine ⟨{ toFun := fun φ => lev g₀ gs (θf φ) φ, map_one' := ?_, map_mul' := ?_, map_zero' := ?_, map_add' := ?_ }, fun _ => rfl⟩
    · obtain ⟨v, hv⟩ := lem_hom K Ω B k g₀ gs hgs (θf 1)
      show lev g₀ gs (θf 1) 1 = 1
      rw [← hv, map_one]
    · intro φ ψ
      obtain ⟨η, h1, h2⟩ := hcommon φ ψ
      obtain ⟨v, hv⟩ := lem_hom K Ω B k g₀ gs hgs η
      show lev g₀ gs (θf (φ * ψ)) (φ * ψ) = lev g₀ gs (θf φ) φ * lev g₀ gs (θf ψ) ψ
      rw [← hwd _ η (hdmul η φ ψ h1 h2), ← hwd φ η h1, ← hwd ψ η h2, ← hv, ← hv, ← hv, map_mul]
    · obtain ⟨v, hv⟩ := lem_hom K Ω B k g₀ gs hgs (θf 0)
      show lev g₀ gs (θf 0) 0 = 0
      rw [← hv, map_zero]
    · intro φ ψ
      obtain ⟨η, h1, h2⟩ := hcommon φ ψ
      obtain ⟨v, hv⟩ := lem_hom K Ω B k g₀ gs hgs η
      show lev g₀ gs (θf (φ + ψ)) (φ + ψ) = lev g₀ gs (θf φ) φ + lev g₀ gs (θf ψ) ψ
      rw [← hwd _ η (hdadd η φ ψ h1 h2), ← hwd φ η h1, ← hwd ψ η h2, ← hv, ← hv, ← hv, map_add]
  have hlegs : ∀ i, u.comp (legHom K Ω k i) = g i := by
    intro i
    cases i using Fin.cases with
    | zero =>
      ext x
      rw [RingHom.comp_apply, hu, (lem_legs K Ω B k g₀ gs hgs).1]
    | succ j =>
      ext x
      have hdep : DependsOn K Ω k x (legHom K Ω k j.succ x) := by
        intro y y' h
        simp only [legHom, Fin.cases_succ, coord_apply]
        exact h j
      rw [RingHom.comp_apply, hu, ← hwd _ x hdep, (lem_legs K Ω B k g₀ gs hgs).2 j x]
  have hbase : u.comp (baseHom K Ω k) = c := by
    ext a
    have e : baseHom K Ω k a = legHom K Ω k 0 (algebraMap K Ω a) := rfl
    rw [RingHom.comp_apply, e, ← RingHom.comp_apply, hlegs 0]
    exact RingHom.congr_fun (hg 0) a
  exact ⟨u, ⟨hbase, hlegs⟩, fun u' hu' => lem_uniq K Ω k B u' u (fun φ => lem_dep K Ω k φ)
    fun i => (hu'.2 i).trans (hlegs i).symm⟩
end GlobalTheory.EtC.GalSec.Tens
