-- Prove2me | solution 1 for GlobalTheory.UnitaryTrick.exists_embedding
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:57:54.905742+00:00
-- url     : https://prove2.me/submissions/ccfafe5b-bf71-478f-bad7-ccc1cb261436

import Mathlib
import Definitions.hex_0d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrActApply
import Definitions.hex_ab.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HighestWeightModuleUnitaryForm
import Theorems.hex_d8.hex_62.Thm_GlobalTheory_BlockReps_gen_irred
import Theorems.hex_20.hex_ff.Thm_GlobalTheory_BlockReps_gen_le
import Theorems.hex_7b.hex_6b.Thm_GlobalTheory_BlockReps_mem_gen
import Theorems.hex_92.hex_e4.Thm_GlobalTheory_BlockReps_shift
import Theorems.hex_c0.hex_23.Thm_GlobalTheory_BlockReps_stable_gen
import Theorems.hex_fb.hex_e9.Thm_GlobalTheory_BlockReps_stable_inf
import Theorems.hex_5e.hex_82.Thm_GlobalTheory_TensorHW_kc_ind
import Theorems.hex_a4.hex_6b.Thm_GlobalTheory_TensorHW_mem_hw

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.SteepMult GlobalTheory.TensorHW GlobalTheory.BlockReps
open Matrix
open scoped Kronecker
open GlobalTheory GlobalTheory.UnitaryTrick
variable {R S : ℕ}
theorem solution {W U : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    {a₁ : Mat R S →ₗ[ℂ] Module.End ℂ W} {a₂ : Mat R S →ₗ[ℂ] Module.End ℂ U} (h₁ : IsKLieAct a₁) (h₂ : IsKLieAct a₂)
    {Λ : Ix R S → ℚ} {v : W} {u : U} (hv : IsHW a₁ Λ v) (hu : IsHW a₂ Λ u) (hg : gen a₁ v = ⊤) :
    ∃ φ : W →ₗ[ℂ] U, Function.Injective φ ∧ ∀ Z, IsKC Z → ∀ x, φ (a₁ Z x) = a₂ Z (φ x) := by
  let a : Mat R S →ₗ[ℂ] Module.End ℂ (W × U) :=
    { toFun := fun Z => (a₁ Z).prodMap (a₂ Z)
      map_add' := fun Z Z' => by ext <;> simp
      map_smul' := fun c Z => by ext <;> simp }
  have ha : ∀ Z x, a Z x = (a₁ Z x.1, a₂ Z x.2) := fun _ _ => rfl
  have hL : IsKLieAct a := by
    intro Y Z hY hZ
    refine LinearMap.ext fun x => ?_
    simp only [ha, h₁ Y Z hY hZ, h₂ Y Z hY hZ, LinearMap.sub_apply, Module.End.mul_apply, Prod.mk_sub_mk]
  have hw : IsHW a Λ (v, u) := by
    refine ⟨fun h => hv.1 (congrArg Prod.fst h), mem_hw.2 ⟨fun c => ?_, fun c d hcd => ?_⟩⟩
    · rw [ha, (mem_hw.1 hv.2).1, (mem_hw.1 hu.2).1]; rfl
    · rw [ha, (mem_hw.1 hv.2).2 c d hcd, (mem_hw.1 hu.2).2 c d hcd]; rfl
  have hst : KStable a (⨆ μ, wtSub a μ) := by
    intro Z hZ
    refine (iSup_le fun μ x hx => ?_ : (⨆ μ, wtSub a μ) ≤ (⨆ μ, wtSub a μ).comap (a Z))
    exact kc_ind a _ x (fun c d hcd => Submodule.mem_iSup_of_mem _ (shift hL hcd hx)) hZ
  set G := gen a (v, u) with hG
  have hGs : KStable a G := stable_gen _
  have hirr := gen_irred hL hGs (fun x hx => gen_le (Submodule.mem_iSup_of_mem Λ hw.2.1) hst hx) (mem_gen _) hw
  have k1 : ∀ x ∈ G, x.1 = 0 → x = 0 := by
    intro x hx h0
    rcases hirr (G ⊓ LinearMap.ker (LinearMap.fst ℂ W U)) (stable_inf hGs fun Z _ y hy => by
      simp only [LinearMap.mem_ker, LinearMap.fst_apply, ha] at hy ⊢
      rw [hy, map_zero]) inf_le_left with h | h
    · exact (Submodule.eq_bot_iff _).1 h x ⟨hx, h0⟩
    · exact absurd h.2 hv.1
  have k2 : ∀ x ∈ G, x.2 = 0 → x = 0 := by
    intro x hx h0
    rcases hirr (G ⊓ LinearMap.ker (LinearMap.snd ℂ W U)) (stable_inf hGs fun Z _ y hy => by
      simp only [LinearMap.mem_ker, LinearMap.snd_apply, ha] at hy ⊢
      rw [hy, map_zero]) inf_le_left with h | h
    · exact (Submodule.eq_bot_iff _).1 h x ⟨hx, h0⟩
    · exact absurd h.2 hu.1
  have k3 : gen a₁ v ≤ G.map (LinearMap.fst ℂ W U) := by
    refine gen_le ⟨(v, u), mem_gen _, rfl⟩ ?_
    rintro Z hZ _ ⟨y, hy, rfl⟩
    exact ⟨a Z y, hGs Z hZ y hy, rfl⟩
  have hb : Function.Bijective ((LinearMap.fst ℂ W U).domRestrict G) := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => Subtype.ext (k1 x x.2 hx), fun w => ?_⟩
    obtain ⟨y, hy, rfl⟩ := k3 (hg ▸ Submodule.mem_top : w ∈ gen a₁ v)
    exact ⟨⟨y, hy⟩, rfl⟩
  let e := LinearEquiv.ofBijective _ hb
  have he : ∀ y : G, e.symm y.1.1 = y := fun y => e.symm_apply_apply y
  refine ⟨(LinearMap.snd ℂ W U).domRestrict G ∘ₗ e.symm.toLinearMap, (injective_iff_map_eq_zero _).2 fun x hx => ?_,
    fun Z hZ x => ?_⟩
  · exact e.symm.map_eq_zero_iff.1 (Subtype.ext (k2 _ (e.symm x).2 hx))
  · obtain ⟨y, rfl⟩ := hb.2 x
    change (e.symm (a₁ Z y.1.1)).1.2 = a₂ Z (e.symm y.1.1).1.2
    rw [he y]
    exact congrArg (fun t : G => t.1.2) (he ⟨a Z y, hGs Z hZ _ y.2⟩)
