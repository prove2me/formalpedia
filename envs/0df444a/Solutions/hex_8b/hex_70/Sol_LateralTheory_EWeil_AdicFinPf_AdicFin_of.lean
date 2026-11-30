-- Prove2me | solution 1 for LateralTheory.EWeil.AdicFinPf.AdicFin_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:49:39.019882+00:00
-- url     : https://prove2.me/submissions/dfc35e1b-f522-43cf-b052-fc32a2d89d7f

import Definitions.hex_6e.hex_02.Def_Development_EtaleCohomology_KummerTheory_AdicLimPf
import Definitions.hex_b2.hex_fe.Def_Development_EtaleCohomology_WeilConjectures_AdicFinPf
import Theorems.hex_32.hex_ce.Thm_LateralTheory_EWeil_AdicFinPf_lev_smul
import Theorems.hex_86.hex_46.Thm_LateralTheory_EWeil_AdicFinPf_lev_red
import Theorems.hex_44.hex_36.Thm_LateralTheory_EWeil_AdicFinPf_red_smul
import Theorems.hex_0c.hex_94.Thm_LateralTheory_EWeil_AdicFinPf_gen_mod
import Theorems.hex_20.hex_22.Thm_LateralTheory_EWeil_AdicFinPf_lev_pow_smul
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
open CategoryTheory GlobalTheory.EtC
open LateralTheory LateralTheory.EWeil LateralTheory.EWeil.AdicFinPf
variable (l : ℕ) [Fact l.Prime] (E : Spc) (n i : ℤ)
namespace LateralTheory.EWeil.AdicFinPf
theorem _root_.solution : LateralTheory.KummerTheory.AdicFin := by
  intro l _ E n i hfin hker
  classical

  let S : Set (Ht (l ^ 1) E n i) := Set.range fun x : Hl l E n i => LateralTheory.KummerTheory.lev l x 1
  haveI : Finite (Ht (l ^ 1) E n i) := hfin 1
  haveI : Fintype S := Fintype.ofFinite S
  let g : S → Hl l E n i := fun s => s.2.choose
  have hgs : ∀ s : S, LateralTheory.KummerTheory.lev l (g s) 1 = s.1 := fun s => s.2.choose_spec
  have hg : ∀ x : Hl l E n i, ∃ t y, x = g t + ((l : ℤ_[l]) ^ 1) • y := by
    intro x
    refine ⟨⟨_, x, rfl⟩, ?_⟩
    obtain ⟨y, hy⟩ := hker 1 (x - g ⟨_, x, rfl⟩) (by
      change levHom l E n i 1 (x - _) = 0
      rw [map_sub]; exact sub_eq_zero.mpr (hgs ⟨_, x, rfl⟩).symm)
    exact ⟨y, by rw [← hy]; abel⟩
  rw [Module.finite_def, Submodule.fg_def]
  refine ⟨Set.range g, Set.finite_range g, eq_top_iff.mpr fun x _ => ?_⟩

  let T : ℕ → Type 1 := fun k => {a : S → ZMod (l ^ k) //
    LateralTheory.KummerTheory.lev l x k = ∑ t, a t • LateralTheory.KummerTheory.lev l (g t) k}
  have hT : ∀ k (a : T (k + 1)), LateralTheory.KummerTheory.lev l x k =
      ∑ t, ZMod.castHom (pow_dvd_pow l (Nat.le_succ k)) (ZMod (l ^ k)) (a.1 t) • LateralTheory.KummerTheory.lev l (g t) k := by
    intro k a
    refine (lev_red l E n i k x).symm.trans ((congrArg _ a.2).trans ?_)
    rw [map_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [red_smul _ _ _ (pow_dvd_pow l (Nat.le_succ k)), lev_red]
  let f : ∀ k, T (k + 1) ⟶ T k := fun k => TypeCat.ofHom fun a =>
    (⟨fun t => ZMod.castHom (pow_dvd_pow l (Nat.le_succ k)) (ZMod (l ^ k)) (a.1 t), hT k a⟩ : T k)
  let F : ℕᵒᵖ ⥤ Type 1 := Functor.ofOpSequence f
  haveI : ∀ j : ℕᵒᵖ, Finite (F.obj j) := fun j => by
    change Finite (T j.unop); exact Subtype.finite
  haveI : ∀ j : ℕᵒᵖ, Nonempty (F.obj j) := fun j => by
    change Nonempty (T j.unop)
    obtain ⟨m, hm, y, rfl⟩ := gen_mod l E n i g hg j.unop x
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ_[l]).mp hm
    refine ⟨⟨fun t => PadicInt.toZModPow j.unop (c t), ?_⟩⟩
    change levHom l E n i _ (_ + _) = _
    rw [map_add, map_sum, show levHom l E n i j.unop (((l : ℤ_[l]) ^ j.unop) • y) = 0 from lev_pow_smul l E n i _ y, add_zero]
    rfl
  obtain ⟨sec, hsec⟩ := nonempty_sections_of_finite_inverse_system F
  let A : ∀ k, T k := fun k => sec (Opposite.op k)
  have hA : ∀ k t, ZMod.castHom (pow_dvd_pow l (Nat.le_succ k)) (ZMod (l ^ k)) ((A (k + 1)).1 t) = (A k).1 t := by
    intro k t
    have := hsec (homOfLE (Nat.le_add_right k 1)).op
    rw [Functor.ofOpSequence_map_homOfLE_succ] at this
    refine Eq.trans ?_ (congrArg (fun b : T k => b.1 t) this)
    rfl
  have hdiv : ∀ t j, (l : ℤ) ^ j ∣ (((A (j + 1)).1 t).val : ℤ) - (((A j).1 t).val : ℤ) := by
    intro t j
    have h := hA j t
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, ← ZMod.natCast_zmod_val ((A j).1 t)] at h
    have h2 : ((((A j).1 t).val : ℤ) : ZMod (l ^ j)) = ((((A (j + 1)).1 t).val : ℤ) : ZMod (l ^ j)) := by
      simp only [Int.cast_natCast]; exact h.symm
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h2
    exact_mod_cast h2
  let α : S → ℤ_[l] := fun t => PadicInt.ofIntSeq _
    (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub (fun j => (((A j).1 t).val : ℤ)) l (hdiv t))
  have hα : ∀ k t, PadicInt.toZModPow k (α t) = (A k).1 t := by
    intro k t
    rw [PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub _ _ (hdiv t), Int.cast_natCast, ZMod.natCast_zmod_val]
  refine (Submodule.mem_span_range_iff_exists_fun ℤ_[l]).mpr ⟨α, Subtype.ext (funext fun k => ?_)⟩
  change levHom l E n i k (∑ t, α t • g t) = LateralTheory.KummerTheory.lev l x k
  rw [map_sum, (A k).2]
  refine Finset.sum_congr rfl fun t _ => ?_
  change LateralTheory.KummerTheory.lev l (α t • g t) k = _
  rw [lev_smul, hα]
end LateralTheory.EWeil.AdicFinPf
