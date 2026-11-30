-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.RowTiePKeyRes.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T06:07:09.030485+00:00
-- url     : https://prove2.me/submissions/70cef95a-5c6b-4f6c-8c68-339037259be4

import Definitions.hex_aa.hex_98.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyDef
import Definitions.hex_5d.hex_2a.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyRes2
import Theorems.hex_37.hex_3d.Thm_Formalism_L2_FormalSeriesBounds_RowTiePKeyRes_exists_lift
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_06.hex_48.Thm_Formalism_BaseCaseIdentities_OrdGE_zero
import Theorems.hex_56.hex_e5.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.RowTiePKeyRes
open RowTiePKey
variable {k : Type} [Field k]
namespace Formalism.L2.FormalSeriesBounds.RowTiePKeyRes
theorem _root_.solution (p : ℕ) [hp : Fact p.Prime] [CharP k p] {O : Type} [CommRing O] {d : ℕ} [NeZero d]
    (e : ZMod d → (O →+* k)) (hfr : ∀ a x, e (a + 1) x = e a x ^ p) (χ : O →+* k)
    (hker : ∀ z, (∀ a, e a z = 0) → χ z = 0) : ∃ c, ∀ y, χ y = e c y := by
  classical
  have : ExpChar k p := ExpChar.prime hp.out
  have hpow : ∀ (j : ℕ) x, e (j : ZMod d) x = e 0 x ^ (p ^ j) := by
    intro j x
    induction j with
    | zero => simp
    | succ j ih => rw [Nat.cast_succ, hfr, ih, ← pow_mul, pow_succ]
  have hall : ∀ a x, e a x = e 0 x ^ (p ^ a.val) := fun a x => by
    rw [← hpow, ZMod.natCast_zmod_val]
  have hkill : ∀ x, e 0 x = 0 → ∀ a, e a x = 0 := fun x h a => by
    rw [hall, h, zero_pow (pow_ne_zero _ hp.out.ne_zero)]
  have hq : ∀ x, e 0 x ^ (p ^ d) = e 0 x := fun x => by rw [← hpow, ZMod.natCast_self]
  have hq1 : 1 < p ^ d := Nat.one_lt_pow (NeZero.ne d) hp.out.one_lt

  have hpt : ∀ y, ∃ c, χ y = e c y := by
    intro y
    set Q : k[X] := ∏ c : ZMod d, (X - Polynomial.C (e c y)) with hQ
    have hfix : Q.map (frobenius k p) = Q := by
      rw [hQ, Polynomial.map_prod]
      simp only [Polynomial.map_sub, map_X, map_C, frobenius_def, ← hfr]
      exact Fintype.prod_equiv (Equiv.addRight 1) _ _ fun c => rfl
    have hcoef : ∀ i, Q.coeff i ^ p = Q.coeff i := fun i => by
      have h1 := congrArg (fun P => Polynomial.coeff P i) hfix
      simp only [coeff_map, frobenius_def] at h1
      exact h1
    obtain ⟨μ, hμ⟩ := exists_lift p Q hcoef
    have hev : ∀ g : O →+* k, g (μ.eval₂ (Int.castRingHom O) y) = Q.eval (g y) := fun g => by
      rw [hom_eval₂, RingHom.ext_int (g.comp (Int.castRingHom O)) (Int.castRingHom k), eval₂_eq_eval_map, hμ]
    have hz : χ (μ.eval₂ (Int.castRingHom O) y) = 0 := hker _ fun a => by
      rw [hev, hQ, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ a) (by rw [eval_sub, eval_X, eval_C, sub_self])
    rw [hev, hQ, eval_prod, Finset.prod_eq_zero_iff] at hz
    obtain ⟨c, -, hc⟩ := hz
    rw [eval_sub, eval_X, eval_C, sub_eq_zero] at hc
    exact ⟨c, hc⟩

  have hfin : Finite (Hs (e 0) (p ^ d) hq1 hq) := by
    have hQ0 : (X ^ (p ^ d) - X : k[X]) ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero k hq1
    have hF : Finite ↥(((X ^ (p ^ d) - X : k[X]).roots.toFinset : Set k)) := (Finset.finite_toSet _).to_subtype
    refine Finite.of_injective (β := ↥(((X ^ (p ^ d) - X : k[X]).roots.toFinset : Set k)))
      (fun u => ⟨((u : kˣ) : k), ?_⟩) ?_
    · obtain ⟨y, hy⟩ := u.2
      rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hQ0, IsRoot, eval_sub, eval_pow, eval_X, ← hy, hq, sub_self]
    · intro u v huv
      exact Subtype.ext (Units.ext (congrArg Subtype.val huv))
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Hs (e 0) (p ^ d) hq1 hq)
  obtain ⟨y0, hy0⟩ := g.2
  obtain ⟨c, hc⟩ := hpt y0
  refine ⟨c, fun y => ?_⟩
  by_cases hy : e 0 y = 0
  · rw [hker y (hkill y hy), hkill y hy c]
  · have hmem : Units.mk0 (e 0 y) hy ∈ Hs (e 0) (p ^ d) hq1 hq := ⟨y, by rw [Units.val_mk0]⟩
    have h1 := (mem_powers_iff_mem_zpowers).2 (hg ⟨_, hmem⟩)
    obtain ⟨m, hm⟩ := Submonoid.mem_powers_iff _ _ |>.1 h1
    have h2 : e 0 y0 ^ m = e 0 y := by
      have h3 := congrArg (fun s : Hs (e 0) (p ^ d) hq1 hq => ((s : kˣ) : k)) hm
      simp only [Subgroup.coe_pow, Units.val_pow_eq_pow_val, Units.val_mk0] at h3
      rw [hy0]
      exact h3
    have h4 : e 0 (y - y0 ^ m) = 0 := by rw [map_sub, map_pow, h2, sub_self]
    have h5 := hker _ (hkill _ h4)
    have h6 := hkill _ h4 c
    rw [map_sub, sub_eq_zero] at h5 h6
    rw [h5, h6, map_pow, map_pow, hc]
end Formalism.L2.FormalSeriesBounds.RowTiePKeyRes
