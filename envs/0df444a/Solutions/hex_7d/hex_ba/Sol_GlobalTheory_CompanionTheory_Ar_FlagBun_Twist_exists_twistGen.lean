-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.FlagBun.Twist.exists_twistGen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:06:02.19412+00:00
-- url     : https://prove2.me/submissions/0f234617-5fc8-4567-bb41-40d6ade00a71

import Mathlib
import Definitions.hex_4e.hex_48.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordTieCompEquiv
import Definitions.hex_b2.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsTwistedGenerators
import Theorems.hex_59.hex_86.Thm_GlobalTheory_CompanionTheory_Ar_FlagBun_Twist_chartR_le
import Theorems.hex_32.hex_2c.Thm_GlobalTheory_CompanionTheory_Ar_FlagBun_Twist_frame_cover
import Theorems.hex_95.hex_29.Thm_GlobalTheory_CompanionTheory_Ar_FlagBun_Twist_exists_isSec
import Theorems.hex_e7.hex_b2.Thm_GlobalTheory_CompanionTheory_Ar_FlagBun_Twist_exists_dual
import Theorems.hex_1e.hex_db.Thm_GlobalTheory_CompanionTheory_Ar_FlagBun_Twist_frame_coords
import Theorems.hex_f2.hex_94.Thm_GlobalTheory_CompanionTheory_Ar_FlagBun_Twist_compare
import Theorems.hex_08.hex_01.Thm_GlobalTheory_CompanionTheory_Ar_FlagBun_Twist_twistGen_of_fintype
import Theorems.hex_1a.hex_40.Thm_GlobalTheory_CompanionTheory_Ar_FlagBun_Twist_power_step
import Theorems.hex_a2.hex_21.Thm_GlobalTheory_CompanionTheory_Ar_FlagBun_Twist_twist_eval

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagBun GlobalTheory.CompanionTheory.Ar.FlagBun.Twist
open AlgebraicGeometry CategoryTheory
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X} {κ : Type} {x : κ → Ω}
variable {E : Type} [AddCommGroup E] [Module Ω E]
namespace GlobalTheory.CompanionTheory.Ar.FlagBun.Twist
theorem _root_.solution : ∀ (X : Scheme.{0}) (Ω : Type) [Field Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X) (E : Type)
    [AddCommGroup E] [Module Ω E] (κ : Type) [Finite κ] (x : κ → Ω) (L : Lat ξ E) (r : ℕ) (V : Submodule Ω E),
    CoordTie ℤ ξ x → (∀ q : X, genPt ξ ⤳ q) → L.IsVB r V →
    ∃ (m n : ℕ) (φ : Fin n → Module.Dual Ω E), IsTwistGen ξ x L m φ := by
  intro X Ω _ ξ E _ _ κ _ x L r V hT _ hL
  classical
  let C := {c : κ // x c ≠ 0}
  have hcov := fun c : C => frame_cover hT hL c.2
  choose S hS1 hS2 using hcov
  let I := Σ c : C, {s // s ∈ S c}
  letI : Fintype I := Fintype.ofFinite I
  let ci : I → κ := fun i => i.1.1
  have hci : ∀ i, x (ci i) ≠ 0 := fun i => i.1.2
  let σ : ∀ i : I, chartR x (ci i) := fun i => i.2.1
  have hF := fun i : I => hS2 i.1 i.2.1 i.2.2
  choose b hbl hbf using hF
  choose β hβ using fun i => exists_dual (hbl i)
  have hsec := fun i : I => exists_isSec (hci i) (σ i).2
  choose d0 hd0 using hsec
  let d := Finset.univ.sup d0
  have hdle : ∀ i, d0 i ≤ d := fun i => Finset.le_sup (Finset.mem_univ i)
  have hd : ∀ i, IsSec x d ((σ i : Ω) * x (ci i) ^ d) := fun i => hd0 i d (hdle i)
  have hd1 : ∀ i, IsSec x (d + 1) ((σ i : Ω) * x (ci i) ^ (d + 1)) := fun i => hd0 i _ ((hdle i).trans (Nat.le_succ d))
  have hcmp := fun w : I × I × Fin r × Fin r =>
    compare hT (hci w.1) (hci w.2.1) (σ w.1).2 (σ w.2.1) (hd w.1) (hd1 w.1) (hbf w.1) (hbf w.2.1) (hβ w.1) w.2.2.1 w.2.2.2
  choose N hN using hcmp
  let M := Finset.univ.sup N
  have hM : ∀ w, N w ≤ M := fun w => Finset.le_sup (Finset.mem_univ w)
  let φ : I × Fin r → Module.Dual Ω E := fun t => ((σ t.1 : Ω) * x (ci t.1) ^ (d + 1)) ^ M • β t.1 t.2
  suffices H : ∃ (n : ℕ) (φ' : Fin n → Module.Dual Ω E), IsTwistGen ξ x L ((d + 1) * M) φ' by
    obtain ⟨n, φ', h⟩ := H
    exact ⟨_, n, φ', h⟩
  refine twistGen_of_fintype φ ?_ ?_
  · intro t p c hp e he
    obtain ⟨s', hs'm, hs'u⟩ := hS1 ⟨c, hp.1⟩ p hp
    let j : I := ⟨⟨c, hp.1⟩, ⟨s', hs'm⟩⟩
    obtain ⟨hco, hexp⟩ := frame_coords (hbf j p hp hs'u) (hβ j) he
    rw [twist_eval]
    have e1 : β t.1 t.2 e = ∑ l, β j l e * β t.1 t.2 (b j l) := by
      conv_lhs => rw [hexp]
      simp only [map_sum, map_smul, smul_eq_mul]
    rw [e1, Finset.mul_sum]
    refine sum_mem fun l _ => ?_
    rw [mul_left_comm]
    refine mul_mem (hco l) ?_
    have hA : (σ t.1 : Ω) * x (ci t.1) ^ (d + 1) / x c ^ (d + 1) ∈ regAt ξ p :=
      chartR_le hT hp.1 (hd1 t.1 c hp.1) hp
    exact power_step hA hs'u.1 hs'u.2.2 (hM (t.1, j, t.2, l)) (chartR_le hT hp.1 (hN (t.1, j, t.2, l)) hp)
  · intro p c hp w hw
    obtain ⟨s', hs'm, hs'u⟩ := hS1 ⟨c, hp.1⟩ p hp
    let j : I := ⟨⟨c, hp.1⟩, ⟨s', hs'm⟩⟩
    have hfr := hbf j p hp hs'u
    have hmem : ∀ k, b j k ∈ L p := fun k => by
      rw [hfr.2]
      exact Submodule.subset_span ⟨k, rfl⟩
    refine ⟨fun t => if t.1 = j then w (b j t.2) * (s' : Ω)⁻¹ ^ M else 0, fun t => ?_, fun e he => ?_⟩
    · dsimp only
      split_ifs
      · exact mul_mem (hw _ (hmem _)) (pow_mem hs'u.2.2 _)
      · exact zero_mem _
    · obtain ⟨-, hexp⟩ := frame_coords hfr (hβ j) he
      have e1 : w e = ∑ l, β j l e * w (b j l) := by
        conv_lhs => rw [hexp]
        simp only [map_sum, map_smul, smul_eq_mul]
      rw [e1, Fintype.sum_prod_type, Finset.sum_eq_single j]
      · refine Finset.sum_congr rfl fun l _ => ?_
        have e2 : φ (j, l) e / x c ^ ((d + 1) * M) = (s' : Ω) ^ M * β j l e := by
          show (((s' : Ω) * x c ^ (d + 1)) ^ M • β j l) e / x c ^ ((d + 1) * M) = _
          rw [twist_eval, mul_div_cancel_right₀ _ (pow_ne_zero _ hp.1)]
        rw [e2]
        simp only [if_true]
        have := hs'u.1
        rw [inv_pow]
        field_simp
      · intro i _ hij
        simp [hij]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
end GlobalTheory.CompanionTheory.Ar.FlagBun.Twist
