-- Prove2me | solution 1 for LangtonsAnt.loopLV_sound
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:36:47.050277+00:00
-- url     : https://prove2.me/submissions/84c2c0cd-405d-4cb5-879f-3eaaece701a5

import Definitions.hex_34.hex_0b.Def_LangtonsAnt_ListsMany
import Theorems.hex_b5.hex_3b.Thm_LangtonsAnt_Reached_block
import Theorems.hex_97.hex_38.Thm_LangtonsAnt_applyEvsV_sound
import Theorems.hex_68.hex_c6.Thm_LangtonsAnt_clearChkS_sound
import Theorems.hex_cf.hex_6a.Thm_LangtonsAnt_finishL_sound
import Theorems.hex_77.hex_eb.Thm_LangtonsAnt_ins_append
import Theorems.hex_00.hex_b6.Thm_LangtonsAnt_mem_posList
import Theorems.hex_b1.hex_25.Thm_LangtonsAnt_mkBlock_ok
import Theorems.hex_35.hex_93.Thm_LangtonsAnt_moveBy_eq
import Theorems.hex_fc.hex_dd.Thm_LangtonsAnt_mvs_layers

open LangtonsAnt in
theorem solution (w : Drift) (final : Nat) (ν : Nat → Nat) {σ : State} {As₀ : List Layer}
    {V : Cell → Prop} :
    ∀ (fuel B : Nat) (c : CSt) (cs : List Spec) (evs : List (Nat × EvQ)) (L : List Entry)
      (ids : List (Nat × Nat)) (k K : Nat),
      loopLV w final fuel B c cs evs = some (L, ids) → (∀ z, Listed ν L z → V z) →
      Reached σ As₀ V k c.abs (layers ν cs) K → GoalLV w ν σ As₀ V B final k K ids
| 0, _, _, _, _, _, _, _, _, h, _, _ => by simp [loopLV] at h
  | fuel + 1, B, c, cs, evs, L, ids, k, K, h, hV, hg => by
    have hb := mkBlock_ok c
    unfold loopLV at h
    cases hm : applyEvsV c (mkBlock c) B (eventsAt B evs).1 cs with
    | none => simp [hm] at h
    | some x =>
      obtain ⟨cs', L₁, ids₁⟩ := x
      simp only [hm] at h
      by_cases hB : B = final
      · rw [if_pos hB] at h
        by_cases hf : finishL w (mkBlock c) cs' = true
        · rw [if_pos hf, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨hL, hids⟩ := h
          rw [← hL] at hV
          rw [← hids]
          have g := applyEvsV_sound hb ν _ cs cs' L₁ ids₁ K hm (fun z hz => hV z hz.append_left) hg
          obtain ⟨r, hcert, hside⟩ := finishL_sound hb ν hf
          refine ⟨0, c.abs, cs', r, by omega, ?_, hcert, hside, fun i m hi => ?_⟩
          · rw [Nat.mul_zero, Nat.add_zero]
            exact g
          · rw [mvs_layers ν g.stacked, moveBy_eq]
            apply hV
            refine Listed.append_right ⟨⟨(run i c.abs).pos, movedOf cs' (run i c.abs).pos, w.plain, .all, [], B⟩,
              ?_, m, trivial, ?_⟩
            · exact List.mem_map.mpr ⟨(run i c.abs).pos, by rw [hb.ps]; exact mem_posList P c.abs i hi, rfl⟩
            · show _ = shiftBy ν (movedOf cs' (run i c.abs).pos) (run i c.abs).pos + Cell.nsmul m w.plain.vec
              rw [Drift.plain_vec]
        · rw [if_neg hf] at h
          simp at h
      · rw [if_neg hB] at h
        by_cases hcl : cs'.all (fun a => clearChkS a.d (mkBlock c).ps (mkBlock c).c'.pos a.s) = true
        · rw [if_pos hcl] at h
          cases hr : loopLV w final fuel (B + 1) (mkBlock c).c' cs' (eventsAt B evs).2 with
          | none => simp [hr] at h
          | some y =>
            obtain ⟨L', ids'⟩ := y
            simp only [hr, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨hL, hids⟩ := h
            rw [← hL] at hV
            rw [← hids]
            have g := applyEvsV_sound hb ν _ cs cs' L₁ ids₁ K hm (fun z hz => hV z hz.append_left) hg
            have hc : All (fun A => Clear A.L A.s P c.abs) (layers ν cs') :=
              all_layers ν (fun _ ha => clearChkS_sound hb.toQ ha) hcl
            have hsteps : ∀ i, i < P → V (mvs (layers ν cs') (run i c.abs).pos) := by
              intro i hi
              rw [mvs_layers ν g.stacked, moveBy_eq]
              apply hV
              refine Listed.append_right (Listed.append_left
                ⟨⟨(run i c.abs).pos, movedOf cs' (run i c.abs).pos, .mm, .point, [], B⟩, ?_, 0, rfl, ?_⟩)
              · exact List.mem_map.mpr ⟨(run i c.abs).pos, by rw [hb.ps]; exact mem_posList P c.abs i hi, rfl⟩
              · exact (Cell.add_nsmul_zero _ _).symm
            have g' : Reached σ As₀ V (k + P) (mkBlock c).c'.abs (layers ν cs') (K + ins ν ids₁) := by
              rw [hb.stop]
              exact g.block hc hsteps
            obtain ⟨n, τ, cs'', r, hn, g₂, hcert, hside, hwy⟩ :=
              solution w final ν fuel (B + 1) _ cs' _ L' ids' (k + P) (K + ins ν ids₁) hr
                (fun z hz => hV z hz.append_right.append_right) g'
            refine ⟨n + 1, τ, cs'', r, by omega, ?_, hcert, hside, hwy⟩
            have e1 : k + P * (n + 1) = k + P + P * n := by rw [Nat.mul_succ]; omega
            have e2 : K + ins ν (ids₁ ++ ids') = K + ins ν ids₁ + ins ν ids' := by rw [ins_append]; omega
            rw [e1, e2]
            exact g₂
        · rw [if_neg hcl] at h
          simp at h
