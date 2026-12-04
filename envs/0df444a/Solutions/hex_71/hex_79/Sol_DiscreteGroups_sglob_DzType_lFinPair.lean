-- Prove2me | solution 1 for DiscreteGroups.sglob.DzType.lFinPair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T23:53:28.547642+00:00
-- url     : https://prove2.me/submissions/2152fa70-5bc6-4965-b512-edf9cbbef8dc

import Mathlib
import Definitions.hex_56.hex_ae.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFpSum
import Definitions.hex_13.hex_6b.Def_Development_DiscreteGroups_GlobalIrreducibility_DzMatchCut
import Definitions.hex_24.hex_c7.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFinPair
import Theorems.hex_1c.hex_ba.Thm_DiscreteGroups_sglob_DzFp_conjT_inv
import Theorems.hex_36.hex_ed.Thm_DiscreteGroups_sglob_DzFp_corner_fixed
import Theorems.hex_1c.hex_87.Thm_DiscreteGroups_sglob_DzFp_exists_eigen
import Theorems.hex_2c.hex_f2.Thm_DiscreteGroups_sglob_DzFp_map_finsum_lower
import Theorems.hex_14.hex_a1.Thm_DiscreteGroups_sglob_DzFp_mem_lowB
import Theorems.hex_f1.hex_9e.Thm_DiscreteGroups_sglob_DzFp_sum_cell
import Theorems.hex_a2.hex_08.Thm_DiscreteGroups_sglob_DzFp_sum_lower_corner
import Theorems.hex_a5.hex_f7.Thm_DiscreteGroups_sglob_DzFp_tilde_corner
import Theorems.hex_d7.hex_d2.Thm_DiscreteGroups_sglob_DzFp_tilde_tilde
import Theorems.hex_5d.hex_ab.Thm_DiscreteGroups_sglob_DzRed_conjT_mem
import Theorems.hex_d4.hex_b4.Thm_DiscreteGroups_sglob_DzRed_corner_inv
import Theorems.hex_4e.hex_d0.Thm_DiscreteGroups_sglob_DzRed_corner_mem
import Theorems.hex_76.hex_5d.Thm_DiscreteGroups_sglob_DzRed_corner_mul
import Theorems.hex_47.hex_7b.Thm_DiscreteGroups_sglob_DzRed_superDiag_conjT
import Theorems.hex_91.hex_8b.Thm_DiscreteGroups_sglob_DzRed_superDiag_corner
import Theorems.hex_dc.hex_7b.Thm_DiscreteGroups_sglob_DzRed_tilde_mul_left
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_4f.hex_15.Thm_GlobalTheory_GLm_Cell_sum_cell
import Theorems.hex_59.hex_4a.Thm_P2M_DiscreteGroups_sglob_DzFp_map_finsum_lower__77b6fa7fc90e


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial GlobalTheory.WeilDeligne GlobalTheory.LocGL GlobalTheory.LocLanglands GlobalTheory.GLq
  GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Whittaker
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType
namespace DiscreteGroups.sglob.DzType
theorem _root_.solution : LFinPair := by
  intro hLFE g _ m ψ₀ hψ τ hτ γ hγ l hl hl0 W hW s hs
  have : NeZero g := ⟨(Fact.out : g.Prime).ne_zero⟩
  classical
  have h1 : ∀ u ∈ unipB (ZMod g) (Fin m), ∀ x, W (u * x) = (((ψ₀ (superDiag u))⁻¹ : Circle) : ℂ) * W x := hW.1
  have h2 : ∀ b ∈ DiscreteGroups.sglob.DzFp.lowB (ZMod g) m, ∀ x, W (x * b) = W x := fun b hb =>
    hW.2.1 b (DiscreteGroups.sglob.DzFp.mem_lowB.1 hb)
  obtain ⟨v, hv0, hv⟩ := DiscreteGroups.sglob.DzFp.exists_eigen hl hl0
  have hR := DiscreteGroups.sglob.DzFp.sum_cell hψ W h1 h2 (fun x => l (τ.ρ (corner x) v)) (fun u hu x => by
    show l (τ.ρ (corner (u * x)) v) = _ * l (τ.ρ (corner x) v)
    rw [DiscreteGroups.sglob.DzRed.corner_mul, map_mul, Module.End.mul_apply, hl _ (DiscreteGroups.sglob.DzRed.corner_mem hu),
      DiscreteGroups.sglob.DzRed.superDiag_corner])
  have hL := DiscreteGroups.sglob.DzFp.sum_cell hψ W h1 h2 (fun h => l (τ.ρ (tilde (corner (tilde h))) v)) (fun u hu x => by
    show l (τ.ρ (tilde (corner (tilde (u * x)))) v) = _ * l (τ.ρ (tilde (corner (tilde x))) v)
    rw [DiscreteGroups.sglob.DzRed.tilde_mul_left u x,
      DiscreteGroups.sglob.DzRed.corner_mul (longElt m (ZMod g) * GlobalTheory.CuspRep.invT m (ZMod g) u * (longElt m (ZMod g))⁻¹)
        (tilde x),
      DiscreteGroups.sglob.DzRed.tilde_mul_left
        (corner (longElt m (ZMod g) * GlobalTheory.CuspRep.invT m (ZMod g) u * (longElt m (ZMod g))⁻¹)) (corner (tilde x)),
      map_mul, Module.End.mul_apply,
      hl _ (DiscreteGroups.sglob.DzRed.conjT_mem (DiscreteGroups.sglob.DzRed.corner_mem (DiscreteGroups.sglob.DzRed.conjT_mem hu))),
      DiscreteGroups.sglob.DzRed.superDiag_conjT, ← DiscreteGroups.sglob.DzRed.corner_inv, DiscreteGroups.sglob.DzRed.superDiag_corner,
      ← DiscreteGroups.sglob.DzFp.conjT_inv, DiscreteGroups.sglob.DzRed.superDiag_conjT, inv_inv])
  have hre : ∑ᶠ x, l (τ.ρ (tilde (corner x)) v) * W (tilde x) =
      ∑ᶠ h, l (τ.ρ (tilde (corner (tilde h))) v) * W h := by
    have := finsum_comp_equiv (Function.Involutive.toPerm _ (DiscreteGroups.sglob.DzFp.tilde_tilde (R := ZMod g) (n := m)))
      (f := fun h => l (τ.ρ (tilde (corner (tilde h))) v) * W h)
    rw [← this]
    refine finsum_congr fun x => ?_
    show _ = l (τ.ρ (tilde (corner (tilde (tilde x)))) v) * W (tilde x)
    rw [DiscreteGroups.sglob.DzFp.tilde_tilde]
  have hs' := hs v
  rw [hre, hL, hR, DiscreteGroups.sglob.DzFp.sum_lower_corner hψ hl hv] at hs'
  set c := longElt (m + 1) (ZMod g) * corner (longElt m (ZMod g)) with hcdef
  set X := ∑ᶠ b : DiscreteGroups.sglob.DzFp.lowB (ZMod g) m, τ.ρ (corner (b : GL (Fin m) (ZMod g))) v with hXdef
  have hLsum : ∑ᶠ b : DiscreteGroups.sglob.DzFp.lowB (ZMod g) m, l (τ.ρ (tilde (corner (tilde (b : GL (Fin m) (ZMod g))))) v) =
      l (τ.ρ c X) := by
    rw [hXdef, DiscreteGroups.sglob.DzFp.map_finsum_lower' (τ.ρ c), DiscreteGroups.sglob.DzFp.map_finsum_lower l]
    refine finsum_congr fun b => ?_
    rw [DiscreteGroups.sglob.DzFp.tilde_corner, DiscreteGroups.sglob.DzFp.tilde_tilde, ← hcdef, map_mul, Module.End.mul_apply]
  rw [hLsum] at hs'
  have hfe := hLFE g m ψ₀ hψ τ hτ γ hγ l hl X fun b hb =>
    DiscreteGroups.sglob.DzFp.corner_fixed τ.ρ v b (DiscreteGroups.sglob.DzFp.mem_lowB.2 hb)
  have hlX : l X = l v := by
    rw [hXdef, DiscreteGroups.sglob.DzFp.map_finsum_lower l]
    exact DiscreteGroups.sglob.DzFp.sum_lower_corner hψ hl hv
  rw [hlX] at hfe
  have hK : (Nat.card (unipB (ZMod g) (Fin m)) : ℂ) * W 1 ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.2 Nat.card_pos.ne') hW.2.2
  have hcX : l (τ.ρ c X) = s * l v := by
    apply mul_left_cancel₀ hK
    rw [hs']
    ring
  rw [hcX] at hfe
  apply mul_right_cancel₀ hv0
  rw [← hfe]
  ring
end DiscreteGroups.sglob.DzType
