-- Prove2me | solution 1 for DiscreteGroups.sglob.DzFp.vanish_of_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T06:05:10.402294+00:00
-- url     : https://prove2.me/submissions/608750ac-2e9e-4460-959a-87f4d3d6067c

import Mathlib
import Definitions.hex_cf.hex_c5.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFpMat
import Definitions.hex_ef.hex_5b.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFpVec
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.SmGL GlobalTheory.Whittaker GlobalTheory.LocLanglands DiscreteGroups.sglob.DzRed
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzFp
variable {k : Type} [Field k] {V : Type} [AddCommGroup V] [Module ℂ V]
namespace DiscreteGroups.sglob.DzFp
theorem _root_.solution {n : ℕ} {ψ : AddChar k Circle} {ρ : Representation ℂ (GL (Fin n) k) V}
    {l : Module.Dual ℂ V} (hl : IsFunctional ψ ρ l) {v : V}
    (hv : ∀ u ∈ unipB k (Fin n), ρ u v = (ψ (superDiag u) : ℂ) • v) {Y u₁ u₂ : GL (Fin n) k}
    (h1 : u₁ ∈ unipB k (Fin n)) (h2 : u₂ ∈ unipB k (Fin n)) (hc : u₁ * Y = Y * u₂)
    (hne : ψ (superDiag u₁) ≠ ψ (superDiag u₂)) : l (ρ Y v) = 0 := by
  have e1 : l (ρ (u₁ * Y) v) = ψ (superDiag u₁) * l (ρ Y v) := by rw [map_mul, Module.End.mul_apply, hl u₁ h1]
  have e2 : l (ρ (Y * u₂) v) = ψ (superDiag u₂) * l (ρ Y v) := by
    rw [map_mul, Module.End.mul_apply, hv u₂ h2, map_smul, map_smul, smul_eq_mul]
  rw [hc, e2] at e1
  have hne' : (ψ (superDiag u₁) : ℂ) ≠ ψ (superDiag u₂) := fun h => hne (Circle.ext h)
  have : ((ψ (superDiag u₂) : ℂ) - ψ (superDiag u₁)) * l (ρ Y v) = 0 := by rw [sub_mul, e1, sub_self]
  exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hne'.symm)
end DiscreteGroups.sglob.DzFp
