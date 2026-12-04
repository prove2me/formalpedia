-- Prove2me | solution 1 for DiscreteGroups.sglob.DzFe.lhs_term
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T00:50:13.541234+00:00
-- url     : https://prove2.me/submissions/bb308eab-96ac-4e18-ad21-1defd09b3254

import Mathlib
import Definitions.hex_c4.hex_9a.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFeCut
import Definitions.hex_60.hex_79.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFeSv
import Definitions.hex_07.hex_b3.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFeOrth
import Definitions.hex_08.hex_a7.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFeMat
import Theorems.hex_1f.hex_87.Thm_DiscreteGroups_sglob_DzFe_umGL_val
import Theorems.hex_f7.hex_03.Thm_DiscreteGroups_sglob_DzFe_umGL_mem
import Theorems.hex_6c.hex_5b.Thm_DiscreteGroups_sglob_DzFe_bcol_zero
import Theorems.hex_e9.hex_ac.Thm_DiscreteGroups_sglob_DzFe_isColFix_hm
import Theorems.hex_77.hex_e9.Thm_DiscreteGroups_sglob_DzFe_psi_neg_mul
import Theorems.hex_8c.hex_c3.Thm_DiscreteGroups_sglob_DzFe_hmGL_val
import Theorems.hex_0d.hex_4c.Thm_DiscreteGroups_sglob_DzFe_sv_singular
import Theorems.hex_a3.hex_2d.Thm_DiscreteGroups_sglob_DzFe_sv_unit
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open GlobalTheory.GLq GlobalTheory.Whittaker GlobalTheory.SmGL Matrix
open scoped Classical
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzFe
variable {g : ℕ} [Fact g.Prime] {m : ℕ}
variable (ψ₀ : AddChar (ZMod g) Circle) (τ : FDRep ℂ (Gn g (m + 1)))
namespace DiscreteGroups.sglob.DzFe
theorem _root_.solution {γ : ℂ}
    (hγ : ∀ v : τ, ∑ᶠ y : Gn g (m + 1), (ψ₀ (Matrix.trace (y : Mt g (m + 1))) : ℂ) • τ.ρ y⁻¹ v = γ • v)
    (hτ : IsCusp τ.character) (hm : 0 < m) (l : Module.Dual ℂ τ) (hl : IsFunctional ψ₀ τ.ρ l) {j : ℕ} (v : τ)
    (hA : ∀ h, IsColFix j h → τ.ρ h v = v) (N : SIdx m → ZMod g) (b : JIdx m j → ZMod g) :
    (ψ₀ (-superDiag (umGL N)) : ℂ) * l (sv ψ₀ τ (Um N * Hm (bcol b)) v) =
      if b (j0 m j) = 0 then 0 else γ * l v := by
  split_ifs with hb
  · rw [← umGL_val, sv_singular ψ₀ τ hτ hm _ _ (by rw [bcol_zero]; exact hb), map_zero, mul_zero]
  · have hb' : bcol b 0 ≠ 0 := by rwa [bcol_zero]
    have hx : Um N * Hm (bcol b) = ((umGL N * hmGL (bcol b) hb' : Gn g (m + 1)) : Mt g (m + 1)) := by
      rw [Units.val_mul, umGL_val, hmGL_val]
    rw [hx, sv_unit ψ₀ τ hγ, map_smul, map_mul, Module.End.mul_apply, hl _ (umGL_mem N),
      hA _ (isColFix_hm b hb'), smul_eq_mul]
    have h1 := psi_neg_mul ψ₀ (superDiag (umGL N))
    linear_combination (γ * l v) * h1
end DiscreteGroups.sglob.DzFe
