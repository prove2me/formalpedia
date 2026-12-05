-- Prove2me | solution 1 for GlobalTheory.GlueUnique.mem_of_inc_mem_hat
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:01:07.573391+00:00
-- url     : https://prove2.me/submissions/9438694d-72af-4f8e-9958-5a1407b2d888

import Mathlib
import Definitions.hex_c1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemHatIffOfSelfDual
import Definitions.hex_8d.hex_52.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GluedHermitianLatticeUnique
import Theorems.hex_a7.hex_66.Thm_GlobalTheory_AdIsom_hat_induction
import Theorems.hex_5b.hex_39.Thm_GlobalTheory_AdIsom_hat_mono
import Theorems.hex_7e.hex_89.Thm_GlobalTheory_AdIsom_inc_mem_hat_iff
import Theorems.hex_af.hex_4a.Thm_GlobalTheory_GlueUnique_exists_lattice
import Theorems.hex_1c.hex_2c.Thm_GlobalTheory_GlueUnique_inc_injective
import Theorems.hex_f2.hex_e5.Thm_GlobalTheory_GlueUnique_map_mulVec_gen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain Matrix
open Formalism.L2.DIV (Pl)
open Formalism.IndefR.Lev (EAf)
open Formalism.IndefR.Datum (IsSelfDualC)
open GlobalTheory.IndefiniteRowSideFullHecke.FlatSpaceComponents GlobalTheory.AdIsom
open GlobalTheory GlobalTheory.GlueUnique
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
theorem solution {n : ℕ} {Λ : Submodule (𝓞 D.host.E) (Fin n → D.host.E)} (h : Λ.FG)
    {x : Fin n → D.host.E} (hx : (fun i => inc D (x i)) ∈ hat Λ) : x ∈ Λ := by
  obtain ⟨Q, Λ', h1, h2, h3, h4⟩ := exists_lattice Λ h
  refine h4 x ((inc_mem_hat_iff h1 x).1 (hat_mono h2 hx)) ?_
  have h5 : (LinearMap.toMatrix' Q).map (inc D) *ᵥ (fun i => inc D (x i)) = 0 := by
    refine hat_induction (p := fun y => (LinearMap.toMatrix' Q).map (inc D) *ᵥ y = 0) ?_ (mulVec_zero _) ?_ ?_ hx
    · intro y hy
      rw [map_mulVec_gen, h3 y hy]
      funext i
      exact RingHom.map_zero _
    · intro a b ha hb
      rw [mulVec_add, ha, hb, add_zero]
    · intro a _ b hb
      rw [mulVec_smul, hb, smul_zero]
  rw [map_mulVec_gen] at h5
  funext i
  exact inc_injective ((congrFun h5 i).trans (RingHom.map_zero _).symm)
