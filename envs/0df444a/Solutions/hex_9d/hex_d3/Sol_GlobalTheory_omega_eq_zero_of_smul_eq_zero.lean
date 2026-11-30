-- Prove2me | solution 1 for GlobalTheory.omega_eq_zero_of_smul_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T07:04:24.908134+00:00
-- url     : https://prove2.me/submissions/9f11aae0-d65e-4973-8ade-b9f814a4bc25

import Mathlib
import Definitions.hex_57.hex_10.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__InjectiveOfSmulMemRange_2dd4f395430d1cd0
import Definitions.hex_0c.hex_90.Def_ReciprocityTheory_DualLattices_ExistsPrimitiveRoot
import Definitions.hex_40.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivisibleDifferentialsTorsionFree
import Theorems.hex_01.hex_9a.Thm_ReciprocityTheory_PGsh_Ainf_theta_surj
import Theorems.hex_6e.hex_79.Thm_ReciprocityTheory_PGsh_Ainf_theta_xi
import Theorems.hex_eb.hex_c4.Thm_ReciprocityTheory_PGsh_exists_eps


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Ideal CategoryTheory Opposite
open GlobalTheory
open PDivGroup Sandwich Dieudonne
namespace GlobalTheory
theorem _root_.solution : GlobalTheory.Published.PrismaticDieudonneHodge → ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C], v.Integers O → ∀ [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O] (G : GlobalTheory.PDivGroup p O) (c : O) (w : G.omega), c ≠ 0 → c • w = 0 → w = 0 := by
  intro h p _ C _ _ _ v O _ _ hv _ _ G c w hc hcw
  haveI : IsDomain O := hv.hom_inj.isDomain (algebraMap O C)
  haveI : IsDomain (PreTilt O p) := PreTilt.isDomain C v O hv p
  obtain ⟨ε, hε⟩ := ReciprocityTheory.PGsh.exists_eps (p := p) C v O hv
  obtain ⟨M, D, φ, r, ι, π, -, hM, -, -, hr, -, hex, -⟩ := h p C v O hv ε hε
  haveI := (hM G).1
  haveI := (hM G).2.1
  obtain ⟨h1, -, -⟩ := free_of_reduction (ReciprocityTheory.PGsh.Ainf.theta_surj p O hv)
    (ReciprocityTheory.PGsh.Ainf.theta_xi p O hv ε hε) (r G) (hr G).1 fun m => ((hr G).2 m).1
  haveI := h1
  apply (hex G).1
  rw [map_zero]
  have h2 : c • ι G w = 0 := by rw [← map_smul, hcw, map_zero]
  exact (smul_eq_zero.1 h2).resolve_left hc
end GlobalTheory
