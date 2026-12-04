-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.JetEx.VacEqPf.smulLat_matOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T19:06:03.083748+00:00
-- url     : https://prove2.me/submissions/d3e13968-03fa-4ed6-afe0-f3be957f20fe

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_a4.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinAlgOfFinite
import Definitions.hex_96.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmulLatMatOf
import Theorems.hex_79.hex_e1.Thm_GlobalTheory_Mem_Col2_JetEx_VacEqPf_mem_lat
import Theorems.hex_4c.hex_5d.Thm_GlobalTheory_Mem_Col2_JetEx_VacEqPf_matOf_mulVec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.JetEx GlobalTheory.Mem.Col2.JetEx.VacEqPf
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.Mem.Col2.JetEx
variable {D : D7} {X : Fields} (s : Seam D X)
namespace GlobalTheory.Mem.Col2.JetEx.VacEqPf
theorem _root_.solution {n : ℕ} (γ : Sp X.E n ≃ₗ[X.E] Sp X.E n) (N : Submodule (𝓞 X.E) (Sp X.E n)) :
    (letI := D.host.cmStar; SDLat.smulLat (matOf s γ) (s.lat N)) = s.lat (gmap γ N) := by
  ext y
  rw [mem_lat s]
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨x, hx, rfl⟩ := (mem_lat s N w).1 hw
    exact ⟨γ x, ⟨x, hx, rfl⟩, (matOf_mulVec s γ x).symm⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨vec s x, (mem_lat s N _).2 ⟨x, hx, rfl⟩, matOf_mulVec s γ x⟩
end GlobalTheory.Mem.Col2.JetEx.VacEqPf
