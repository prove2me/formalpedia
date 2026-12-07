-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_Comm_fix_of_span_39a44138c1ba
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:50:38.36438+00:00
-- url     : https://prove2.me/submissions/6ad6e20c-eea7-4284-b128-460d55e98518

import Mathlib
import Definitions.hex_9d.hex_87.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FiniteDimensionalOfSlices
import Definitions.hex_f0.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LeviEqISupParts
import Theorems.hex_0f.hex_75.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_Comm_mem_colSpan_0f7341383dc2
import Theorems.hex_ec.hex_ae.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_Comm_frameProj_map_c6b72ecd28c7
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Published GlobalTheory.Published.AutFin GlobalTheory.StdPar GlobalTheory.ThK.SmoothLev GlobalTheory.CompanionTheory.Hypotheses₂.ConstFin GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart
open GlobalTheory.UAut GlobalTheory.AdelicU GlobalTheory.SiegelSet
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.Comm
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {r : ℕ} {X Y : Matrix (Fin n) (Fin r) E}
namespace GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.Comm
theorem _root_.solution {T : Finset (Fin r)} {g : GAd σ J} (hg : g ∈ uPart σ J X Y T) {k : Fin r} (hk : k ∈ T) :
    (GlobalTheory.AdelicU.matHom (AF F) σ J g).1 * (frameProj σ J X Y (block T k)).map (inclR (F := F) (AF F)) =
      (frameProj σ J X Y (block T k)).map (inclR (F := F) (AF F)) := by
  have hB : block T k ⊆ upTo T := fun i hi => ⟨k, hk, hi.1⟩
  have key : ∀ v, (GlobalTheory.AdelicU.matHom (AF F) σ J g).1 *ᵥ ((frameProj σ J X Y (block T k)).map (inclR (F := F) (AF F)) *ᵥ v) =
      (frameProj σ J X Y (block T k)).map (inclR (F := F) (AF F)) *ᵥ v := fun v => by
    refine hg _ ?_
    rw [frameProj_map, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
    exact Submodule.add_mem_sup (mem_colSpan X hB _) (mem_colSpan Y hB _)
  ext i j
  have := congrFun (key (Pi.single j 1)) i
  rw [mulVec_mulVec, mulVec_single_one, mulVec_single_one] at this
  exact this
end GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.Comm
