-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.LocB.bnd_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T11:07:36.450726+00:00
-- url     : https://prove2.me/submissions/797ea78a-7083-4b52-b849-40d4df0e9b0b

import Definitions.hex_1b.hex_67.Def_Formalism_LocalToGlobal_HermitianForms_IsLocBasis
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
import Definitions.hex_2a.hex_03.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_StandardLattice
import Definitions.hex_69.hex_44.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocGen
import Theorems.hex_5d.hex_31.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_LocB_mem_bnd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.LocB
open NumberField
open scoped Matrix
variable (l : ℕ) [hl : Fact l.Prime]
variable (K : Type) [Field K] [NumberField K]
variable {l K}
variable (l K)
open Formalism.L2.DIV Formalism.L2.Col
variable {K} {n : ℕ}
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.LocB
theorem _root_.solution (d e : 𝓞 K) : (bnd d : Submodule (𝓞 K) (Fin n → K)) ≤ bnd (e * d) := by
  intro x hx
  rw [mem_bnd] at hx ⊢
  intro a
  obtain ⟨r, hr⟩ := hx a
  exact ⟨e * r, by rw [map_mul, hr, map_mul, mul_assoc]⟩
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.LocB
