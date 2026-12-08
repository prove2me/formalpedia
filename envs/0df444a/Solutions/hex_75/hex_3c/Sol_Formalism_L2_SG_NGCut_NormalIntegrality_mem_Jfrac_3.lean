-- Prove2me | solution 3 for Formalism.L2.SG.NGCut.NormalIntegrality.mem_Jfrac
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:04:06.313493+00:00
-- url     : https://prove2.me/submissions/8d57e133-a29f-4c44-becb-3a095969a7d2

import Mathlib
import Definitions.hex_da.hex_2a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NormalIntegrality
import Definitions.hex_3e.hex_69.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NormBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NGCut Formalism.L2.SG.NGCut.NormalIntegrality
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
local notation "FI" => FractionalIdeal (nonZeroDivisors (𝓞 D.host.E)) D.host.E
variable (Λ : Submodule (𝓞 D.host.E) (VS D).V) (X : Submodule D.host.E (VS D).V) (y0 : (VS D).V)
  (hun : Formalism.HermitianLatticesTheory.IsUnimodular (VS D).hT Λ)
  (hiso : ∀ x ∈ X, ∀ x' ∈ X, brS (VS D) x x' = 0) (horth : ∀ x ∈ X, brS (VS D) y0 x = 0)
  (hy0 : y0 ∈ Λ) (c0 : 𝓞 D.host.E) (hc0 : (c0 : D.host.E) = brS (VS D) y0 y0) (hc0ne : c0 ≠ 0)
theorem solution {l : D.host.E} : l ∈ Jfrac Λ X y0 hun hiso horth hy0 c0 hc0 hc0ne ↔ l • y0 ∈ Λ ⊔ X.restrictScalars (𝓞 D.host.E) := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold Jfrac; try unfold X.restrictScalars; try unfold D.host.E; first | tauto | simp_all | grind | aesop)
