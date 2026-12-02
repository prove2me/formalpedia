-- Prove2me | solution 1 for Formalism.IndefR.Tow.OrbStPf.orbit_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T18:08:35.131741+00:00
-- url     : https://prove2.me/submissions/6c9cfeb1-0041-42f7-9fe6-200886084e3a

import Definitions.hex_b6.hex_88.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_OrbitDerMult
import Definitions.hex_32.hex_3e.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_MemSpanSmoothVec
import Definitions.hex_44.hex_79.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_OrbStPf
import Theorems.hex_09.hex_7e.Thm_Formalism_IndefR_Tow_OrbStPf_exp_mem_UH

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Mult MeasureTheory
open scoped ContDiff Matrix Topology
open Asymptotics
open Formalism Formalism.IndefR Formalism.IndefR.Tow Formalism.IndefR.Tow.OrbStPf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar}
open Classical
namespace Formalism.IndefR.Tow.OrbStPf
theorem _root_.solution (θ : InfFam D) (M : DSModel V S) (J : Set (GA D V)) (χ : GA D V → ℂ) (T : MMap M)
    (hT : IsMultMap θ M J χ T) (τ : D.what₂.Tau) (X : Matrix (Fin V.rank) (Fin V.rank) ℂ) (hX : X ∈ lieAt V τ)
    (v : M.Vec) (t : ℝ) (hs : M.rep τ (NormedSpace.exp (t • X)) (v τ) ∈ M.sm τ) (x : GA D V) :
    T v (x * oneP θ V τ X t) = T (Function.update v τ ⟨_, hs⟩) x := by

  have h := hT.equiv τ _ (exp_mem_UH M τ X hX t) v ⟨_, hs⟩ rfl
  first
    | (rw [h]; rfl)
    | (refine Eq.trans ?_ (congrFun h x).symm; rfl)
    | (convert (congrFun h x).symm using 1)
end Formalism.IndefR.Tow.OrbStPf
