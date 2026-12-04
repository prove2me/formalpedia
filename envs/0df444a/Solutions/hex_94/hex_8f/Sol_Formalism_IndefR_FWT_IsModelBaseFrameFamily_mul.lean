-- Prove2me | solution 1 for Formalism.IndefR.FWT.IsModelBaseFrameFamily.mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T11:46:36.208213+00:00
-- url     : https://prove2.me/submissions/f7c3c614-23a0-4ee9-863d-5c5a0045dc25

import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_20.hex_9e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspidalL2Subspace
import Definitions.hex_5e.hex_ae.Def_Formalism_LocalToGlobal_IndefiniteReal_ExistsChosenExtremalVector

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct InnerProductSpace
open Formalism Formalism.IndefR Formalism.IndefR.FWT
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult
  Formalism.IndefR.Datum Formalism.L2.Pj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open ReciprocityTheory.ChartRestriction.G.FD
variable {D : D7} {r : ℕ} {Comp : Type} {X : Comp → Data D.host.E r}
namespace Formalism.IndefR.FWT
namespace IsModelBaseFrameFamily
theorem _root_.solution {V : HSp D} {S : D.what₂.Tau → SPar} {M : DSModel V S} {hr : V.rank = r}
    {x₀ : (D.host.E →+* ℂ) → Matrix (Fin r) (Fin r) ℂ} (h : IsModelBaseFrameFamily M hr x₀) (ρ : D.what₂.Tau)
    (g : Matrix (Fin V.rank) (Fin V.rank) ℂ) :
    Matrix.reindex (finCongr hr) (finCongr hr) g * x₀ (tauE D ρ) =
      Matrix.reindex (finCongr hr) (finCongr hr) (g * x0Mat M ρ) := by
  rw [h ρ]
  exact Matrix.submatrix_mul_equiv g (x0Mat M ρ) _ (finCongr hr).symm _
end IsModelBaseFrameFamily
end Formalism.IndefR.FWT
