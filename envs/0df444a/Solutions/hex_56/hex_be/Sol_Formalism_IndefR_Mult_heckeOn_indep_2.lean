-- Prove2me | solution 2 for Formalism.IndefR.Mult.heckeOn_indep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T13:17:43.603714+00:00
-- url     : https://prove2.me/submissions/14ad6621-2900-42ed-a53b-70a1091feb5f

import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_7a.hex_b3.Def_Formalism_LocalToGlobal_IndefiniteReal_MultLemmas
import Theorems.hex_55.hex_f2.Thm_Formalism_IndefR_Mult_heckeLin_indep

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory Matrix IsDedekindDomain NumberField
open Formalism.L2.Theta
open scoped TensorProduct ContDiff InnerProductSpace
open Formalism Formalism.IndefR Formalism.IndefR.Mult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)) (V : HSp D)
variable {V} {S : D.what₂.Tau → SPar}
namespace Formalism.IndefR.Mult
theorem _root_.solution {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar} (M : DSModel V S) (K : Set (GA D V))
    (x : GA D V) (R R' : Finset (GA D V)) (T : MMap M)
    (hinv : ∀ a ∈ K, a⁻¹ ∈ K)
    (hT : ∀ v, ∀ k ∈ K, ∀ g, T v (g * k) = T v g) (hR : IsCosetRep V K x R) (hR' : IsCosetRep V K x R') :
    heckeOn M R T = heckeOn M R' T := by
  ext v g
  exact congrFun (heckeLin_indep K x R R' (T v) hinv (hT v) hR hR') g
end Formalism.IndefR.Mult
