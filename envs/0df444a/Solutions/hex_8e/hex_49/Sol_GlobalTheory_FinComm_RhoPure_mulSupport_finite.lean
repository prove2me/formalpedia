-- Prove2me | solution 1 for GlobalTheory.FinComm.RhoPure.mulSupport_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T06:28:06.521605+00:00
-- url     : https://prove2.me/submissions/eb3feb48-d149-4712-abc6-c1cad490082f

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_83.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocPt
import Definitions.hex_f5.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepPureTensorLocal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.FinComm GlobalTheory.FinComm.RhoPure
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.FinComm.RhoPure
theorem _root_.solution {κ : Type} [Finite κ] (φ : ∀ u : Pl F, (κ → Fv F u) → ℂ)
    (hφ : ∀ᶠ u in cofinite, φ u = GlobalTheory.FinComm.indO u) (y : κ → AF F) :
    (Function.mulSupport fun u : Pl F => φ u fun i => evFin F u (y i)).Finite := by
  have h2 : ∀ᶠ u : Pl F in cofinite, ∀ i, evFin F u (y i) ∈ u.adicCompletionIntegers F :=
    Filter.eventually_all.2 fun i => (y i).2.2
  have h3 : ∀ᶠ u : Pl F in cofinite, (φ u fun i => evFin F u (y i)) = 1 := by
    filter_upwards [hφ, h2] with u hu hu2
    rw [hu]
    exact Set.indicator_of_mem (s := {x : κ → Fv F u | ∀ i, x i ∈ u.adicCompletionIntegers F}) hu2 _
  exact Filter.eventually_cofinite.1 h3
end GlobalTheory.FinComm.RhoPure
