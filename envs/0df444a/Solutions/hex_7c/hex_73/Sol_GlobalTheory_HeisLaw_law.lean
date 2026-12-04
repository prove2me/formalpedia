-- Prove2me | solution 1 for GlobalTheory.HeisLaw.law
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T20:39:05.210758+00:00
-- url     : https://prove2.me/submissions/4c46fc46-c15b-43aa-a23d-db1715de8e9c

import Mathlib
import Definitions.hex_b3.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsBesPosOfBesselTied
import Definitions.hex_6c.hex_78.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NEqAndIsClosed
import Definitions.hex_51.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ThetaUnipotentActionCocycle
import Theorems.hex_dd.hex_38.Thm_GlobalTheory_HeisLaw_act_fTop
import Theorems.hex_87.hex_a5.Thm_GlobalTheory_HeisLaw_aCo_mul
import Theorems.hex_e5.hex_3a.Thm_GlobalTheory_HeisLaw_tCo_mul
import Theorems.hex_54.hex_66.Thm_GlobalTheory_HeisLaw_chr_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Per MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.IndefiniteRowSideFullHecke.BesselData (hA vecA actV)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HeisLaw
open GlobalTheory.BesselCompare GlobalTheory.RootExch GlobalTheory.BesselClosed
variable {D : D7} {L A B : HSp D} {ι : A.V →ₗ[D.host.E] B.V}
variable (d : FJDat L A B ι)
namespace GlobalTheory.HeisLaw
theorem _root_.solution : ∀ (D : D7) (L A B : HSp D) (ι : A.V →ₗ[D.host.E] B.V) (d : FJDat L A B ι), ∀ n ∈ d.N, ∀ n' ∈ d.N,
    d.aCo (n * n') = d.aCo n + d.aCo n' ∧ d.tCo (n * n') = d.tCo n + d.tCo n' - hA A (d.aCo n') (d.aCo n) ∧
    (∀ ψ : AddChar (AF D.host.F) ℂ, d.chr ψ (n * n') = d.chr ψ n * d.chr ψ n') ∧
    ∃ b : Fin d.ρ → AE D, actV B n d.fTop =
      vecA B d.fTop + ((frameMat B A ι).map (incA D)).mulVec (d.aCo n) + ∑ l, b l • vecA B (d.e l) :=
  fun _ _ _ _ _ d _ hn _ hn' => ⟨aCo_mul d hn hn', tCo_mul d hn hn', chr_mul d hn hn', act_fTop d hn⟩
end GlobalTheory.HeisLaw
