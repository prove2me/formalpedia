-- Prove2me | solution 1 for Formalism.L2.Col.trF_nbFunI
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T13:54:11.074159+00:00
-- url     : https://prove2.me/submissions/331a5caf-3009-44d5-abc9-614ad0ba10b8

import Definitions.hex_7a.hex_64.Def_Formalism_LocalToGlobal_Columns_HeckeInertLemmas
import Definitions.hex_39.hex_39.Def_Formalism_LocalToGlobal_Columns_WmLemmas
import Definitions.hex_f1.hex_f0.Def_Formalism_LocalToGlobal_Divisibility_LiftLatInst
import Definitions.hex_ec.hex_01.Def_Formalism_LocalToGlobal_Columns_HeckeInertTr
import Theorems.hex_30.hex_c0.Thm_Formalism_L2_Col_DecoSet_sum_inertNb_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Module
variable {X : Fields} {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 X.E))}
namespace Formalism.L2.Col
theorem _root_.solution {V : Type} [AddCommGroup V] [Module X.K V] (a : GLG X.E n SG) (P : Ideal (𝓞 X.E)) (s : List ℕ)
    (ψ : DecoSet X.E n ST SG → V) :
    trF X n ST SG V a (nbFunI X.K V P s ψ) = nbFunI X.K V P s (trF X n ST SG V a ψ) := by
  funext d
  show ∑ d₁ ∈ (((1 : UF X.E n), a⁻¹) • d).inertNb P s, ψ d₁ =
    ∑ d₁ ∈ d.inertNb P s, ψ (((1 : UF X.E n), a⁻¹) • d₁)
  exact DecoSet.sum_inertNb_smul P s _ d ψ
end Formalism.L2.Col
