-- Prove2me | solution 1 for Formalism.DworkPowerSeriesWeights.id_shape
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-24T22:20:52.432794+00:00
-- url     : https://prove2.me/submissions/48664cc8-7146-4b7f-9e47-a8cb39dfebfd

import Definitions.hex_f1.hex_f8.Def_Formalism_GaussJetBounds_StatementN
import Definitions.hex_96.hex_ea.Def_Formalism_GaussJetBounds_GaussJetProofs_ConstantCoeffAevalLinP
import Definitions.hex_34.hex_ae.Def_Formalism_GaussJetBounds_GaussJetProofs_ThmAOp
import Definitions.hex_dd.hex_e6.Def_Formalism_GaussJetBounds_MonoShapeTop
import Definitions.hex_1d.hex_64.Def_Formalism_GaussJetBounds_GaussJetProofs_NormDetLeOneOfEntries
import Definitions.hex_33.hex_4a.Def_Formalism_GaussJetBounds_GaussJetProofs_MfactEqProdUniv
import Definitions.hex_79.hex_be.Def_Formalism_GaussJetBounds_GaussJetProofs_FirstRowMinorDegreeLeOne
import Theorems.hex_59.hex_24.Thm_Formalism_DworkPowerSeriesWeights_firstRow_minor_degree_eq_one
import Theorems.hex_ce.hex_21.Thm_Formalism_DworkPowerSeriesWeights_shape_prod_eq
import Theorems.hex_93.hex_53.Thm_Formalism_FG_InjVAux_HasOrd_mono
import Theorems.hex_a0.hex_0c.Thm_Formalism_FG_InvIntVAux_Low_mono
import Theorems.hex_8c.hex_c7.Thm_Formalism_G_LogCR_Agree_mono
import Theorems.hex_64.hex_3f.Thm_Formalism_LT_CoeffP_Bd_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
universe u
open Formalism Formalism.DworkPowerSeriesWeights
open MvPolynomial
namespace Formalism.DworkPowerSeriesWeights
theorem _root_.solution {R : Type u} [CommRing R] {N0 N1 Cn : ℕ}
    (p : Fin Cn → ℕ) (hp : ∀ c, p c ≤ N0) (hp1 : ∀ c, 1 ≤ p c) (I : ∀ c, Fin (p c) → Fin N1) :
    ∀ mono ∈ (minorProd (oldRowLow (N1 := N1) (1 : Matrix (Fin N0) (Fin N0) R)) p hp I).support,
      (∑ y ∈ Finset.univ.filter (fun y : Fin N0 × Fin N1 => y.1.val = 0), mono y) = Cn := by
  intro mono hmono
  classical
  unfold minorProd at hmono
  have := shape_prod_eq (R := R) (fun mono : Fin N0 × Fin N1 →₀ ℕ =>
    ∑ y ∈ Finset.univ.filter (fun y : Fin N0 × Fin N1 => y.1.val = 0), mono y) (by simp)
    (fun a b => by simp [Finset.sum_add_distrib]) _
    (fun _ => 1) Finset.univ (fun c _ mono hm => firstRow_minor_degree_eq_one (R := R) (N1 := N1) (hp1 c) (hp c)
      (I c) mono hm) mono hmono
  simpa using this
end Formalism.DworkPowerSeriesWeights
