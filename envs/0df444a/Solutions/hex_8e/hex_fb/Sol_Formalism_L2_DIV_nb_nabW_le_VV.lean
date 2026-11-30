-- Prove2me | solution 1 for Formalism.L2.DIV.nb_nabW_le_VV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T12:02:44.713056+00:00
-- url     : https://prove2.me/submissions/f1c38cb0-4f04-4136-916b-75bae5170977

import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_2f.hex_54.Def_Formalism_LocalToGlobal_Columns_LocWLemmas
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
import Definitions.hex_21.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanLocalIff
import Definitions.hex_01.hex_1b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_NablaIndependenceHolds
import Theorems.hex_d4.hex_a7.Thm_Formalism_L2_DIV_nb_wsmul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_36.hex_04.Thm_Formalism_GradedWeylDivisibility_dualWeylMap
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain
open scoped Matrix Pointwise
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] {n : ℕ}
local notation "Ow" => Formalism.L2.Col.Ow
namespace Formalism.L2.DIV
theorem _root_.solution (w : HeightOneSpectrum (𝓞 K)) (lam : ι → DomWeight n) (x : Pol K ι n) (hx : x ∈ nbNabW w lam) :
    x ∈ VV K lam := by
  unfold nbNabW Formalism.GradedWeylDivisibility.tensorLat at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨F, hF, rfl⟩ := hx
    refine Submodule.subset_span ⟨F, fun τ => ?_, rfl⟩
    obtain ⟨f0, hf0, h⟩ := hF τ
    rw [← h]
    exact Formalism.GradedWeylDivisibility.dualWeylMap (Ow w) K (algebraMap (Ow w) K) n n _ f0 hf0
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul r x _ hx => rw [nb_wsmul]; exact Submodule.smul_mem _ _ hx
end Formalism.L2.DIV
