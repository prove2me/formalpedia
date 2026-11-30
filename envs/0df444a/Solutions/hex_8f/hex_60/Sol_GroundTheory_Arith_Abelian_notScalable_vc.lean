-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.notScalable_vc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:56:21.526892+00:00
-- url     : https://prove2.me/submissions/e4ed81ac-2acf-4357-9216-c355b7f1e332

import Mathlib
import Definitions.hex_e1.hex_88.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronIstar
import Definitions.hex_ac.hex_d7.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronAdditive

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing
noncomputable section
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  (K : Type*) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] [DecidableEq K]
  [DecidableEq (ResidueField 𝒪)] [IsAdicComplete (maximalIdeal 𝒪) 𝒪]
  (W : WeierstrassCurve 𝒪) [(W.map (algebraMap 𝒪 K)).IsElliptic] {π : 𝒪} (hπ : Irreducible π)
include hπ
omit [IsFractionRing 𝒪 K] [DecidableEq K] [DecidableEq (ResidueField 𝒪)]
  [IsAdicComplete (maximalIdeal 𝒪) 𝒪] [(W.map (algebraMap 𝒪 K)).IsElliptic] hπ
namespace GroundTheory.Arith.Abelian
theorem _root_.solution {W : WeierstrassCurve 𝒪} (hmin : ∀ C : VariableChange 𝒪, ¬Scalable π (C • W))
    (C : VariableChange 𝒪) : ∀ C' : VariableChange 𝒪, ¬Scalable π (C' • C • W) := by
  intro C'
  rw [← mul_smul]
  exact hmin _
end GroundTheory.Arith.Abelian
