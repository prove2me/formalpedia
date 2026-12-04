-- Prove2me | solution 1 for GlobalTheory.KerWt.jetLin_liftL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T20:19:50.897554+00:00
-- url     : https://prove2.me/submissions/d4d4a84f-2dd2-4ca2-ad2d-807f96bc1306

import Mathlib
import Definitions.hex_f5.hex_3b.Def_Formalism_LocalToGlobal_KernelLattices_FirstKernelLawReading
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_ee.hex_32.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_DualWeylPoint
import Definitions.hex_79.hex_7f.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_TensorBasis
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_ac.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ProdFinEqProdCastLE
import Definitions.hex_7c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaDistributionUnfolded
import Theorems.hex_c4.hex_23.Thm_GlobalTheory_KerWt_liftL_inl
import Theorems.hex_0a.hex_58.Thm_GlobalTheory_KerWt_liftL_inr
import Theorems.hex_d7.hex_23.Thm_GlobalTheory_KerWt_jetLin_inl_mul
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_90.hex_08.Thm_Formalism_L2_Ker_split_mono
import Theorems.hex_5d.hex_73.Thm_Formalism_MainNotions_OrbitPlaces_VGe_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.KerWt
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Th1.H
open MvPolynomial Formalism.L2.DIV
variable {K : Type} [Field K] {ι : Type} [Fintype ι] {a b n : ℕ}
namespace GlobalTheory.KerWt
theorem _root_.solution (J : (DVar ι a b →₀ ℕ) → K) (φ : Pol K ι b →ₐ[K] Pol K ι b)
    (R : MvPolynomial ((ι × Fin b × Fin b) ⊕ DVar ι a b) K) : jetLin J (liftL φ R) = φ (jetLin J R) := by
  induction R using MvPolynomial.induction_on' with
  | monomial m c =>
    rw [split_mono m]
    set p := m.comapDomain Sum.inl Sum.inl_injective.injOn
    set q := m.comapDomain Sum.inr Sum.inr_injective.injOn
    have h : (monomial (p.mapDomain Sum.inl + q.mapDomain Sum.inr) c : MvPolynomial ((ι × Fin b × Fin b) ⊕ DVar ι a b) K) =
        rename Sum.inl (monomial p 1) * rename Sum.inr (monomial q c) := by
      rw [rename_monomial, rename_monomial, monomial_mul, one_mul]
    rw [h, map_mul, liftL_inl, liftL_inr, jetLin_inl_mul, jetLin_inl_mul, map_smul]
  | add f g hf hg => rw [map_add, map_add, map_add, map_add, hf, hg]
end GlobalTheory.KerWt
