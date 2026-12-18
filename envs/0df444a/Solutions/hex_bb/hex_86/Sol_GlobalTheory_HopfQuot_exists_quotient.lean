-- Prove2me | solution 1 for GlobalTheory.HopfQuot.exists_quotient
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T02:57:40.976489+00:00
-- url     : https://prove2.me/submissions/afaea40c-d73b-4a62-9df5-6a3b6c38a696

import Mathlib
import Definitions.hex_37.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RedSurjective
import Definitions.hex_89.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerEqRangeOfRangeEqKer
import Definitions.hex_d9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobKerIdealLeAugIdeal
import Definitions.hex_af.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankHopfAlgebraEqRangeMulKernelStatement
import Definitions.hex_b6.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdditiveFrobeniusPullbackCotangentModVersc
import Definitions.hex_a4.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsQuotientFiniteCommGroupSchemeClosedSubgrou
import Theorems.hex_fe.hex_c9.Thm_GlobalTheory_HopfQuot_quotMap_trivial
import Theorems.hex_ce.hex_09.Thm_GlobalTheory_HopfQuot_mem_range_quotMap
import Theorems.hex_84.hex_b5.Thm_GlobalTheory_HopfQuot_ideal_apply_eq_zero
import Theorems.hex_32.hex_93.Thm_GlobalTheory_HopfQuot_ideal_eq_of_le_of_finrank_eq
import Theorems.hex_5c.hex_dc.Thm_GlobalTheory_HopfQuot_finrank_cartierDual
import Theorems.hex_75.hex_45.Thm_GlobalTheory_HopfQuot_quotMap_injective
import Theorems.hex_9b.hex_c8.Thm_Formalism_L2_Col_CoefPk_finrank_pos
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_e3.hex_ff.Thm_GlobalTheory_AffineThickening_Lifts_mul_zero
import Theorems.hex_06.hex_be.Thm_GlobalTheory_ArcConst_AlgZ_map
import Theorems.hex_9f.hex_80.Thm_GlobalTheory_CartierDual_map_injective_of_surjective
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_c6.hex_82.Thm_GlobalTheory_FinEt_IsSplitOfRank_finrank_eq
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_fc.hex_77.Thm_GlobalTheory_Forms_SymSq_finrank_eq
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_6d.hex_25.Thm_GlobalTheory_HermTools_IsExtension_finrank_eq
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_6c.hex_c2.Thm_GlobalTheory_IsLatticeEmb_finrank_eq
import Theorems.hex_49.hex_69.Thm_GlobalTheory_IsSymplecticBasisOfType_finrank_eq
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker
import Theorems.hex_cc.hex_99.Thm_GlobalTheory_Mean4O_ArMod_finrank_pos
import Theorems.hex_2c.hex_cd.Thm_GlobalTheory_PDiv_kerIdeal_le_ker_iff
import Theorems.hex_89.hex_83.Thm_GlobalTheory_Published_ComplexMultiplicationJSt_finrank_eq
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_e4.hex_7a.Thm_GlobalTheory_ShortVectors_finrank_eq
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_2f.hex_ce.Thm_GlobalTheory_T_finrank_hopfAlgebra_eq_range_mul_kernel
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_9e.hex_65.Thm_GlobalTheory_ZV_MapDeg_finrank_eq
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct Coalgebra Bialgebra GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Dieu
noncomputable section
open GlobalTheory GlobalTheory.HopfQuot
variable {k : Type} [Field k] {A : Type} [CommRing A] [HopfAlgebra k A] [IsCocomm k A]
  [Module.Finite k A] {C : Type} [CommRing C] [HopfAlgebra k C] [IsCocomm k C] [Module.Finite k C]
  (π : A →ₐc[k] C)
namespace GlobalTheory.HopfQuot
theorem _root_.solution : ∀ (k : Type) [Field k] (A : Type) [CommRing A] [HopfAlgebra k A]
    [IsCocomm k A] [Module.Finite k A] (C : Type) [CommRing C] [HopfAlgebra k C] [IsCocomm k C]
    [Module.Finite k C] (π : A →ₐc[k] C), Function.Surjective π → ∃ (B : Type) (_ : CommRing B)
    (_ : HopfAlgebra k B) (_ : IsCocomm k B) (_ : Module.Finite k B) (j : B →ₐc[k] A),
    Function.Injective j ∧ kerIdeal j = RingHom.ker π ∧ ∀ (D : Type) [CommRing D]
    [Bialgebra k D] (f : D →ₐc[k] A), kerIdeal f ≤ RingHom.ker π → ∀ d, f d ∈ Set.range j := by
  intro k _ A _ _ _ _ C _ _ _ _ π hπ
  have hinj := quotMap_injective π
  refine ⟨CartierDual k (CartierDual k A ⧸ kerIdeal (CartierDual.map π)), inferInstance,
    inferInstance, inferInstance, inferInstance, quotMap π, hinj, ?_, ?_⟩
  · have hle : kerIdeal (quotMap π) ≤ RingHom.ker π :=
      (kerIdeal_le_ker_iff _ (π : A →ₐ[k] C)).2 (quotMap_trivial π)
    refine ideal_eq_of_le_of_finrank_eq (k := k) hle ?_
    have hA := GlobalTheory.T.finrank_hopfAlgebra_eq_range_mul_kernel k A _ (quotMap π)
    have hD := GlobalTheory.T.finrank_hopfAlgebra_eq_range_mul_kernel k (CartierDual k A) (CartierDual k C) (CartierDual.map π)
    rw [LinearMap.finrank_range_of_inj (f := ((quotMap π : CartierDual k (CartierDual k A ⧸ kerIdeal (CartierDual.map π)) →ₐ[k] A)).toLinearMap)
      (by exact hinj),
      finrank_cartierDual] at hA
    rw [LinearMap.finrank_range_of_inj (f := ((CartierDual.map π : CartierDual k C →ₐ[k] CartierDual k A)).toLinearMap)
      (by exact CartierDual.map_injective_of_surjective hπ), finrank_cartierDual,
      finrank_cartierDual] at hD
    have hC : Module.finrank k (A ⧸ RingHom.ker π) = Module.finrank k C :=
      (Ideal.quotientKerAlgEquivOfSurjective (f := (π : A →ₐ[k] C)) hπ).toLinearEquiv.finrank_eq
    haveI : Nontrivial A := RingHom.domain_nontrivial (counitAlgHom k A : A →+* k)
    have hpos : 0 < Module.finrank k A := Module.finrank_pos
    rw [hC]
    have hQ : 0 < Module.finrank k (CartierDual k A ⧸ kerIdeal (CartierDual.map π)) := by
      rcases Nat.eq_zero_or_pos (Module.finrank k (CartierDual k A ⧸ kerIdeal (CartierDual.map π)))
        with h0 | h0
      · rw [h0, mul_zero] at hD; omega
      · exact h0
    exact Nat.eq_of_mul_eq_mul_left hQ (by rw [← hA, hD, mul_comm])
  · intro D _ _ f hf d
    exact mem_range_quotMap π (ideal_apply_eq_zero π f hf d)
end GlobalTheory.HopfQuot
