-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.bwA_span_elem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:51:57.163385+00:00
-- url     : https://prove2.me/submissions/0849e83c-0e22-4baa-97a7-138a17e8169d

import Definitions.hex_84.hex_12.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_LatticeInclusionOfSubIntegral
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_15.hex_d3.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_BwAValIntegralNonneg
import Theorems.hex_e2.hex_d2.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwA_rowAct_elem_eq
import Theorems.hex_54.hex_e3.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwA_rowDiv_map
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


section
noncomputable section
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms NumberField
variable (D : D7) (u : D.what₂.Word)
section Val
variable {LL : Type} [Field LL] (Pl : Rows.Places LL) (w : Pl.Pl)
end Val
section Weyl
variable (R : Type) [CommRing R] {r n : ℕ}
private theorem rowDiv_mem_weyl_of_mem (hn : n ≤ r) (ν : Fin n → ℕ) (a b : Fin r) (k : ℕ)
    (f : MvPolynomial (Fin r × Fin n) R) (hf : f ∈ Formalism.GradedWeylDivisibility.weyl R r n hn ν) :
    Formalism.GradedWeylDivisibility.rowDiv R a b k f ∈ Formalism.GradedWeylDivisibility.weyl R r n hn ν := by
  let L : MvPolynomial (Fin r × Fin n) R →ₗ[R] MvPolynomial (Fin r × Fin n) R :=
    { toFun := fun g => Formalism.GradedWeylDivisibility.rowDiv R a b k g
      map_add' := fun x y => by simp [Formalism.GradedWeylDivisibility.rowDiv]
      map_smul' := fun t x => by simp [Formalism.GradedWeylDivisibility.rowDiv] }
  unfold Formalism.GradedWeylDivisibility.weyl at hf ⊢
  have key : Submodule.span R (Set.range fun w : List (Fin r × Fin r × ℕ) => Formalism.GradedWeylDivisibility.applyWord R w (Formalism.GradedWeylDivisibility.hw R hn ν)) ≤
      (Submodule.span R (Set.range fun w : List (Fin r × Fin r × ℕ) =>
        Formalism.GradedWeylDivisibility.applyWord R w (Formalism.GradedWeylDivisibility.hw R hn ν))).comap L := by
    rw [Submodule.span_le]
    rintro _ ⟨w, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap]
    first
      | exact Submodule.subset_span ⟨(a, b, k) :: w, rfl⟩
      | exact Submodule.subset_span ⟨(a, b, k) :: w, by simp [Formalism.GradedWeylDivisibility.applyWord, L]⟩
  exact key hf
end Weyl
section Grade
variable {R : Type} [CommRing R] {r n : ℕ}
end Grade
section Span
variable {K : Type} [Field K] (O : Subring K) {r n : ℕ} (hn : n ≤ r) (ν : Fin n → ℕ)
end Span
section Blocks
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}
end Blocks
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms NumberField
variable (D : D7) (u : D.what₂.Word)
variable {K : Type} [Field K] (O : Subring K) {r n : ℕ} (hn : n ≤ r) (ν : Fin n → ℕ)
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
theorem _root_.solution (a b : Fin r) (c : K) (hc : c ∈ O) (f : MvPolynomial (Fin r × Fin n) K)
    (hf : f ∈ bwA_span O hn ν) : Formalism.GradedWeylDivisibility.rowAct K (1 + Matrix.single b a c) f ∈ bwA_span O hn ν := by
  have key : bwA_span O hn ν ≤ (bwA_span O hn ν).comap
      ((Formalism.GradedWeylDivisibility.rowAct K (1 + Matrix.single b a c)).toLinearMap.restrictScalars O) := by
    show Submodule.span O _ ≤ _
    rw [Submodule.span_le]
    rintro _ ⟨g, hg, rfl⟩
    show Formalism.GradedWeylDivisibility.rowAct K (1 + Matrix.single b a c) (MvPolynomial.map (Int.castRingHom K) g) ∈ bwA_span O hn ν
    rw [bwA_rowAct_elem_eq, Polynomial.eval_eq_sum_range]
    refine Submodule.sum_mem _ fun k _ => ?_
    have h1 : (Formalism.GradedWeylDivisibility.rowGen K a b (MvPolynomial.map (Int.castRingHom K) g)).coeff k =
        MvPolynomial.map (Int.castRingHom K) (Formalism.GradedWeylDivisibility.rowDiv ℤ a b k g) :=
      (bwA_rowDiv_map (Int.castRingHom K) a b k g).symm
    rw [h1, ← map_pow, mul_comm, ← MvPolynomial.smul_eq_C_mul]
    have hmem : MvPolynomial.map (Int.castRingHom K) (Formalism.GradedWeylDivisibility.rowDiv ℤ a b k g) ∈ bwA_span O hn ν :=
      Submodule.subset_span ⟨_, rowDiv_mem_weyl_of_mem ℤ hn ν a b k g hg, rfl⟩
    exact Submodule.smul_mem _ (⟨c ^ k, pow_mem hc k⟩ : O) hmem
  exact key hf
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
