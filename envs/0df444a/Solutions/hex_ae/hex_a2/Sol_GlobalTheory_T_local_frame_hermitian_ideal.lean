-- Prove2me | solution 1 for GlobalTheory.T.local_frame_hermitian_ideal
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:27:10.62083+00:00
-- url     : https://prove2.me/submissions/50f31eca-6875-47b2-b85f-b8a6237c7142

import Mathlib
import Definitions.hex_bf.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocalFrameHermitianIdeal
import Definitions.hex_41.hex_8f.Def_Formalism_LocalToGlobal_IndefiniteReal_ZeroPartEigenvalueConvention
import Definitions.hex_4f.hex_9f.Def_Formalism_LocalToGlobal_IndefiniteReal_EvalTieTOne
import Definitions.hex_95.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_RationalEmbedding
import Definitions.hex_a3.hex_19.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RowLevelMatch
import Definitions.hex_d2.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__DiscreteSeriesClassificationIff_9075060b63dba916
import Definitions.hex_66.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DiagGLConjApply
import Definitions.hex_c9.hex_35.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LevelPlacesNotIsConjPlaceRealDat
import Definitions.hex_1d.hex_9b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_BunExists
import Definitions.hex_e7.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LevelSubgroupCharacterUnitary
import Definitions.hex_36.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BSlotD
import Definitions.hex_2d.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocalFrameHermitianIdealStatement
import Theorems.hex_2d.hex_cb.Thm_Formalism_L2_DIV_redFn_frGL
import Theorems.hex_9d.hex_19.Thm_Formalism_L2_SG_Pf_BunEx_Unip_Zv
import Theorems.hex_a8.hex_df.Thm_Formalism_L2_SG_Pf_BunEx_Unip_exp
import Theorems.hex_22.hex_7d.Thm_Formalism_L2_SG_Pf_BunEx_Unip_mL_dvd
import Theorems.hex_70.hex_74.Thm_Formalism_L2_SG_Pf_BunEx_Unip_mem_Mo_of
import Theorems.hex_d4.hex_77.Thm_Formalism_L2_SG_Pf_BunEx_Unip_smul_span
import Theorems.hex_ff.hex_98.Thm_Formalism_L2_SG_Pf_BunEx_Unip_span_Mo
import Theorems.hex_b9.hex_9f.Thm_Formalism_L2_SG_Pf_BunEx_Unip_sumZ
import Theorems.hex_e3.hex_49.Thm_Formalism_L2_SG_Pf_unitaryCongruence_K_inv
import Theorems.hex_5b.hex_d2.Thm_Formalism_L2_SG_Pf_unitaryCongruence_K_sub_mv
import Theorems.hex_38.hex_7d.Thm_Formalism_L2_SG_Pf_unitaryCongruence_hA_int
import Theorems.hex_5d.hex_19.Thm_Formalism_L2_SG_Pf_unitaryCongruence_mL_Mo
import Theorems.hex_22.hex_e5.Thm_Formalism_L2_SG_Pf_unitaryCongruence_sigA_mem
import Theorems.hex_e7.hex_80.Thm_GlobalTheory_SeeConjGroup_Bwd_Tab_all
import Theorems.hex_b5.hex_4b.Thm_GlobalTheory_SeeConjGroup_Bwd_ZD_mul
import Theorems.hex_87.hex_65.Thm_GlobalTheory_SeeConjGroup_Bwd_ZD_neg
import Theorems.hex_24.hex_b2.Thm_GlobalTheory_SeeConjGroup_Bwd_entry_zero
import Theorems.hex_17.hex_7d.Thm_GlobalTheory_SeeConjGroup_Bwd_ew_int
import Theorems.hex_1a.hex_bc.Thm_GlobalTheory_SeeConjGroup_Bwd_flag_b
import Theorems.hex_70.hex_dd.Thm_GlobalTheory_SeeConjGroup_Bwd_flag_e
import Theorems.hex_7d.hex_86.Thm_GlobalTheory_SeeConjGroup_Bwd_flag_f
import Theorems.hex_60.hex_bb.Thm_GlobalTheory_SeeConjGroup_Bwd_flag_mem
import Theorems.hex_fd.hex_9f.Thm_GlobalTheory_SeeConjGroup_Bwd_hA_abs
import Theorems.hex_2c.hex_49.Thm_GlobalTheory_SeeConjGroup_Bwd_hA_neg_left
import Theorems.hex_ea.hex_d9.Thm_GlobalTheory_SeeConjGroup_Bwd_inv_unip
import Theorems.hex_19.hex_09.Thm_GlobalTheory_SeeConjGroup_Bwd_mem_hat
import Theorems.hex_5d.hex_af.Thm_GlobalTheory_SeeConjGroup_Bwd_rank_Y
import Theorems.hex_88.hex_c3.Thm_GlobalTheory_SeeConjGroup_Bwd_sig_adj
import Theorems.hex_1a.hex_45.Thm_GlobalTheory_SeeConjGroup_Bwd_sub_add_mv
import Theorems.hex_60.hex_19.Thm_GlobalTheory_SeeConjGroup_Bwd_symmetricFlagBasisVectors_eq_centre
import Theorems.hex_49.hex_54.Thm_GlobalTheory_SeeConjGroup_CoefRead_flagV_mem
import Theorems.hex_9c.hex_10.Thm_GlobalTheory_SeeConjGroup_CoefRead_flagVector_map_bilinear
import Theorems.hex_42.hex_da.Thm_GlobalTheory_SeeConjGroup_CoefRead_key_gen
import Theorems.hex_d3.hex_03.Thm_GlobalTheory_SeeConjGroup_CoefRead_memLf
import Theorems.hex_72.hex_a6.Thm_GlobalTheory_SeeConjGroup_CoefRead_read_gen
import Theorems.hex_df.hex_c5.Thm_GlobalTheory_SeeConjGroup_CoefRead_redV_of
import Theorems.hex_f6.hex_ee.Thm_GlobalTheory_SeeConjGroup_CoefRead_resS_natCast
import Theorems.hex_8b.hex_bf.Thm_GlobalTheory_SeeConjGroup_CoefRead_second
import Theorems.hex_e2.hex_5c.Thm_GlobalTheory_SeeConjGroup_CoefRead_sum_flagV
import Theorems.hex_3d.hex_93.Thm_GlobalTheory_SeeConjGroup_redV_eq_of_int
import Theorems.hex_f8.hex_9f.Thm_P2M_GlobalTheory_SeeConjGroup_Bwd_rank_Y__7dd679fabb41
import Theorems.hex_06.hex_80.Thm_P2M_GlobalTheory_SeeConjGroup_CoefRead_hA_neg_left__8ebca478997c
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open scoped TensorProduct InnerProductSpace
namespace Formalism.IndefR.Links
attribute [local instance] HMod.nH HMod.iH HMod.fH
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
attribute [local instance] CoefA.nW CoefA.iW CoefA.fW
section Spaces
open Formalism.IndefR.Lev
end Spaces
end Formalism.IndefR.Links
end
end
section
noncomputable section
namespace Formalism.L2.DIV
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.L2.Herm
open scoped TensorProduct
section Fin
variable {κ : Type} [CommRing κ] {n : ℕ}
end Fin
end Formalism.L2.DIV
end
end
section
noncomputable section
namespace Formalism.L2.DIV
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.L2.Herm
open scoped TensorProduct
section Fin
variable {κ : Type} [CommRing κ] {n : ℕ}
end Fin
end Formalism.L2.DIV
end
end
section
noncomputable section
namespace Formalism.L2.DIV
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.L2.Herm
open scoped TensorProduct
section Lev
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] {n : ℕ}
  {LL : Type} [CommRing LL]
variable {hc : CMData F E} {J : Matrix (Fin n) (Fin n) E} {β : GL (Fin n) (E ⊗[F] Af F)} {D : LevDat E LL n}
end Lev
end Formalism.L2.DIV
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.AutomorphicEvaluation Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.PoincareInHH.PoincareSetting MeasureTheory NumberField IsDedekindDomain
open scoped InnerProductSpace TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SeeConjRead
open GlobalTheory.SeeConjGroup Formalism.L2.SG.HidaSetting
open scoped Matrix
namespace GlobalTheory
open Formalism.L2.SG.Pf.BunEx.Unip Formalism.L2.SG.Pf.unitaryCongruence
theorem mo_of_coef_mod : ∀ (I : AutInst) (g : ℕ) {r k : ℕ} (e0 f0 : Fin r → VA I) (z0 : VA I) (bw bwd : Fin k → VA I) (ew : I.E ⊗[I.F] Af I.F), Formalism.L2.SG.Pf.BunEx.Unip.FH I g e0 f0 z0 bw bwd ew → ∀ v ∈ I.Lf, ∀ (Se : Set (Fin r)) (Sb : Set (Fin k)), (∀ a, a ∉ Se → ZMod' I g (hA I (f0 a) v)) → (∀ a, ZMod' I g (hA I (e0 a) v)) → ZMod' I g (hA I z0 v) → (∀ i, i ∉ Sb → ZMod' I g (hA I (bwd i) v)) → (∀ i, ZMod' I g (hA I (bw i) v)) → v ∈ Formalism.L2.SG.Pf.unitaryCongruence.Mo I g (e0 '' Se ∪ bw '' Sb) := by
  intro I g r k e0 f0 z0 bw bwd ew h v hv Se Sb hf he hz hbd hb
  have hm := h.mem
  refine mem_Mo_of (exp h v hv) ?_
  classical
  unfold Rc
  refine add_mem (add_mem (sub_mem (add_mem ?_ ?_) ?_) ?_) ?_
  · refine Submodule.sum_mem _ fun a _ => ?_
    by_cases ha : a ∈ Se
    · exact span_Mo (smul_span I (Formalism.L2.SG.Pf.unitaryCongruence.hA_int I (hm.1 a).2 hv) (Or.inl ⟨a, ha, rfl⟩))
    · exact mL_Mo I (Zv I g (hf a ha) (hm.1 a).1)
  · exact mL_Mo I (sumZ I g _ _ _ (fun a _ => he a) (fun a _ => (hm.1 a).2))
  · exact mL_Mo I (Zv I g hz hm.2.1)
  · refine Submodule.sum_mem _ fun i _ => ?_
    by_cases hi : i ∈ Sb
    · exact span_Mo (smul_span I (Formalism.L2.SG.Pf.unitaryCongruence.hA_int I (hm.2.2 i).2 hv) (Or.inr ⟨i, hi, rfl⟩))
    · exact mL_Mo I (Zv I g (hbd i hi) (hm.2.2 i).1)
  · exact mL_Mo I (sumZ I g _ _ _ (fun i _ => hb i) (fun i _ => (hm.2.2 i).2))
end GlobalTheory
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.AutomorphicEvaluation Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.PoincareInHH.PoincareSetting MeasureTheory NumberField IsDedekindDomain
open scoped InnerProductSpace TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SeeConjRead
open GlobalTheory.SeeConjGroup Formalism.L2.SG.HidaSetting
open scoped Matrix
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.mem_span_add_smul_lattice_of_frame_coeffs_zmod : ∀ (I : AutInst) (g : ℕ) {r k : ℕ} (e0 f0 : Fin r → VA I) (z0 : VA I) (bw bwd : Fin k → VA I) (ew : I.E ⊗[I.F] Af I.F), Formalism.L2.SG.Pf.BunEx.Unip.FH I g e0 f0 z0 bw bwd ew → ∀ v ∈ I.Lf, ∀ (Se : Set (Fin r)) (Sb : Set (Fin k)), (∀ a, a ∉ Se → ZMod' I g (hA I (f0 a) v)) → (∀ a, ZMod' I g (hA I (e0 a) v)) → ZMod' I g (hA I z0 v) → (∀ i, i ∉ Sb → ZMod' I g (hA I (bwd i) v)) → (∀ i, ZMod' I g (hA I (bw i) v)) → v ∈ Formalism.L2.SG.Pf.unitaryCongruence.Mo I g (e0 '' Se ∪ bw '' Sb) := by
  first | exact @GlobalTheory.mo_of_coef_mod | exact GlobalTheory.mo_of_coef_mod | (intros; apply GlobalTheory.mo_of_coef_mod <;> assumption)
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.AutomorphicEvaluation Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.PoincareInHH.PoincareSetting MeasureTheory NumberField IsDedekindDomain
open scoped InnerProductSpace TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SeeConjRead
open GlobalTheory.SeeConjGroup Formalism.L2.SG.HidaSetting
open scoped Matrix
noncomputable section
namespace GlobalTheory.SeeConjGroup.Bwd
open Formalism.L2.SG.Pf.BunEx.Unip Formalism.L2.SG.Pf.unitaryCongruence
section Gen
variable {I : AutInst} {g : ℕ} {r k : ℕ} {e0 f0 : Fin r → VA I} {z0 : VA I} {bw bwd : Fin k → VA I}
  {ew : I.E ⊗[I.F] Af I.F}
theorem cong_of_pairs (h : FH I g e0 f0 z0 bw bwd ew) {x : I.Gf} (hx : x ∈ I.Kset) (P : VA I → VA I → Prop)
    (hP : ∀ t ∈ I.Lf, ∀ s ∈ I.Lf, P t s → P s t → ZMod' I g (hA I t ((I.fmat x - 1) *ᵥ s)))
    (hT : Tab P e0 f0 bw bwd z0) : K2cong I g e0 z0 bw x := by
  have hm := h.mem
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hT
  refine ⟨fun a => ?_, ?_, fun i => ?_⟩
  · have := GlobalTheory.T.mem_span_add_smul_lattice_of_frame_coeffs_zmod I g e0 f0 z0 bw bwd ew h _ (K_sub_mv I hx (hm.1 a).1) {b | b.1 < a.1} ∅
      (fun c hc => hP _ (hm.1 c).2 _ (hm.1 a).1 (h1 a c (not_lt.1 hc)).1 (h1 a c (not_lt.1 hc)).2)
      (fun c => hP _ (hm.1 c).1 _ (hm.1 a).1 (h2 c a) (h2 a c))
      (hP _ hm.2.1 _ (hm.1 a).1 (h3 a).1 (h3 a).2)
      (fun i _ => hP _ (hm.2.2 i).2 _ (hm.1 a).1 (h4 a i).1 (h4 a i).2)
      (fun i => hP _ (hm.2.2 i).1 _ (hm.1 a).1 (h5 a i).1 (h5 a i).2)
    rw [Set.image_empty, Set.union_empty] at this
    exact this
  · have := GlobalTheory.T.mem_span_add_smul_lattice_of_frame_coeffs_zmod I g e0 f0 z0 bw bwd ew h _ (K_sub_mv I hx hm.2.1) Set.univ ∅
      (fun c hc => absurd (Set.mem_univ c) hc)
      (fun c => hP _ (hm.1 c).1 _ hm.2.1 (h3 c).2 (h3 c).1)
      (hP _ hm.2.1 _ hm.2.1 h6 h6)
      (fun i _ => hP _ (hm.2.2 i).2 _ hm.2.1 (h7 i).1 (h7 i).2)
      (fun i => hP _ (hm.2.2 i).1 _ hm.2.1 (h8 i).1 (h8 i).2)
    rw [Set.image_empty, Set.union_empty, Set.image_univ] at this
    exact this
  · have := GlobalTheory.T.mem_span_add_smul_lattice_of_frame_coeffs_zmod I g e0 f0 z0 bw bwd ew h _ (K_sub_mv I hx (hm.2.2 i).1) Set.univ {j | j.1 < i.1}
      (fun c hc => absurd (Set.mem_univ c) hc)
      (fun c => hP _ (hm.1 c).1 _ (hm.2.2 i).1 (h5 c i).2 (h5 c i).1)
      (hP _ hm.2.1 _ (hm.2.2 i).1 (h8 i).2 (h8 i).1)
      (fun j hj => hP _ (hm.2.2 j).2 _ (hm.2.2 i).1 (h9 i j (not_lt.1 hj)).1 (h9 i j (not_lt.1 hj)).2)
      (fun j => hP _ (hm.2.2 j).1 _ (hm.2.2 i).1 (h10 j i) (h10 i j))
    rw [Set.image_univ] at this
    exact this
end Gen
end GlobalTheory.SeeConjGroup.Bwd
end
end
section
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.SplitPrimeNormLemmas
open scoped Matrix
namespace Formalism.L2.SG.InstExistsPf
variable (D : D7)
end Formalism.L2.SG.InstExistsPf
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.AutomorphicEvaluation Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.PoincareInHH.PoincareSetting MeasureTheory NumberField IsDedekindDomain
open scoped InnerProductSpace TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SeeConjRead
open GlobalTheory.SeeConjGroup Formalism.L2.SG.HidaSetting
open scoped Matrix
noncomputable section
namespace GlobalTheory.SeeConjGroup.CoefRead
open Classical
theorem rank_val (D : D7) : (Yc D 0).rank = 2 * D.R.rS + D.R.k + 1 := by
  rw [show (Yc D 0).rank = D.R.r from Formalism.L2.SG.InstExistsPf.rank_eq D]
  obtain ⟨j, hj⟩ := D.R.m_even; have := D.R.two_le_m; simp only [Formalism.BasicNotions.Ranks.r, Formalism.BasicNotions.Ranks.rS]; omega
end GlobalTheory.SeeConjGroup.CoefRead
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.AutomorphicEvaluation Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.PoincareInHH.PoincareSetting MeasureTheory NumberField IsDedekindDomain
open scoped InnerProductSpace TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SeeConjRead
open GlobalTheory.SeeConjGroup Formalism.L2.SG.HidaSetting
open scoped Matrix
noncomputable section
namespace GlobalTheory.SeeConjGroup.CoefRead
open Classical
open Formalism.L2.SG.Pf.unitaryCongruence Formalism.L2.SG.Pf.BunEx.Unip
theorem Rc_flag {D : D7} (e0 f0 : Fin D.R.rS → VA (II D)) (z0 : VA (II D)) (bw bwd : Fin D.R.k → VA (II D)) (w : Bool)
    (u : VA (II D)) :
    Rc (II D) e0 f0 z0 bw bwd u =
      (∑ q : Fin (Yc D 0).rank, hA (II D) (flagV D.R.rS D.R.k (Yc D 0).rank f0 e0 (dualOrRevBasis w bw bwd) (-z0) q) u •
        flagV D.R.rS D.R.k (Yc D 0).rank e0 f0 (basisOrRevDual w bw bwd) z0 q) +
      ∑ i, hA (II D) ((if w then bw else bwd) i) u • (if w then bwd else bw) i := by
  have hq := fun q => flagVector_map_bilinear (fun x y : VA (II D) => hA (II D) x u • y) (by simp) D.R.rS D.R.k (Yc D 0).rank
    f0 e0 (dualOrRevBasis w bw bwd) (-z0) e0 f0 (basisOrRevDual w bw bwd) z0 q
  simp only [hq]
  rw [sum_flagV _ _ _ (rank_val D)]
  unfold Rc
  cases w
  · simp only [basisOrRevDual, dualOrRevBasis, Bool.false_eq_true, if_false, hA_neg_left', neg_smul]
    rw [show (∑ x : Fin D.R.k, hA (II D) (bw x.rev) u • bwd x.rev) = ∑ x, hA (II D) (bw x) u • bwd x from
      Equiv.sum_comp Fin.revPerm (fun i => hA (II D) (bw i) u • bwd i)]
    abel
  · simp only [basisOrRevDual, dualOrRevBasis, if_true, hA_neg_left', neg_smul]
    abel
end GlobalTheory.SeeConjGroup.CoefRead
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.AutomorphicEvaluation Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.PoincareInHH.PoincareSetting MeasureTheory NumberField IsDedekindDomain
open scoped InnerProductSpace TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SeeConjRead
open GlobalTheory.SeeConjGroup Formalism.L2.SG.HidaSetting
open scoped Matrix
noncomputable section
namespace GlobalTheory.SeeConjGroup.CoefRead
open Classical
open Formalism.L2.SG.Pf.unitaryCongruence Formalism.L2.SG.Pf.BunEx.Unip
theorem coef_read : ∀ {D : D7} (g : ℕ) (e0 f0 : Fin D.R.rS → VA (II D)) (z0 : VA (II D)) (bw bwd : Fin D.R.k → VA (II D)) (ew : EAf D), Formalism.L2.SG.Pf.BunEx.Unip.FH (II D) g e0 f0 z0 bw bwd ew → ∀ (β : GL (Fin (Yc D 0).rank) (EAf D)) (PP : Pl D.host.E) (w : Bool), IsFrame β (II D).L → LocAt g e0 f0 z0 bw bwd ew β PP w → ∀ u ∈ (II D).Lf, (∀ p (h1 : hA (II D) (flagV D.R.rS D.R.k (Yc D 0).rank f0 e0 (dualOrRevBasis w bw bwd) (-z0) p) u ∈ Formalism.L2.Herm.intAf D.host.F D.host.E), resS D.host.F PP ⟨_, h1⟩ = redV β PP u p) ∧ (∀ i (h1 : hA (II D) ((if w then bw else bwd) i) u ∈ Formalism.L2.Herm.intAf D.host.F D.host.E), resS D.host.F PP ⟨_, h1⟩ = 0) := by
  intro D g e0 f0 z0 bw bwd ew hF β PP w hβ hL u hu
  refine ⟨fun p h1 => ?_, fun i h1 => second hF hL u i h1⟩
  have hint : ∀ v ∈ (II D).Lf, ∀ j, ((β⁻¹).val *ᵥ v) j ∈
      Formalism.L2.Herm.intAf D.host.F D.host.E :=
    fun v hv => (hβ v).1 ((memLf D v).1 hv)
  have hexp := Formalism.L2.SG.Pf.BunEx.Unip.exp hF u hu
  obtain ⟨z, hz, hzm⟩ := Formalism.L2.SG.Pf.BunEx.Unip.mL_dvd (dvd_refl g) _ hexp
  have hu' := sub_eq_iff_eq_add'.1 hzm
  rw [Rc_flag e0 f0 z0 bw bwd w u] at hu'
  have hred := hL.2.2.2
  have hsD : ∀ i, dualOrRevBasis w bw bwd i ∈ (II D).Lf := by
    intro i; cases w
    · exact (hF.mem.2.2 _).1
    · exact (hF.mem.2.2 _).2
  have hDv : ∀ q, flagV D.R.rS D.R.k (Yc D 0).rank f0 e0 (dualOrRevBasis w bw bwd) (-z0) q ∈ (II D).Lf :=
    fun q => flagV_mem ((II D).Lf : Set (VA (II D))) (zero_mem _) (fun a => (hF.mem.1 a).2) (fun a => (hF.mem.1 a).1)
      hsD (neg_mem hF.mem.2.1) q
  have ho : ∀ i, (if w then bwd else bw) i ∈ (II D).Lf := by
    intro i; cases w
    · exact (hF.mem.2.2 _).1
    · exact (hF.mem.2.2 _).2
  have hoD : ∀ i, (if w then bw else bwd) i ∈ (II D).Lf := by
    intro i; cases w
    · exact (hF.mem.2.2 _).2
    · exact (hF.mem.2.2 _).1
  have hC : ∀ q, hA (II D) (flagV D.R.rS D.R.k (Yc D 0).rank f0 e0 (dualOrRevBasis w bw bwd) (-z0) q) u ∈
      Formalism.L2.Herm.intAf D.host.F D.host.E := fun q => hA_int (II D) (hDv q) hu
  have hCo : ∀ i, hA (II D) ((if w then bw else bwd) i) u ∈ Formalism.L2.Herm.intAf D.host.F D.host.E :=
    fun i => hA_int (II D) (hoD i) hu
  have hGi : ∀ q, ((β⁻¹).val *ᵥ
      flagV D.R.rS D.R.k (Yc D 0).rank e0 f0 (basisOrRevDual w bw bwd) z0 q) p ∈ Formalism.L2.Herm.intAf D.host.F D.host.E :=
    fun q => (hred p q).fst
  have hoi : ∀ i, ((β⁻¹).val *ᵥ (if w then bwd else bw) i) p ∈
      Formalism.L2.Herm.intAf D.host.F D.host.E := fun i => hint _ (ho i) p
  have hzi := hint z hz p
  have hui := hint u hu p
  have hgI : ((g : ℕ) : (II D).E ⊗[(II D).F] Af (II D).F) ∈ Formalism.L2.Herm.intAf D.host.F D.host.E := natCast_mem _ g
  have key := key_gen (Formalism.L2.Herm.intAf D.host.F D.host.E) (β⁻¹).val u _ _ _ _ _ z hu' p hui hC hGi hCo hoi hgI hzi
  have hgc : (⟨_, hgI⟩ : Formalism.L2.Herm.intAf D.host.F D.host.E) = (g : Formalism.L2.Herm.intAf D.host.F D.host.E) := Subtype.ext (by push_cast; rfl)
  rw [hgc] at key
  have hg0 : resS D.host.F PP ⟨_, hgI⟩ = 0 := by
    rw [hgc]; exact resS_natCast PP g hL.1
  have hδ : ∀ q, resS D.host.F PP ⟨_, hGi q⟩ = if p = q then 1 else 0 := fun q => (hred p q).snd
  have hfin := read_gen (Formalism.L2.Herm.intAf D.host.F D.host.E) (resS D.host.F PP) (β⁻¹).val u _ _ _ _ _ z hu' p hui hC hGi
    hCo hoi hgI hzi hδ (fun i => second hF hL u i (hCo i)) hg0
  have hR := redV_of β PP u p hui
  rw [hR]
  exact hfin
end GlobalTheory.SeeConjGroup.CoefRead
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.AutomorphicEvaluation Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.PoincareInHH.PoincareSetting MeasureTheory NumberField IsDedekindDomain
open scoped InnerProductSpace TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SeeConjRead
open GlobalTheory.SeeConjGroup Formalism.L2.SG.HidaSetting
open scoped Matrix
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.hermitianForm_dualFlag_eq_reduced_frame_coordinates : ∀ {D : D7} (g : ℕ) (e0 f0 : Fin D.R.rS → VA (II D)) (z0 : VA (II D)) (bw bwd : Fin D.R.k → VA (II D)) (ew : EAf D), Formalism.L2.SG.Pf.BunEx.Unip.FH (II D) g e0 f0 z0 bw bwd ew → ∀ (β : GL (Fin (Yc D 0).rank) (EAf D)) (PP : Pl D.host.E) (w : Bool), IsFrame β (II D).L → LocAt g e0 f0 z0 bw bwd ew β PP w → ∀ u ∈ (II D).Lf, (∀ p (h1 : hA (II D) (flagV D.R.rS D.R.k (Yc D 0).rank f0 e0 (dualOrRevBasis w bw bwd) (-z0) p) u ∈ Formalism.L2.Herm.intAf D.host.F D.host.E), resS D.host.F PP ⟨_, h1⟩ = redV β PP u p) ∧ (∀ i (h1 : hA (II D) ((if w then bw else bwd) i) u ∈ Formalism.L2.Herm.intAf D.host.F D.host.E), resS D.host.F PP ⟨_, h1⟩ = 0) := by
  first | exact @GlobalTheory.SeeConjGroup.CoefRead.coef_read | exact GlobalTheory.SeeConjGroup.CoefRead.coef_read | (intros; apply GlobalTheory.SeeConjGroup.CoefRead.coef_read <;> assumption)
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.AutomorphicEvaluation Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.PoincareInHH.PoincareSetting MeasureTheory NumberField IsDedekindDomain
open scoped InnerProductSpace TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SeeConjRead
open GlobalTheory.SeeConjGroup Formalism.L2.SG.HidaSetting
open scoped Matrix
noncomputable section
namespace GlobalTheory.SeeConjGroup
theorem redV_add_smul_stab : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ} (β : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) (Λ : Submodule (𝓞 E) (Fin n → E)), IsFrame β Λ → ∀ PP : Pl E, (∀ v ∈ Formalism.L2.Herm.hatL (F := F) Λ, ∀ w ∈ Formalism.L2.Herm.hatL (F := F) Λ, redV β PP (v + w) = redV β PP v + redV β PP w) ∧ (∀ (c : Formalism.L2.Herm.intAf F E), ∀ v ∈ Formalism.L2.Herm.hatL (F := F) Λ, redV β PP ((c : E ⊗[F] Formalism.L2.Herm.Af F) • v) = resS F PP c • redV β PP v) ∧ (∀ M ∈ St β, ∀ v ∈ Formalism.L2.Herm.hatL (F := F) Λ, redV β PP ((M : Matrix (Fin n) (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) *ᵥ v) = ((redFn β PP M : GL (Fin n) (kP PP)) : Matrix (Fin n) (Fin n) (kP PP)) *ᵥ redV β PP v) := by
  intro F E _ _ _ _ _ n β Λ hF PP
  have hint : ∀ v ∈ Formalism.L2.Herm.hatL (F := F) Λ, ∀ i,
      ((β⁻¹ : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) : Matrix (Fin n) (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)).mulVec v i ∈
        Formalism.L2.Herm.intAf F E := fun v hv => (hF v).1 hv
  refine ⟨?_, ?_, ?_⟩
  · intro v hv w hw
    have hs : ∀ i, ((β⁻¹ : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) : Matrix (Fin n) (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)).mulVec (v + w) i ∈
        Formalism.L2.Herm.intAf F E := by
      intro i
      rw [Matrix.mulVec_add]
      exact Subring.add_mem _ (hint v hv i) (hint w hw i)
    funext i
    rw [Pi.add_apply, redV_eq_of_int β PP _ hs, redV_eq_of_int β PP _ (hint v hv), redV_eq_of_int β PP _ (hint w hw),
      ← map_add]
    congr 1
    apply Subtype.ext
    simp [Matrix.mulVec_add]
  · intro c v hv
    have hs : ∀ i, ((β⁻¹ : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) : Matrix (Fin n) (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)).mulVec
        ((c : E ⊗[F] Formalism.L2.Herm.Af F) • v) i ∈ Formalism.L2.Herm.intAf F E := by
      intro i
      rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
      exact Subring.mul_mem _ c.2 (hint v hv i)
    funext i
    rw [Pi.smul_apply, smul_eq_mul, redV_eq_of_int β PP _ hs, redV_eq_of_int β PP _ (hint v hv), ← map_mul]
    congr 1
    apply Subtype.ext
    simp [Matrix.mulVec_smul]
  · rintro M ⟨y, rfl⟩ v hv
    set X : Fin n → Formalism.L2.Herm.intAf F E := fun j => ⟨_, hint v hv j⟩ with hX
    have hM : ((frGL β y : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) : Matrix (Fin n) (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) =
        (β : Matrix (Fin n) (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) * ((intGL F E n y : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) : Matrix (Fin n) (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) *
          ((β⁻¹ : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) : Matrix (Fin n) (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) := by
      simp [frGL, MulAut.conj_apply]
    have hkey : ∀ i, ((β⁻¹ : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) : Matrix (Fin n) (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)).mulVec
        (((frGL β y : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) : Matrix (Fin n) (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) *ᵥ v) i =
        ((((y : Matrix (Fin n) (Fin n) (Formalism.L2.Herm.intAf F E)) *ᵥ X) i : Formalism.L2.Herm.intAf F E) : E ⊗[F] Formalism.L2.Herm.Af F) := by
      intro i
      rw [hM, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel,
        Units.val_one, Matrix.one_mul, ← Matrix.mulVec_mulVec]
      simp only [Matrix.mulVec, dotProduct, hX]
      rw [AddSubmonoidClass.coe_finset_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rfl
    have hs : ∀ i, ((β⁻¹ : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) : Matrix (Fin n) (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)).mulVec
        (((frGL β y : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) : Matrix (Fin n) (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) *ᵥ v) i ∈
          Formalism.L2.Herm.intAf F E := fun i => by rw [hkey i]; exact Subtype.property _
    funext i
    rw [redV_eq_of_int β PP _ hs, redFn_frGL]
    have e1 : (⟨_, hs i⟩ : Formalism.L2.Herm.intAf F E) = ((y : Matrix (Fin n) (Fin n) (Formalism.L2.Herm.intAf F E)) *ᵥ X) i :=
      Subtype.ext (hkey i)
    rw [e1]
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [redV_eq_of_int β PP _ (hint v hv) j]
    rfl
end GlobalTheory.SeeConjGroup
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.AutomorphicEvaluation Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.PoincareInHH.PoincareSetting MeasureTheory NumberField IsDedekindDomain
open scoped InnerProductSpace TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SeeConjRead
open GlobalTheory.SeeConjGroup Formalism.L2.SG.HidaSetting
open scoped Matrix
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.residueCoordinatesInFrame_linear_stabiliser : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ} (β : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) (Λ : Submodule (𝓞 E) (Fin n → E)), IsFrame β Λ → ∀ PP : Pl E, (∀ v ∈ Formalism.L2.Herm.hatL (F := F) Λ, ∀ w ∈ Formalism.L2.Herm.hatL (F := F) Λ, redV β PP (v + w) = redV β PP v + redV β PP w) ∧ (∀ (c : Formalism.L2.Herm.intAf F E), ∀ v ∈ Formalism.L2.Herm.hatL (F := F) Λ, redV β PP ((c : E ⊗[F] Formalism.L2.Herm.Af F) • v) = resS F PP c • redV β PP v) ∧ (∀ M ∈ St β, ∀ v ∈ Formalism.L2.Herm.hatL (F := F) Λ, redV β PP ((M : Matrix (Fin n) (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) *ᵥ v) = ((redFn β PP M : GL (Fin n) (kP PP)) : Matrix (Fin n) (Fin n) (kP PP)) *ᵥ redV β PP v) := by
  first | exact @GlobalTheory.SeeConjGroup.redV_add_smul_stab | exact GlobalTheory.SeeConjGroup.redV_add_smul_stab | (intros; apply GlobalTheory.SeeConjGroup.redV_add_smul_stab <;> assumption)
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.AutomorphicEvaluation Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.PoincareInHH.PoincareSetting MeasureTheory NumberField IsDedekindDomain
open scoped InnerProductSpace TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SeeConjRead
open GlobalTheory.SeeConjGroup Formalism.L2.SG.HidaSetting
open scoped Matrix
noncomputable section
namespace GlobalTheory.SeeConjGroup.Bwd
open Formalism.L2.SG.Pf.BunEx.Unip Formalism.L2.SG.Pf.unitaryCongruence
variable {D : D7}
section Loc
variable {g : ℕ} {e0 f0 : Fin D.R.rS → VA (II D)} {z0 : VA (II D)} {bw bwd : Fin D.R.k → VA (II D)} {ew : EAf D}
  {β : GL (Fin (Yc D 0).rank) (EAf D)} {PP : Pl D.host.E} {w : Bool}
theorem core (h : FH (II D) g e0 f0 z0 bw bwd ew) (hβ : IsFrame β (II D).L) (hl : LocAt g e0 f0 z0 bw bwd ew β PP w)
    {y : (II D).Gf} {M : GL (Fin (Yc D 0).rank) (EAf D)} (hy : y ∈ (II D).Kset) (hyM : (II D).fmat y = M.val)
    (hM : M ∈ St β) (hu : upperLeftBlock (r_le_Y (D := D) 0) (redFn β PP M) ∈ unipSym (kP PP) D.R.r D.R.rS D.R.k)
    (p q : Fin (Yc D 0).rank)
    (hpq : q.1 ≤ p.1 ∨ (D.R.rS ≤ p.1 ∧ p.1 < D.R.rS + D.R.k ∧ q.1 = D.R.rS + D.R.k)) :
    ZD D PP (hA (II D) (flagV D.R.rS D.R.k (Yc D 0).rank f0 e0 (dualOrRevBasis w bw bwd) (-z0) p)
      (((II D).fmat y - 1) *ᵥ flagV D.R.rS D.R.k (Yc D 0).rank e0 f0 (basisOrRevDual w bw bwd) z0 q)) := by
  have hm := h.mem
  set s : VA (II D) := flagV D.R.rS D.R.k (Yc D 0).rank e0 f0 (basisOrRevDual w bw bwd) z0 q with hs
  have hsL : s ∈ (II D).Lf := by
    refine flag_mem e0 f0 (basisOrRevDual w bw bwd) z0 ((II D).Lf : Set (VA (II D))) (rank_Y' D) (fun a => (hm.1 a).1)
      (fun a => (hm.1 a).2) (fun i => ?_) hm.2.1 q
    cases w
    · exact (hm.2.2 _).2
    · exact (hm.2.2 _).1
  have hv : ((II D).fmat y - 1) *ᵥ s ∈ (II D).Lf := K_sub_mv (II D) hy hsL
  intro h1
  rw [(GlobalTheory.T.hermitianForm_dualFlag_eq_reduced_frame_coordinates g e0 f0 z0 bw bwd ew h β PP w hβ hl _ hv).1 p h1]
  obtain ⟨hadd, -, hmul⟩ := GlobalTheory.T.residueCoordinatesInFrame_linear_stabiliser β (II D).L hβ PP
  have hsH := (mem_hat (II D).L s).1 hsL
  have hvH := (mem_hat (II D).L _).1 hv
  have e1 := hadd _ hvH _ hsH
  have e2 := hmul M hM s hsH
  have e3 : ((II D).fmat y - 1) *ᵥ s + s = M.val *ᵥ s := by
    rw [← hyM]; exact sub_add_mv y s
  have e4 : ∀ i, redV β PP s i = if i = q then 1 else 0 := by
    intro i
    obtain ⟨hm', e⟩ := hl.2.2.2 i q
    unfold redV
    exact (dif_pos hm').trans e
  have e5 : redV β PP (((II D).fmat y - 1) *ᵥ s) p + redV β PP s p =
      (((redFn β PP M : GL _ (kP PP)) : Matrix _ _ (kP PP)) *ᵥ redV β PP s) p := by
    rw [← e2, ← e3]
    exact (congrFun e1 p).symm
  have e6 : (((redFn β PP M : GL _ (kP PP)) : Matrix _ _ (kP PP)) *ᵥ redV β PP s) p =
      ((redFn β PP M : GL _ (kP PP)) : Matrix _ _ (kP PP)) p q := by
    simp only [Matrix.mulVec, dotProduct, e4, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [e6, entry_zero (rank_Y D) _ _ hu p q hpq, e4] at e5
  exact add_eq_right.1 e5
end Loc
end GlobalTheory.SeeConjGroup.Bwd
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.AutomorphicEvaluation Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.PoincareInHH.PoincareSetting MeasureTheory NumberField IsDedekindDomain
open scoped InnerProductSpace TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SeeConjRead
open GlobalTheory.SeeConjGroup Formalism.L2.SG.HidaSetting
open scoped Matrix
noncomputable section
namespace GlobalTheory.SeeConjGroup.Bwd
open Formalism.L2.SG.Pf.BunEx.Unip Formalism.L2.SG.Pf.unitaryCongruence
section Table
variable {M : Type} [Zero M] [Neg M] {ρ k : ℕ}
theorem tab_true (P : M → M → Prop) (e f : Fin ρ → M) (b bD : Fin k → M) (z : M) {n : ℕ}
    (hn : n = 2 * ρ + k + 1)
    (hc : ∀ p q : Fin n, (q.1 ≤ p.1 ∨ (ρ ≤ p.1 ∧ p.1 < ρ + k ∧ q.1 = ρ + k)) →
      P (flagV ρ k n f e bD (-z) p) (flagV ρ k n e f b z q))
    (hz : ∀ s, P (-z) s → P z s) :
    (∀ a c, a.1 ≤ c.1 → P (f c) (e a) ∧ P (e a) (f c)) ∧ (∀ a c, P (e a) (e c)) ∧ (∀ a, P z (e a) ∧ P (e a) z) ∧
      (∀ a i, P (bD i) (e a) ∧ P (e a) (b i)) ∧ P z z ∧ (∀ i, P (bD i) z ∧ P z (b i)) ∧
      (∀ i j, i.1 ≤ j.1 → P (bD j) (b i)) := by
  let pe : Fin ρ → Fin n := fun a => ⟨a.1, by have := a.2; omega⟩
  let pb : Fin k → Fin n := fun i => ⟨ρ + i.1, by have := i.2; omega⟩
  let pz : Fin n := ⟨ρ + k, by omega⟩
  let pf : Fin ρ → Fin n := fun a => ⟨2 * ρ + k - a.1, by omega⟩
  have ve : ∀ a, flagV ρ k n e f b z (pe a) = e a := fun a => flag_e _ _ _ _ _ _ rfl
  have vb : ∀ i, flagV ρ k n e f b z (pb i) = b i := fun a => flag_b _ _ _ _ _ _ rfl
  have vz : flagV ρ k n e f b z pz = z := symmetricFlagBasisVectors_eq_centre _ _ _ _ _ rfl
  have vf : ∀ a, flagV ρ k n e f b z (pf a) = f a := fun a => flag_f _ _ _ _ _ _ rfl
  have de : ∀ a, flagV ρ k n f e bD (-z) (pe a) = f a := fun a => flag_e _ _ _ _ _ _ rfl
  have db : ∀ i, flagV ρ k n f e bD (-z) (pb i) = bD i := fun a => flag_b _ _ _ _ _ _ rfl
  have dz : flagV ρ k n f e bD (-z) pz = -z := symmetricFlagBasisVectors_eq_centre _ _ _ _ _ rfl
  have df : ∀ a, flagV ρ k n f e bD (-z) (pf a) = e a := fun a => flag_f _ _ _ _ _ _ rfl
  refine ⟨fun a c h => ⟨?_, ?_⟩, fun a c => ?_, fun a => ⟨hz _ ?_, ?_⟩, fun a i => ⟨?_, ?_⟩, hz _ ?_,
    fun i => ⟨?_, hz _ ?_⟩, fun i j h => ?_⟩
  · have := hc (pe c) (pe a) (Or.inl h)
    rwa [de, ve] at this
  · have := hc (pf a) (pf c) (Or.inl (by show 2 * ρ + k - c.1 ≤ 2 * ρ + k - a.1; omega))
    rwa [df, vf] at this
  · have := hc (pf a) (pe c) (Or.inl (by have := a.2; have := c.2; show c.1 ≤ 2 * ρ + k - a.1; omega))
    rwa [df, ve] at this
  · have := hc pz (pe a) (Or.inl (by have := a.2; show a.1 ≤ ρ + k; omega))
    rwa [dz, ve] at this
  · have := hc (pf a) pz (Or.inl (by have := a.2; show ρ + k ≤ 2 * ρ + k - a.1; omega))
    rwa [df, vz] at this
  · have := hc (pb i) (pe a) (Or.inl (by have := a.2; show a.1 ≤ ρ + i.1; omega))
    rwa [db, ve] at this
  · have := hc (pf a) (pb i) (Or.inl (by have := a.2; have := i.2; show ρ + i.1 ≤ 2 * ρ + k - a.1; omega))
    rwa [df, vb] at this
  · have := hc pz pz (Or.inl le_rfl)
    rwa [dz, vz] at this
  · have := hc (pb i) pz (Or.inr ⟨by show ρ ≤ ρ + i.1; omega, by have := i.2; show ρ + i.1 < ρ + k; omega, rfl⟩)
    rwa [db, vz] at this
  · have := hc pz (pb i) (Or.inl (by have := i.2; show ρ + i.1 ≤ ρ + k; omega))
    rwa [dz, vb] at this
  · have := hc (pb j) (pb i) (Or.inl (by show ρ + i.1 ≤ ρ + j.1; omega))
    rwa [db, vb] at this
end Table
end GlobalTheory.SeeConjGroup.Bwd
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.AutomorphicEvaluation Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.PoincareInHH.PoincareSetting MeasureTheory NumberField IsDedekindDomain
open scoped InnerProductSpace TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SeeConjRead
open GlobalTheory.SeeConjGroup Formalism.L2.SG.HidaSetting
open scoped Matrix
noncomputable section
namespace GlobalTheory.SeeConjGroup.Bwd
open Formalism.L2.SG.Pf.BunEx.Unip Formalism.L2.SG.Pf.unitaryCongruence
section Table
variable {M : Type} [Zero M] [Neg M] {ρ k : ℕ}
theorem tab_of (P : M → M → Prop) (e f : Fin ρ → M) (b bd : Fin k → M) (z : M) (S : Set M) {n : ℕ}
    (hn : n = 2 * ρ + k + 1) (w : Bool) (he : ∀ a, e a ∈ S) (hb : ∀ i, b i ∈ S ∧ bd i ∈ S) (hzS : z ∈ S)
    (hc : ∀ p q : Fin n, (q.1 ≤ p.1 ∨ (ρ ≤ p.1 ∧ p.1 < ρ + k ∧ q.1 = ρ + k)) →
      P (flagV ρ k n f e (dualOrRevBasis w b bd) (-z) p) (flagV ρ k n e f (basisOrRevDual w b bd) z q))
    (hz : ∀ s, P (-z) s → P z s) (hF : ∀ i, ∀ s ∈ S, P ((if w then b else bd) i) s)
    (hV : ∀ i, ∀ t ∈ S, P t ((if w then bd else b) i)) : Tab P e f b bd z := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := tab_true P e f _ _ z hn hc hz
  cases w
  · have hF' : ∀ i, ∀ s ∈ S, P (bd i) s := hF
    have hV' : ∀ i, ∀ t ∈ S, P t (b i) := hV
    have h4' : ∀ a i, P (b (Fin.rev i)) (e a) ∧ P (e a) (bd (Fin.rev i)) := h4
    have h6' : ∀ i, P (b (Fin.rev i)) z ∧ P z (bd (Fin.rev i)) := h6
    have h7' : ∀ i j : Fin k, i.1 ≤ j.1 → P (b (Fin.rev j)) (bd (Fin.rev i)) := h7
    refine ⟨h1, h2, h3, fun a i => ⟨hF' i _ (he a), ?_⟩, fun a i => ⟨?_, hV' i _ (he a)⟩, h5,
      fun i => ⟨hF' i _ hzS, ?_⟩, fun i => ⟨?_, hV' i _ hzS⟩, fun i j h => ⟨hF' j _ (hb i).1, ?_⟩,
      fun i j => hV' j _ (hb i).1⟩
    · simpa only [Fin.rev_rev] using (h4' a (Fin.rev i)).2
    · simpa only [Fin.rev_rev] using (h4' a (Fin.rev i)).1
    · simpa only [Fin.rev_rev] using (h6' (Fin.rev i)).2
    · simpa only [Fin.rev_rev] using (h6' (Fin.rev i)).1
    · simpa only [Fin.rev_rev] using h7' (Fin.rev j) (Fin.rev i) (by simp only [Fin.val_rev]; omega)
  · have hF' : ∀ i, ∀ s ∈ S, P (b i) s := hF
    have hV' : ∀ i, ∀ t ∈ S, P t (bd i) := hV
    have h4' : ∀ a i, P (bd i) (e a) ∧ P (e a) (b i) := h4
    have h6' : ∀ i, P (bd i) z ∧ P z (b i) := h6
    have h7' : ∀ i j : Fin k, i.1 ≤ j.1 → P (bd j) (b i) := h7
    exact ⟨h1, h2, h3, fun a i => ⟨(h4' a i).1, hV' i _ (he a)⟩, fun a i => ⟨hF' i _ (he a), (h4' a i).2⟩, h5,
      fun i => ⟨(h6' i).1, hV' i _ hzS⟩, fun i => ⟨hF' i _ hzS, (h6' i).2⟩,
      fun i j h => ⟨h7' i j h, hF' i _ (hb j).2⟩, fun i j => hF' i _ (hb j).1⟩
end Table
end GlobalTheory.SeeConjGroup.Bwd
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.AutomorphicEvaluation Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.PoincareInHH.PoincareSetting MeasureTheory NumberField IsDedekindDomain
open scoped InnerProductSpace TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SeeConjRead
open GlobalTheory.SeeConjGroup Formalism.L2.SG.HidaSetting
open scoped Matrix
noncomputable section
namespace GlobalTheory.SeeConjGroup.Bwd
open Formalism.L2.SG.Pf.BunEx.Unip Formalism.L2.SG.Pf.unitaryCongruence
variable {D : D7}
section Loc
variable {g : ℕ} {e0 f0 : Fin D.R.rS → VA (II D)} {z0 : VA (II D)} {bw bwd : Fin D.R.k → VA (II D)} {ew : EAf D}
  {β : GL (Fin (Yc D 0).rank) (EAf D)} {PP : Pl D.host.E} {w : Bool}
theorem tab_loc (h : FH (II D) g e0 f0 z0 bw bwd ew) (hβ : IsFrame β (II D).L)
    (hl : LocAt g e0 f0 z0 bw bwd ew β PP w)
    {y : (II D).Gf} {M : GL (Fin (Yc D 0).rank) (EAf D)} (hy : y ∈ (II D).Kset) (hyM : (II D).fmat y = M.val)
    (hM : M ∈ St β) (hu : upperLeftBlock (r_le_Y (D := D) 0) (redFn β PP M) ∈ unipSym (kP PP) D.R.r D.R.rS D.R.k) :
    Tab (fun t s => ZD D PP (hA (II D) t (((II D).fmat y - 1) *ᵥ s))) e0 f0 bw bwd z0 := by
  have hm := h.mem
  refine tab_of _ e0 f0 bw bwd z0 ((II D).Lf : Set (VA (II D))) (rank_Y' D) w (fun a => (hm.1 a).1) hm.2.2 hm.2.1
    (core h hβ hl hy hyM hM hu) (fun s hs => ?_) (fun i s hs => ?_) (fun i t ht => ?_)
  · rw [hA_neg_left] at hs
    exact ZD_neg hs
  · exact (GlobalTheory.T.hermitianForm_dualFlag_eq_reduced_frame_coordinates g e0 f0 z0 bw bwd ew h β PP w hβ hl _ (K_sub_mv (II D) hy hs)).2 i
  · cases w
    · show ZD D PP (hA (II D) t (((II D).fmat y - 1) *ᵥ bw i))
      rw [hA_abs y t (bw i) _ (h.bw_w i)]
      exact ZD_mul (ew_int h i) (hA_int (II D) ht (K_sub_mv (II D) hy (hm.2.2 i).1)) hl.2.1
    · show ZD D PP (hA (II D) t (((II D).fmat y - 1) *ᵥ bwd i))
      rw [hA_abs y t (bwd i) _ (h.bwd_w i)]
      exact ZD_mul (sigA_mem (II D) (ew_int h i)) (hA_int (II D) ht (K_sub_mv (II D) hy (hm.2.2 i).2)) hl.2.2.1
end Loc
end GlobalTheory.SeeConjGroup.Bwd
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.AutomorphicEvaluation Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.PoincareInHH.PoincareSetting MeasureTheory NumberField IsDedekindDomain
open scoped InnerProductSpace TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SeeConjRead
open GlobalTheory.SeeConjGroup Formalism.L2.SG.HidaSetting
open scoped Matrix
noncomputable section
namespace GlobalTheory.SeeConjGroup.Bwd
open Formalism.L2.SG.Pf.BunEx.Unip Formalism.L2.SG.Pf.unitaryCongruence
variable {D : D7}
theorem k2cong_of_unipSym : ∀ {D : D7} (g : ℕ) (e0 f0 : Fin D.R.rS → VA (II D)) (z0 : VA (II D)) (bw bwd : Fin D.R.k → VA (II D)) (ew : EAf D), Formalism.L2.SG.Pf.BunEx.Unip.FH (II D) g e0 f0 z0 bw bwd ew → ∀ (β : GL (Fin (Yc D 0).rank) (EAf D)) (Pg : Finset (Pl D.host.E)), IsFrame β (II D).L → (∀ PP ∈ Pg, ∃ w : Bool, LocAt g e0 f0 z0 bw bwd ew β PP w) → (∀ (c : EAf D) (hc : c ∈ Formalism.L2.Herm.intAf D.host.F D.host.E) (hc' : sigA (II D) c ∈ Formalism.L2.Herm.intAf D.host.F D.host.E), (∀ PP ∈ Pg, resS D.host.F PP ⟨c, hc⟩ = 0 ∧ resS D.host.F PP ⟨sigA (II D) c, hc'⟩ = 0) → ZMod' (II D) g c) → ∀ (x : (II D).Gf) (M : GL (Fin (Yc D 0).rank) (EAf D)), x ∈ (II D).Kset → (II D).fmat x = M.val → M ∈ St β → (∀ PP ∈ Pg, upperLeftBlock (r_le_Y (D := D) 0) (redFn β PP M) ∈ unipSym (kP PP) D.R.r D.R.rS D.R.k) → K2cong (II D) g e0 z0 bw x := by
  intro D g e0 f0 z0 bw bwd ew h β Pg hβ hloc hZ x M hx hxM hM hu
  have hxM' : (II D).fmat x⁻¹ = (M⁻¹).val := by
    have e : x.1 = M := Units.ext hxM
    show (x.1⁻¹).val = _
    rw [e]
    rfl
  have hu' : ∀ PP ∈ Pg, upperLeftBlock (r_le_Y (D := D) 0) (redFn β PP M⁻¹) ∈ unipSym (kP PP) D.R.r D.R.rS D.R.k := by
    intro PP hP
    rw [redFn_inv hM]
    exact inv_unip (rank_Y D) _ _ (hu PP hP)
  refine cong_of_pairs h hx (fun t s => ∀ u : Pl D.host.E × (II D).Gf, (u.1 ∈ Pg ∧ (u.2 = x ∨ u.2 = x⁻¹)) →
    ZD D u.1 (hA (II D) t (((II D).fmat u.2 - 1) *ᵥ s))) ?_ (Tab.all _ _ _ _ _ _ _ ?_)
  · intro t ht s hs h1 h2
    have hi := hA_int (II D) ht (K_sub_mv (II D) hx hs)
    refine hZ _ hi (sigA_mem (II D) hi) fun PP hP => ⟨h1 (PP, x) ⟨hP, Or.inl rfl⟩ _, ?_⟩
    have h3 : ZD D PP (hA (II D) s (((II D).fmat x⁻¹ - 1) *ᵥ t)) := h2 (PP, x⁻¹) ⟨hP, Or.inr rfl⟩
    rw [← sig_adj] at h3
    exact h3 _
  · rintro ⟨PP, y⟩ ⟨hP, hy⟩
    obtain ⟨w, hw⟩ := hloc PP hP
    rcases hy with rfl | rfl
    · exact tab_loc h hβ hw hx hxM hM (hu PP hP)
    · exact tab_loc h hβ hw (K_inv (II D) hx) hxM' (Subgroup.inv_mem _ hM) (hu' PP hP)
end GlobalTheory.SeeConjGroup.Bwd
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.AutomorphicEvaluation Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.PoincareInHH.PoincareSetting MeasureTheory NumberField IsDedekindDomain
open scoped InnerProductSpace TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SeeConjRead
open GlobalTheory.SeeConjGroup Formalism.L2.SG.HidaSetting
open scoped Matrix
set_option maxHeartbeats 1000000
theorem solution : ∀ {D : D7} (g : ℕ) (e0 f0 : Fin D.R.rS → VA (II D)) (z0 : VA (II D)) (bw bwd : Fin D.R.k → VA (II D)) (ew : EAf D), Formalism.L2.SG.Pf.BunEx.Unip.FH (II D) g e0 f0 z0 bw bwd ew → ∀ (β : GL (Fin (Yc D 0).rank) (EAf D)) (Pg : Finset (Pl D.host.E)), IsFrame β (II D).L → (∀ PP ∈ Pg, ∃ w : Bool, LocAt g e0 f0 z0 bw bwd ew β PP w) → (∀ (c : EAf D) (hc : c ∈ Formalism.L2.Herm.intAf D.host.F D.host.E) (hc' : sigA (II D) c ∈ Formalism.L2.Herm.intAf D.host.F D.host.E), (∀ PP ∈ Pg, resS D.host.F PP ⟨c, hc⟩ = 0 ∧ resS D.host.F PP ⟨sigA (II D) c, hc'⟩ = 0) → ZMod' (II D) g c) → ∀ (x : (II D).Gf) (M : GL (Fin (Yc D 0).rank) (EAf D)), x ∈ (II D).Kset → (II D).fmat x = M.val → M ∈ St β → (∀ PP ∈ Pg, upperLeftBlock (r_le_Y (D := D) 0) (redFn β PP M) ∈ unipSym (kP PP) D.R.r D.R.rS D.R.k) → K2cong (II D) g e0 z0 bw x := by
  first | exact @GlobalTheory.SeeConjGroup.Bwd.k2cong_of_unipSym | exact GlobalTheory.SeeConjGroup.Bwd.k2cong_of_unipSym | (intros; apply GlobalTheory.SeeConjGroup.Bwd.k2cong_of_unipSym <;> assumption)
